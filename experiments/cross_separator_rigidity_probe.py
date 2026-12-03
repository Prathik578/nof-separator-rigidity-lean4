#!/usr/bin/env python3
"""
MODULE #24 TRACK 1: CROSS-SEPARATOR PARITY & SHEAF RIGIDITY PROBE
==================================================================
Tests Valiant multi-cut separator conditioning on:
  - SecretShare_IND2_CFI (N = 8, 12, 16; t_strong >= 2..3)
  - AntiShortcut_CFI_Kernel (N = 8, 12; dual-distance GL_k-mixed + IND2)
Measures when removing k_sep = 1, 2, 3, 4 central shared wires:
  1. Residual input cone size d_cone of each conditioned branch f_a (a in {0,1}^{k_sep})
  2. Fraction of residual subcircuits C_a blind to (YES, NO) separation alone
  3. Residual fiber GF(2)-rank across balanced X|Y vs global separator distinguishing rank
  4. Honest quantitative Valiant audit: k_sep = O(s / log log s) vs d_cone = N^eps
Generates:
  - experiments/cross_separator_rigidity.png
  - experiments/cross_separator_rigidity_results.json
"""

import itertools
import json
import math
import os
import random
import sys
import time

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bipolar_sharing_conservation_probe import gen_secret_share_ind2_cfi
from gap_3_5n_to_6n_probe import DAGBuilder
from paper4_anti_shortcut_kernel import (
    build_anti_shortcut_cfi_dag,
    gen_anti_shortcut_cfi_kernel,
    measure_bit_fixing_immunity,
)


def gf2_rank(mat: np.ndarray) -> int:
    """Exact rank over GF(2) by Gaussian elimination."""
    A = (mat.copy() & 1).astype(np.uint8)
    rows, cols = A.shape
    rk = 0
    for c in range(cols):
        piv = None
        for r in range(rk, rows):
            if A[r, c]:
                piv = r
                break
        if piv is None:
            continue
        if piv != rk:
            A[[rk, piv]] = A[[piv, rk]]
        mask = (A[:, c] == 1)
        mask[rk] = False
        A[mask] ^= A[rk]
        rk += 1
    return rk


def build_secret_share_cfi_dag(t: int, B: int) -> list[tuple[int, int, int]]:
    """
    Constructive {AND, OR, NOT} DAG computing SecretShare_IND2_CFI(t, B) on N = (t+1)*B inputs:
      Step 1: XOR each column j in 0..B-1 across the (t+1) shares.
      Step 2: Evaluate coupled IND2-CFI twist on the B decoded shares.
    """
    n = (t + 1) * B
    bld = DAGBuilder(n)
    decoded = []
    for j in range(B):
        cur = j
        for i in range(1, t + 1):
            cur = bld.XOR(cur, i * B + j)
        decoded.append(cur)
    if B == 3:
        bld.IND2(decoded[0], decoded[1], decoded[2])
    elif B == 4:
        ind = bld.IND2(decoded[0], decoded[1], decoded[2])
        bld.XOR(bld.XOR(ind, bld.AND(decoded[1], decoded[3])), decoded[3])
    else:
        acc = bld.IND2(decoded[0], decoded[1], decoded[2])
        for j in range(1, B):
            nxt = bld.IND2(decoded[j], decoded[(j + 1) % B], decoded[(j + 2) % B])
            acc = bld.XOR(acc, nxt)
        if B % 2 == 0:
            acc = bld.XOR(acc, bld.AND(decoded[0], decoded[B - 1]))
    return bld.gates


def pick_central_separator(n: int, gates: list[tuple[int, int, int]], k_sep: int) -> list[int]:
    """
    Select k_sep internal gates with highest (fanout * centrality) to sever, matching Valiant cut.
    """
    m = len(gates)
    tot_uses = [0] * (n + m)
    depths = [0] * (n + m)
    for idx, (op, a, b) in enumerate(gates):
        tot_uses[a] += 1
        if op in (0, 1):
            tot_uses[b] += 1
            depths[n + idx] = max(depths[a], depths[b]) + 1
        else:
            depths[n + idx] = depths[a] + 1
    mid = depths[-1] / 2.0
    cands = sorted(
        range(n, n + m - 1),
        key=lambda w: (tot_uses[w], -abs(depths[w] - mid)),
        reverse=True,
    )
    return sorted(cands[:k_sep])


def residual_cone_inputs(n: int, gates: list[tuple[int, int, int]], cut_wires: set[int]) -> int:
    """
    Compute maximum number of raw input wires reachable from the output root without crossing cut_wires
    (i.e. d_cone of the residual conditioned subcircuit C_a).
    """
    m = len(gates)
    cones: list[set[int]] = [{i} for i in range(n)]
    for idx, (op, a, b) in enumerate(gates):
        wid = n + idx
        ca = set() if a in cut_wires else cones[a]
        cb = set() if (op in (0, 1) and b in cut_wires) else (cones[b] if op in (0, 1) else set())
        cones.append(ca | cb)
    return len(cones[n + m - 1])


def eval_dag_with_cuts(n: int, gates: list[tuple[int, int, int]], rho_int: int,
                       cut_list: list[int] | None = None,
                       cut_assign: dict[int, int] | None = None) -> tuple[int, tuple[int, ...]]:
    """Evaluate DAG on rho_int; optionally override wires in cut_list with cut_assign."""
    vals = [(rho_int >> (n - 1 - i)) & 1 for i in range(n)]
    sep_vals = []
    for idx, (op, a, b) in enumerate(gates):
        wid = n + idx
        if op == 0:
            v = vals[a] & vals[b]
        elif op == 1:
            v = vals[a] | vals[b]
        else:
            v = 1 ^ vals[a]
        if cut_assign is not None and wid in cut_assign:
            v = cut_assign[wid]
        vals.append(v)
    if cut_list:
        sep_vals = tuple(vals[w] for w in cut_list)
    return vals[-1], sep_vals


def gen_secret_share_sampled(t: int, B: int, max_rows: int = 80):
    """Fast exact or deterministic balanced sample for SecretShare_IND2_CFI up to N=16."""
    n = (t + 1) * B
    if n <= 10:
        return gen_secret_share_ind2_cfi(t, B)
    rng = random.Random(314 + n)
    yes_rows, no_rows = [], []
    # Construct valid YES & NO directly by sampling shares cleanly + decoding
    seen = set()
    for _ in range(max_rows * 4):
        x = rng.randrange(1 << n)
        if x in seen:
            continue
        seen.add(x)
        z = 0
        for j in range(B):
            xor_col = 0
            for i in range(t + 1):
                xor_col ^= (x >> (n - 1 - (i * B + j))) & 1
            z = (z << 1) | xor_col
        bits = [(z >> (B - 1 - j)) & 1 for j in range(B)]
        if B == 4:
            ind = bits[2] if bits[0] else bits[1]
            out = ind ^ (bits[1] & bits[3]) ^ bits[3]
        else:
            out = bits[2] if bits[0] else bits[1]
        if out == 1 and len(yes_rows) < max_rows:
            yes_rows.append(x)
        elif out == 0 and len(no_rows) < max_rows:
            no_rows.append(x)
        if len(yes_rows) >= max_rows and len(no_rows) >= max_rows:
            break
    return yes_rows, no_rows


def analyze_separator_rigidity(name: str, n: int, gates: list[tuple[int, int, int]],
                               yes_rows: list[int], no_rows: list[int], t_imm: int):
    print(f"\n--- {name} (N={n}, |C|={len(gates)}, t_immune>={t_imm}) ---")
    # Compute global GF(2) bipartite rank across first n//2 vs second n - n//2 on a 16x16 balanced grid
    half = n // 2
    rng = random.Random(2026 + n)
    left_samples = list(range(1 << half)) if half <= 4 else rng.sample(range(1 << half), 16)
    right_samples = list(range(1 << (n - half))) if (n - half) <= 4 else rng.sample(range(1 << (n - half)), 16)
    M_global = np.zeros((len(left_samples), len(right_samples)), dtype=np.uint8)
    for ui, u in enumerate(left_samples):
        for vi, v in enumerate(right_samples):
            rho = (u << (n - half)) | v
            out, _ = eval_dag_with_cuts(n, gates, rho)
            M_global[ui, vi] = out
    global_f2_rk = gf2_rank(M_global)
    print(f"  Global balanced GF(2) rank (sample {len(left_samples)}x{len(right_samples)}): {global_f2_rk}")

    # Pre-record true separator wire values on YES & NO
    rows_out = []
    for k_sep in [1, 2, 3, 4]:
        cut_list = pick_central_separator(n, gates, k_sep)
        cut_set = set(cut_list)
        d_cone = residual_cone_inputs(n, gates, cut_set)

        # Evaluate real separator tuple w(rho) on each YES/NO
        sep_yes = {}
        sep_no = {}
        for y in yes_rows:
            _, sw = eval_dag_with_cuts(n, gates, y, cut_list=cut_list)
            sep_yes.setdefault(sw, []).append(y)
        for x in no_rows:
            _, sw = eval_dag_with_cuts(n, gates, x, cut_list=cut_list)
            sep_no.setdefault(sw, []).append(x)

        # For each a in {0,1}^{k_sep}, test conditioned residual subcircuit C_a:
        #   1) Is C_a blind across ALL (YES, NO)? (i.e., fails to separate global YES from NO)
        #   2) Is C_a blind even restricted to its active fiber (sep_yes[a], sep_no[a])?
        #   3) Max GF(2) rank of C_a on the left/right matrix!
        blind_global = 0
        blind_fiber = 0
        nonempty_fibers = 0
        max_resid_rk = 0
        total_branches = 1 << k_sep

        for bits in itertools.product([0, 1], repeat=k_sep):
            assign = {w: b for w, b in zip(cut_list, bits)}
            y_vals = {eval_dag_with_cuts(n, gates, y, cut_assign=assign)[0] for y in yes_rows[:32]}
            n_vals = {eval_dag_with_cuts(n, gates, x, cut_assign=assign)[0] for x in no_rows[:32]}
            if not y_vals.isdisjoint(n_vals) or len(y_vals) > 1 or len(n_vals) > 1:
                # Fails strict global separation (1 on all YES, 0 on all NO)
                if 1 in n_vals or 0 in y_vals:
                    blind_global += 1
            else:
                # separated cleanly if y_vals == {1} and n_vals == {0}
                if not (y_vals == {1} and n_vals == {0}):
                    blind_global += 1

            fy = sep_yes.get(bits, [])
            fn = sep_no.get(bits, [])
            if fy or fn:
                nonempty_fibers += 1
                if fy and fn:
                    fy_out = {eval_dag_with_cuts(n, gates, y, cut_assign=assign)[0] for y in fy}
                    fn_out = {eval_dag_with_cuts(n, gates, x, cut_assign=assign)[0] for x in fn}
                    if not fy_out.isdisjoint(fn_out):
                        blind_fiber += 1

            # GF(2) rank of residual subcircuit C_a
            Ma = np.zeros((len(left_samples), len(right_samples)), dtype=np.uint8)
            for ui, u in enumerate(left_samples):
                for vi, v in enumerate(right_samples):
                    rho = (u << (n - half)) | v
                    Ma[ui, vi] = eval_dag_with_cuts(n, gates, rho, cut_assign=assign)[0]
            max_resid_rk = max(max_resid_rk, gf2_rank(Ma))

        # Check how many mixed fibers have BOTH YES and NO witnesses!
        mixed_fibers = sum(1 for bits in itertools.product([0, 1], repeat=k_sep)
                           if sep_yes.get(bits) and sep_no.get(bits))
        rec = {
            "k_sep": k_sep,
            "d_cone": d_cone,
            "k_plus_dcone": k_sep + d_cone,
            "t_imm": t_imm,
            "global_f2_rk": global_f2_rk,
            "max_resid_f2_rk": max_resid_rk,
            "blind_global_pct": round(100.0 * blind_global / total_branches, 1),
            "mixed_fibers": mixed_fibers,
            "nonempty_fibers": nonempty_fibers,
            "blind_mixed_fibers": blind_fiber,
            "ratio_rk": round(max_resid_rk / max(1, global_f2_rk), 3),
        }
        rows_out.append(rec)
        print(f"  k_sep={k_sep} | d_cone={d_cone:2d} (k+d={k_sep+d_cone:2d} vs t={t_imm}) | "
              f"blind_global={blind_global}/{total_branches} ({rec['blind_global_pct']}%) | "
              f"mixed_fibers={mixed_fibers}/{nonempty_fibers} | "
              f"max_resid_F2rk={max_resid_rk:2d}/{global_f2_rk:2d}")
    return {"N": n, "s": len(gates), "t_imm": t_imm, "global_f2_rk": global_f2_rk, "cuts": rows_out}


def main():
    t0 = time.perf_counter()
    print("=== MODULE #24 TRACK 1: CROSS-SEPARATOR RIGIDITY & RESIDUAL HOMOLOGY PROBE ===")

    configs = [
        ("SecretShare_IND2_CFI(t=1,N=8)", 8, build_secret_share_cfi_dag(1, 4), *gen_secret_share_sampled(1, 4), 1),
        ("SecretShare_IND2_CFI(t=2,N=12)", 12, build_secret_share_cfi_dag(2, 4), *gen_secret_share_sampled(2, 4), 2),
        ("SecretShare_IND2_CFI(t=3,N=16)", 16, build_secret_share_cfi_dag(3, 4), *gen_secret_share_sampled(3, 4), 3),
        ("AntiShortcut_CFI(N=8)", 8, build_anti_shortcut_cfi_dag(8), *gen_anti_shortcut_cfi_kernel(8)[:2], 2),
        ("AntiShortcut_CFI(N=12)", 12, build_anti_shortcut_cfi_dag(12), *gen_anti_shortcut_cfi_kernel(12)[:2], 3),
    ]

    results = {}
    for name, n, gates, yr, nr, t_imm in configs:
        # Check exact t_strong if n <= 10
        if n <= 10:
            t_obs, _ = measure_bit_fixing_immunity(n, yr, nr, max_check=4)
            t_imm = max(t_imm, t_obs)
        results[name] = analyze_separator_rigidity(name, n, gates, yr, nr, t_imm)

    print("\n=== TRACK 3 HONEST ASYMPTOTIC VALIANT SEPARATOR AUDIT (s = 6N) ===")
    valiant_audit = []
    for log2N in [6, 8, 10, 12, 16, 20]:
        N = 1 << log2N
        s = 6 * N
        # Valiant lemma: removing k_sep = O(s / log2 log2 s) edges reduces depth to d_res <= eps * log2 N
        # Exact constant model: k_sep = ceil(s / log2(log2(s))), d_res = 0.25 * log2 N -> d_cone = 2^{d_res} = N^{0.25}
        k_sep = math.ceil(s / max(2.0, math.log2(max(4.0, math.log2(max(16, s))))))
        d_cone_025 = round(N ** 0.25, 1)
        # Bit-fixing immunity achievable at 2^{o(N)} sparsity: t = floor(N^{0.5}) (since secretShare t*B with B=log2 N gives 2^{sqrt(N)*log N} = 2^{o(N)})
        t_sparse = int(N ** 0.5)
        rec = {
            "N": N, "s": s, "k_sep_valiant": k_sep,
            "d_cone_N025": d_cone_025,
            "k_plus_dcone": round(k_sep + d_cone_025, 1),
            "t_sparse_secretShare": t_sparse,
            "ratio_ksep_to_t": round(k_sep / max(1, t_sparse), 2),
        }
        valiant_audit.append(rec)
        print(f"  N={N:7d} (s={s:7d}) | k_sep={k_sep:6d} ({k_sep/N:.2f}N) | d_cone(N^0.25)={d_cone_025:6.1f} | "
              f"t_sparse(sqrt N)={t_sparse:4d} | k_sep/t = {rec['ratio_ksep_to_t']:6.2f}")

    out_json = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cross_separator_rigidity_results.json")
    with open(out_json, "w") as f:
        json.dump({"empirical": results, "valiant_asymptotic": valiant_audit}, f, indent=2)

    # Diagnostic Figure: 2 panels
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(13.6, 5.0), dpi=150)

    # Panel 1: Residual GF(2) rank collapse vs global GF(2) rank across k_sep = 1..4
    p_colors = ["#2563eb", "#7c3aed", "#059669", "#d97706", "#dc2626"]
    ks = [1, 2, 3, 4]
    for idx, (name, data) in enumerate(results.items()):
        ratios = [c["ratio_rk"] for c in data["cuts"]]
        ax1.plot(ks, ratios, "o-", color=p_colors[idx % len(p_colors)], lw=2.0, label=f"{name} (rk={data['global_f2_rk']})")
    ax1.axhline(1.0, color="gray", ls=":", lw=1.1, label="Global GF(2) Rank = 1.0x")
    ax1.set_xticks(ks)
    ax1.set_xlabel("Severed Central Separator Wires (k_sep)")
    ax1.set_ylabel("Max Residual Branch Rank / Global GF(2) Rank")
    ax1.set_title("Track 1: Residual Subcircuit GF(2) Rank vs. Global Rank")
    ax1.legend(fontsize=7.3, loc="best")
    ax1.grid(alpha=0.25)

    # Panel 2: Mixed-fiber collision rate + k_sep vs t_immune Valiant scaling
    ax2_ns = [r["N"] for r in valiant_audit]
    ax2.loglog(ax2_ns, [r["k_sep_valiant"] for r in valiant_audit], "o-", color="#dc2626", lw=2.2,
               label="Valiant k_sep ~ 6N / log2 log2(6N)")
    ax2.loglog(ax2_ns, [r["t_sparse_secretShare"] for r in valiant_audit], "s-", color="#2563eb", lw=2.2,
               label="Sparse Immunity t ~ sqrt(N) (2^{o(N)} share lift)")
    ax2.loglog(ax2_ns, [r["d_cone_N025"] for r in valiant_audit], "^--", color="#059669", lw=1.8,
               label="Residual Cone d_cone ~ N^{0.25}")
    ax2.set_xlabel("Input Size N (log scale)")
    ax2.set_ylabel("Wire / Cone / Immunity Count (log scale)")
    ax2.set_title("Track 3 Audit: Valiant k_sep >> sqrt(N) vs. Single Cone d_cone << sqrt(N)")
    ax2.legend(fontsize=7.6, loc="upper left")
    ax2.grid(alpha=0.25, which="both")

    fig.tight_layout()
    out_png = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cross_separator_rigidity.png")
    fig.savefig(out_png)
    print(f"\nSaved figure to {out_png} in {time.perf_counter() - t0:.2f}s")


if __name__ == "__main__":
    main()
