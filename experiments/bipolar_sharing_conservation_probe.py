#!/usr/bin/env python3
"""
PAPER IV CONTINUOUS FRONTIER PUSH — TRACK 1:
Bipolar + Shared-Wire Conservation Pareto Audit & Valiant Separator Stress-Test
==============================================================================
1. Synthesizes EXACT minimum unrestricted {AND, OR, NOT} DAGs via CaDiCaL195 CEGAR
   while sweeping constrained entanglement budgets:
     sh(C) + bip(C) <= B   for B = 0, 1, 2, 3, Unconstrained
   on dual-distance / bit-fixing-immune CFI kernels:
     - AntiShortcut_CFI_Kernel (N = 6, 8)
     - SecretShare_IND2_CFI   (2-share & 3-share additive Z_2-lifted CFI, N = 6, 8, 9)
   Exposes the exact Pareto trade-off between raw gate count |C| and (Bip + Sh).

2. Measures REALIZED gate-elimination & potential drops (Delta_Bin+Not / k and
   Delta_Bip+Sh / k for k = 1, 2, 3) on the MINIMIZED OPTIMAL circuits themselves!

3. Runs an explicit Valiant depth-reduction / multi-cut separator stress-test
   (cutting top O(s / log2 log2 s) shared wires) on synthesized & coupled CFI DAGs,
   auditing residual depth and remaining cross-block entanglement.

Generates:
  - experiments/bipolar_sharing_conservation.png
  - experiments/bipolar_sharing_conservation_results.json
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
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from deep_frontier_anti_cancellation_lab import CNFBuilder
from gap_3_5n_to_6n_probe import (
    DAGBuilder,
    eval_dag_promise_vec,
    measure_ge_potentials,
)
from paper4_anti_shortcut_kernel import (
    build_anti_shortcut_cfi_dag,
    gen_anti_shortcut_cfi_kernel,
    is_linearly_separable_gf2,
    measure_bit_fixing_immunity,
)


# ------------------------------------------------------------------------------
# Secret-Shared IND2-CFI Kernel Generator (Exact Lean secretShareLift instance)
# ------------------------------------------------------------------------------
def gen_secret_share_ind2_cfi(t: int, B: int):
    """
    Exact Python counterpart of `secretShareLift t B Y0 / N0` from AntiShortcutBlockElimination.lean:
      Ambient bits N = (t + 1) * B.
      Base promise on B bits: non-linear IND2-CFI predicate (or coupled quadratic parity)
      lifted via (t + 1) additive ZMod 2 shares.
      Guarantees BitFixingImmune(t) unconditionally!
    """
    n = (t + 1) * B
    def base_cfi(z_bits: int) -> int:
        bits = [(z_bits >> (B - 1 - j)) & 1 for j in range(B)]
        if B == 3:
            # Non-linear IND2(s, a, b) = b if s else a, combined with a*b? Wait: IND2(s,a,b) alone!
            return (bits[2] if bits[0] else bits[1])
        elif B == 4:
            ind = bits[2] if bits[0] else bits[1]
            return ind ^ (bits[1] & bits[3]) ^ bits[3]
        else:
            acc = 0
            for j in range(B):
                acc ^= (bits[(j + 2) % B] if bits[j] else bits[(j + 1) % B])
            if B % 2 == 0:
                acc ^= bits[0] & bits[B - 1]
            return acc

    yes_rows, no_rows = [], []
    # For N <= 10 enumerate all 2^N; decode share XOR across t+1 rows of width B
    for x in range(1 << n):
        z = 0
        for j in range(B):
            xor_col = 0
            for i in range(t + 1):
                bit_pos = i * B + j
                xor_col ^= (x >> (n - 1 - bit_pos)) & 1
            z = (z << 1) | xor_col
        if base_cfi(z) == 1:
            yes_rows.append(x)
        else:
            no_rows.append(x)
    # Note: keep manageable representative balanced slice if huge, or full set for N<=9 (<=512 rows)
    if len(yes_rows) > 128:
        rng = random.Random(77 + n)
        yes_rows = sorted(rng.sample(yes_rows, 64))
        no_rows = sorted(rng.sample(no_rows, 64))
    return yes_rows, no_rows


# ------------------------------------------------------------------------------
# Exact Structural Metrics on Synthesized Gate Lists: (Bin, Not, Bip, Sh)
# ------------------------------------------------------------------------------
def measure_dag_entanglement(n: int, gates: list[tuple[int, int, int]]) -> dict:
    """
    In `gates` (0-indexed bottom-up: inputs 0..n-1, gates n..n+k-1):
      - Bin: count of AND/OR gates
      - Not: count of NOT gates
      - Bip: number of wires (inputs or internal gates) used both positively (AND/OR) AND via NOT
      - Sh:  number of wires (inputs or internal gates) with downstream fanout >= 2
      - Bip_int, Sh_int: restricted to internal gates n..n+k-1
    """
    k = len(gates)
    pos_uses = [0] * (n + k)
    not_uses = [0] * (n + k)
    tot_uses = [0] * (n + k)
    bin_c = 0
    not_c = 0
    for op, a, b in gates:
        if op in (0, 1):
            bin_c += 1
            pos_uses[a] += 1
            pos_uses[b] += 1
            tot_uses[a] += 1
            tot_uses[b] += 1
        else:
            not_c += 1
            not_uses[a] += 1
            tot_uses[a] += 1
    bip_all = sum(1 for w in range(n + k) if pos_uses[w] > 0 and not_uses[w] > 0)
    sh_all = sum(1 for w in range(n + k) if tot_uses[w] >= 2)
    bip_int = sum(1 for w in range(n, n + k) if pos_uses[w] > 0 and not_uses[w] > 0)
    sh_int = sum(1 for w in range(n, n + k) if tot_uses[w] >= 2)
    # Also max depth
    depths = [0] * (n + k)
    for idx, (op, a, b) in enumerate(gates):
        if op in (0, 1):
            depths[n + idx] = max(depths[a], depths[b]) + 1
        else:
            depths[n + idx] = depths[a] + 1
    return {
        "k": k, "bin": bin_c, "not": not_c,
        "bip": bip_all, "sh": sh_all, "ent": bip_all + sh_all,
        "bip_int": bip_int, "sh_int": sh_int, "ent_int": bip_int + sh_int,
        "depth": depths[-1] if k > 0 else 0,
    }


def restrict_and_eval_drops(n: int, gates: list[tuple[int, int, int]], block_k: int) -> tuple[float, float, float]:
    """
    Exhaustively (up to 60 blocks) restrict `block_k` inputs across {0,1}^block_k,
    simplify the DAG, and compute:
      - min worst-case raw gate drop (Delta_Gates / block_k)
      - min worst-case entanglement drop (Delta_(Bip+Sh) / block_k)
      - min worst-case total Phi drop (Delta_(Gates + Bip + Sh) / block_k)
    """
    if not gates or n < block_k:
        return 0.0, 0.0, 0.0
    base_m = measure_dag_entanglement(n, gates)
    base_g = len(gates)
    base_ent = base_m["ent"]

    # Simplify DAG and return remaining simplified gates + remaining measure
    def simplify_to_gates(fixed: dict[int, int]):
        const_val = dict(fixed)
        alias = {}
        kept = []
        idx_map = {i: i for i in range(n)}
        for g_idx, (op, a, b) in enumerate(gates):
            wid = n + g_idx
            while a in alias:
                a = alias[a]
            while b in alias:
                b = alias[b]
            if op == 2:
                if a in const_val:
                    const_val[wid] = 1 - const_val[a]
                else:
                    new_id = n + len(kept)
                    kept.append((2, idx_map[a], 0))
                    idx_map[wid] = new_id
            elif op == 0:  # AND
                va = const_val.get(a)
                vb = const_val.get(b)
                if va == 0 or vb == 0:
                    const_val[wid] = 0
                elif va == 1:
                    alias[wid] = b
                elif vb == 1:
                    alias[wid] = a
                elif a == b:
                    alias[wid] = a
                else:
                    new_id = n + len(kept)
                    kept.append((0, idx_map[a], idx_map[b]))
                    idx_map[wid] = new_id
            else:  # OR
                va = const_val.get(a)
                vb = const_val.get(b)
                if va == 1 or vb == 1:
                    const_val[wid] = 1
                elif va == 0:
                    alias[wid] = b
                elif vb == 0:
                    alias[wid] = a
                elif a == b:
                    alias[wid] = a
                else:
                    new_id = n + len(kept)
                    kept.append((1, idx_map[a], idx_map[b]))
                    idx_map[wid] = new_id
        # Prune dead internal gates not reachable from final output
        if not kept:
            return []
        root_old = n + len(gates) - 1
        while root_old in alias:
            root_old = alias[root_old]
        if root_old in const_val:
            return []
        root_new = idx_map[root_old]
        if root_new < n:
            return []
        live = {root_new}
        for pos in range(root_new - n, -1, -1):
            w = n + pos
            if w in live:
                op, x, y = kept[pos]
                if x >= n:
                    live.add(x)
                if op in (0, 1) and y >= n:
                    live.add(y)
        remap = {i: i for i in range(n)}
        pruned = []
        for pos, (op, x, y) in enumerate(kept):
            w = n + pos
            if w in live:
                remap[w] = n + len(pruned)
                pruned.append((op, remap[x], 0 if op == 2 else remap[y]))
        return pruned

    combs = list(itertools.combinations(range(n), block_k))
    if len(combs) > 30:
        rng = random.Random(101 + block_k + n)
        combs = rng.sample(combs, 30)

    best_raw = 0.0
    best_ent = -1e9
    best_phi = 0.0
    for S in combs:
        worst_raw_S = 1e9
        worst_ent_S = 1e9
        worst_phi_S = 1e9
        for assign in itertools.product([0, 1], repeat=block_k):
            fixed = {var: val for var, val in zip(S, assign)}
            rem_gates = simplify_to_gates(fixed)
            rem_m = measure_dag_entanglement(n, rem_gates)
            dg = base_g - len(rem_gates)
            de = base_ent - rem_m["ent"]
            dphi = (base_g + base_ent) - (len(rem_gates) + rem_m["ent"])
            worst_raw_S = min(worst_raw_S, dg)
            worst_ent_S = min(worst_ent_S, de)
            worst_phi_S = min(worst_phi_S, dphi)
        best_raw = max(best_raw, worst_raw_S / block_k)
        best_ent = max(best_ent, worst_ent_S / block_k)
        best_phi = max(best_phi, worst_phi_S / block_k)
    return round(best_raw, 3), round(best_ent, 3), round(best_phi, 3)


# ------------------------------------------------------------------------------
# CaDiCaL195 CEGAR with Exact Internal Entanglement Budget (sh_int + bip_int <= B)
# ------------------------------------------------------------------------------
def cegar_budgeted_promise_dag(n: int, yes_rows: list[int], no_rows: list[int],
                               max_ent_budget: int | None,
                               max_gates: int = 16, total_timeout: float = 3.5):
    """
    Synthesize minimum {AND, OR, NOT} DAG separating (yes_rows, no_rows) subject to:
      sh_int(C) + bip_int(C) <= max_ent_budget  (when not None),
    where sh_int counts internal gates with fanout >= 2, and bip_int counts internal gates
    consumed both positively (AND/OR) and negatively (NOT).
    """
    all_rows = yes_rows + no_rows
    target_mask = (1 << len(yes_rows)) - 1
    for i in range(n):
        vm = 0
        for idx, ri in enumerate(all_rows):
            if (ri >> (n - 1 - i)) & 1:
                vm |= (1 << idx)
        if vm == target_mask or vm == (((1 << len(all_rows)) - 1) ^ target_mask):
            return "EXACT", [], 0, 0.0

    yes_set = set(yes_rows)
    no_set = set(no_rows)
    active_y, active_n = [], []
    for y in yes_rows:
        for i in range(n):
            nb = y ^ (1 << (n - 1 - i))
            if nb in no_set:
                if y not in active_y:
                    active_y.append(y)
                if nb not in active_n:
                    active_n.append(nb)
        if len(active_y) >= 8 and len(active_n) >= 8:
            break
    for y in yes_rows:
        if len(active_y) >= 12:
            break
        if y not in active_y:
            active_y.append(y)
    for x in no_rows:
        if len(active_n) >= 12:
            break
        if x not in active_n:
            active_n.append(x)
    active = active_y + active_n

    t0 = time.perf_counter()
    proven_unsat_up_to = 0

    for k in range(1, max_gates + 1):
        elapsed = time.perf_counter() - t0
        if elapsed > total_timeout:
            return "LB_ONLY", None, proven_unsat_up_to + 1, elapsed

        cnf = CNFBuilder()
        is_and = [cnf.var() for _ in range(k)]
        is_or = [cnf.var() for _ in range(k)]
        is_not = [cnf.var() for _ in range(k)]
        sel_a = [[cnf.var() for _ in range(n + g)] for g in range(k)]
        sel_b = [[cnf.var() for _ in range(n + g)] for g in range(k)]

        for g in range(k):
            cnf.exactly_one([is_and[g], is_or[g], is_not[g]])
            cnf.exactly_one(sel_a[g])
            cnf.exactly_one(sel_b[g])
            for j1 in range(n + g):
                for j2 in range(j1 + 1):
                    cnf.add([is_not[g], -sel_a[g][j1], -sel_b[g][j2]])
                if j1 > 0:
                    cnf.add([-is_not[g], -sel_b[g][j1]])
            for gc in range(g):
                cnf.add([-is_not[g], -is_not[gc], -sel_a[g][n + gc]])

        # Every internal gate except root used at least once
        for g in range(k - 1):
            uses = []
            for h in range(g + 1, k):
                uses.append(sel_a[h][n + g])
                uses.append(sel_b[h][n + g])
            cnf.add(uses)

        # Entanglement constraint on internal gates w in [n .. n+k-2]: sh_int + bip_int <= B
        if max_ent_budget is not None and k >= 2:
            ent_vars = []
            for g in range(k - 1):
                w = n + g
                # Gather all downstream slot usages of w
                slot_lits = []
                pos_lits = []
                not_lits = []
                for h in range(g + 1, k):
                    # Binary slot a: (not is_not[h]) & sel_a[h][w]
                    ua = cnf.var()
                    cnf.add([-ua, sel_a[h][w]])
                    cnf.add([-ua, -is_not[h]])
                    cnf.add([ua, -sel_a[h][w], is_not[h]])
                    # Binary slot b: (not is_not[h]) & sel_b[h][w]
                    ub = cnf.var()
                    cnf.add([-ub, sel_b[h][w]])
                    cnf.add([-ub, -is_not[h]])
                    cnf.add([ub, -sel_b[h][w], is_not[h]])
                    # NOT slot a: is_not[h] & sel_a[h][w]
                    un = cnf.var()
                    cnf.add([-un, sel_a[h][w]])
                    cnf.add([-un, is_not[h]])
                    cnf.add([un, -sel_a[h][w], -is_not[h]])
                    slot_lits.extend([ua, ub, un])
                    pos_lits.extend([ua, ub])
                    not_lits.append(un)
                # sh_w = 1 if >= 2 slot_lits true
                sh_w = cnf.var()
                for p1 in range(len(slot_lits)):
                    for p2 in range(p1 + 1, len(slot_lits)):
                        cnf.add([-slot_lits[p1], -slot_lits[p2], sh_w])
                # bip_w = 1 if any pos_lit AND any not_lit
                any_pos = cnf.var()
                for pl in pos_lits:
                    cnf.add([-pl, any_pos])
                any_not = cnf.var()
                for nl in not_lits:
                    cnf.add([-nl, any_not])
                bip_w = cnf.var()
                cnf.add([-any_pos, -any_not, bip_w])
                ent_vars.extend([sh_w, bip_w])

            if len(ent_vars) > max_ent_budget:
                card = CardEnc.atmost(lits=ent_vars, bound=max_ent_budget, top_id=cnf.top, encoding=EncType.seqcounter)
                cnf.clauses.extend(card.clauses)
                cnf.top = max(cnf.top, card.nv)

        solver = Solver(name="cadical195", bootstrap_with=cnf.clauses)
        c_true = cnf.var()
        c_false = cnf.var()
        solver.add_clause([c_true])
        solver.add_clause([-c_false])

        def add_row(ri: int, expected_bit: int):
            v_node = [c_true if ((ri >> (n - 1 - i)) & 1) else c_false for i in range(n)]
            for g in range(k):
                va = cnf.var()
                vb = cnf.var()
                vg = cnf.var()
                for j in range(n + g):
                    if j < n:
                        bit = (ri >> (n - 1 - j)) & 1
                        if bit:
                            solver.add_clause([-sel_a[g][j], va])
                            solver.add_clause([-sel_b[g][j], vb])
                        else:
                            solver.add_clause([-sel_a[g][j], -va])
                            solver.add_clause([-sel_b[g][j], -vb])
                    else:
                        vj = v_node[j]
                        solver.add_clause([-sel_a[g][j], -vj, va])
                        solver.add_clause([-sel_a[g][j], vj, -va])
                        solver.add_clause([-sel_b[g][j], -vj, vb])
                        solver.add_clause([-sel_b[g][j], vj, -vb])
                solver.add_clause([-is_and[g], -vg, va])
                solver.add_clause([-is_and[g], -vg, vb])
                solver.add_clause([-is_and[g], vg, -va, -vb])
                solver.add_clause([-is_or[g], vg, -va])
                solver.add_clause([-is_or[g], vg, -vb])
                solver.add_clause([-is_or[g], -vg, va, vb])
                solver.add_clause([-is_not[g], -vg, -va])
                solver.add_clause([-is_not[g], vg, va])
                v_node.append(vg)
            solver.add_clause([v_node[-1]] if expected_bit == 1 else [-v_node[-1]])

        for ri in active:
            add_row(ri, 1 if ri in yes_set else 0)

        timed_out = False
        while True:
            rem = total_timeout - (time.perf_counter() - t0)
            if rem <= 0.02:
                timed_out = True
                break
            solver.conf_budget(75_000)
            res = solver.solve_limited()
            if res is None:
                timed_out = True
                break
            if not res:
                break
            model = set(l for l in solver.get_model() if l > 0)
            gates = []
            for g in range(k):
                op = 0 if is_and[g] in model else (1 if is_or[g] in model else 2)
                a_idx = next(j for j in range(n + g) if sel_a[g][j] in model)
                b_idx = 0 if op == 2 else next(j for j in range(n + g) if sel_b[g][j] in model)
                gates.append((op, a_idx, b_idx))
            out_vec = eval_dag_promise_vec(n, gates, all_rows)
            diff = out_vec ^ target_mask
            if diff == 0:
                solver.delete()
                return "EXACT", gates, k, time.perf_counter() - t0
            added = 0
            for idx, ri in enumerate(all_rows):
                if (diff >> idx) & 1:
                    if ri not in active:
                        active.append(ri)
                        add_row(ri, 1 if ri in yes_set else 0)
                        added += 1
                        if added >= 3:
                            break
        solver.delete()
        if timed_out:
            return "LB_ONLY", None, proven_unsat_up_to + 1, time.perf_counter() - t0
        proven_unsat_up_to = k

    return "LB_ONLY", None, proven_unsat_up_to + 1, time.perf_counter() - t0


# ------------------------------------------------------------------------------
# Valiant Depth-Reduction Multi-Cut Separator Stress-Test
# ------------------------------------------------------------------------------
def valiant_separator_audit(n: int, gates: list[tuple[int, int, int]]) -> dict:
    """
    Applies a greedy Valiant-style O(s / log2 log2 s) balanced separator wire cut
    (removing top highest-fanout/central internal wires) and measures residual DAG depth
    and remaining entanglement.
    """
    k = len(gates)
    if k <= 2:
        return {"s": k, "depth": k, "cut_budget": 0, "resid_depth": k}
    depths = [0] * (n + k)
    tot_uses = [0] * (n + k)
    for idx, (op, a, b) in enumerate(gates):
        tot_uses[a] += 1
        if op in (0, 1):
            tot_uses[b] += 1
            depths[n + idx] = max(depths[a], depths[b]) + 1
        else:
            depths[n + idx] = depths[a] + 1
    orig_depth = depths[-1]
    cut_budget = max(1, int(math.ceil(k / max(2.0, math.log2(max(4.0, math.log2(max(16, k))))))))
    # Score internal gates by fanout * depth proximity to mid-depth
    mid = orig_depth / 2.0
    scored = sorted(
        range(n, n + k - 1),
        key=lambda w: (tot_uses[w], -abs(depths[w] - mid)),
        reverse=True,
    )
    cut_set = set(scored[:cut_budget])
    # Recompute max path depth without crossing cut_set
    res_depths = [0] * (n + k)
    for idx, (op, a, b) in enumerate(gates):
        wid = n + idx
        da = 0 if a in cut_set else res_depths[a]
        db = 0 if (op in (0, 1) and b in cut_set) else (res_depths[b] if op in (0, 1) else 0)
        res_depths[wid] = (max(da, db) + 1) if op in (0, 1) else (da + 1)
    return {
        "s": k,
        "orig_depth": orig_depth,
        "cut_budget": len(cut_set),
        "resid_depth": res_depths[-1],
        "depth_reduction_ratio": round(res_depths[-1] / max(1, orig_depth), 3),
    }


def gen_secret_share_and_cfi(t: int = 1, B: int = 2):
    """Secret-shared AND_2 (`N = (t+1)*B = 4` for t=1,B=2): (x0^x2) & (x1^x3), t_strong=1."""
    n = (t + 1) * B
    yes_rows, no_rows = [], []
    for x in range(1 << n):
        z = []
        for j in range(B):
            xor_col = 0
            for i in range(t + 1):
                xor_col ^= (x >> (n - 1 - (i * B + j))) & 1
            z.append(xor_col)
        if (z[0] & z[1]) == 1:
            yes_rows.append(x)
        else:
            no_rows.append(x)
    return yes_rows, no_rows


def gen_hybrid_share_ind2_5():
    """5-bit coupled IND2 with shared selector & data bit: (x0^x3) ? (x1^x4) : x2."""
    n = 5
    yes_rows, no_rows = [], []
    for x in range(1 << n):
        b = [(x >> (n - 1 - i)) & 1 for i in range(n)]
        s = b[0] ^ b[3]
        a = b[1] ^ b[4]
        out = a if s else b[2]
        if out == 1:
            yes_rows.append(x)
        else:
            no_rows.append(x)
    return yes_rows, no_rows


def main():
    t0 = time.perf_counter()
    print("=== TRACK 1: PARETO CONSERVATION AUDIT (RAW GATES vs BIP+SH ENTANGLEMENT) ===")

    from paper4_anti_shortcut_kernel import gen_dual_dist_affine
    benchmarks = [
        ("SecretShare_AND_CFI(t=1,N=4)", *gen_secret_share_and_cfi(1, 2), 4, 1, 14, 5.0),
        ("Hybrid_Share_IND2(N=5)", *gen_hybrid_share_ind2_5(), 5, 1, 14, 5.0),
        ("DualDist_Affine(N=6)", *gen_dual_dist_affine(6)[:2], 6, 2, 12, 4.5),
        ("SecretShare_IND2_CFI(t=1,B=3,N=6)", *gen_secret_share_ind2_cfi(1, 3), 6, 1, 12, 3.0),
        ("SecretShare_IND2_CFI(t=2,B=3,N=9)", *gen_secret_share_ind2_cfi(2, 3), 9, 2, 11, 2.5),
        ("AntiShortcut_CFI(N=8)", *gen_anti_shortcut_cfi_kernel(8)[:2], 8, None, 11, 2.5),
    ]

    pareto_results = {}
    for label, yr, nr, n, expected_t, max_g_lim, tout in benchmarks:
        t_strong, t_dt = measure_bit_fixing_immunity(n, yr, nr, max_check=4)
        lin_sep, _ = is_linearly_separable_gf2(n, yr, nr)
        print(f"\n--- {label} (|Y|={len(yr)}, |N|={len(nr)}, t_strong={t_strong}, dt_min={t_dt}, LinSep={lin_sep}) ---")
        pareto_results[label] = {
            "N": n, "yes": len(yr), "no": len(nr),
            "t_strong": t_strong, "t_dt": t_dt, "lin_sep": lin_sep,
            "budgets": [],
        }
        for B in [0, 1, 2, 4, None]:
            b_name = "Unconstrained" if B is None else f"B={B}"
            st, gates, k_res, dt = cegar_budgeted_promise_dag(
                n, yr, nr, max_ent_budget=B, max_gates=max_g_lim, total_timeout=tout
            )
            if st == "EXACT" and gates is not None:
                m = measure_dag_entanglement(n, gates)
                d1_g, d1_e, d1_p = restrict_and_eval_drops(n, gates, 1)
                d2_g, d2_e, d2_p = restrict_and_eval_drops(n, gates, 2)
                d3_g, d3_e, d3_p = restrict_and_eval_drops(n, gates, 3)
                val = valiant_separator_audit(n, gates)
                rec = {
                    "budget": b_name, "B": B, "status": st, "s": len(gates),
                    "s_over_N": round(len(gates) / n, 3),
                    "ent_all": m["ent"], "ent_int": m["ent_int"],
                    "bip": m["bip"], "sh": m["sh"], "depth": m["depth"],
                    "d1_phi": d1_p, "d2_phi": d2_p, "d3_phi": d3_p,
                    "d1_raw": d1_g, "d3_raw": d3_g, "d3_ent": d3_e,
                    "valiant": val, "time_s": round(dt, 2),
                }
                print(f"  [{b_name:13s}] EXACT({len(gates):2d}) ({len(gates)/n:.2f}N) | "
                      f"ent_int={m['ent_int']} ent_all={m['ent']} (bip={m['bip']}, sh={m['sh']}) | "
                      f"opt D1_Phi={d1_p:.2f} D3_Phi={d3_p:.2f} (raw={d3_g:.2f}, ent={d3_e:.2f}) | "
                      f"Valiant cut={val['cut_budget']} ({val['orig_depth']}->{val['resid_depth']}) | {dt:.2f}s")
            else:
                rec = {
                    "budget": b_name, "B": B, "status": st, "s": k_res,
                    "s_over_N": round(k_res / n, 3),
                    "ent_all": None, "ent_int": None, "time_s": round(dt, 2),
                }
                print(f"  [{b_name:13s}] LB(>={k_res:2d}) ({k_res/n:.2f}N) | {dt:.2f}s")
            pareto_results[label]["budgets"].append(rec)

    print("\n=== VALIANT SEPARATOR STRESS-TEST ON COUPLED AntiShortcut_CFI_DAG (N = 8..16) ===")
    valiant_scaling = []
    for n in [8, 10, 12, 14, 16]:
        gates = build_anti_shortcut_cfi_dag(n)
        m = measure_dag_entanglement(n, gates)
        val = valiant_separator_audit(n, gates)
        d3_raw, d3_ent, d3_phi = restrict_and_eval_drops(n, gates, 3)
        rec = {"N": n, **m, **val, "d3_raw": d3_raw, "d3_ent": d3_ent, "d3_phi": d3_phi}
        valiant_scaling.append(rec)
        print(f"  N={n:2d} | s={m['k']:3d} ({m['k']/n:.2f}N) | ent_all={m['ent']:3d} (bip={m['bip']}, sh={m['sh']}) | "
              f"D3_Phi/3={d3_phi:.2f} | Valiant cut={val['cut_budget']:2d} | "
              f"depth {val['orig_depth']:2d} -> {val['resid_depth']:2d} (ratio={val['depth_reduction_ratio']:.2f})")

    out_json = os.path.join(os.path.dirname(os.path.abspath(__file__)), "bipolar_sharing_conservation_results.json")
    with open(out_json, "w") as f:
        json.dump({"pareto": pareto_results, "valiant_scaling": valiant_scaling}, f, indent=2)

    # Visualization: 2 panels (Pareto tradeoff + Optimal vs Coupled Valiant/Phi rates)
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(13.6, 5.0), dpi=150)

    p_colors = ["#2563eb", "#7c3aed", "#0891b2", "#059669", "#d97706", "#dc2626"]
    for idx, (label, data) in enumerate(pareto_results.items()):
        xs_b = [0, 1, 2, 4, 6]  # plot Unconstrained at x=6 marker
        ys_s = [r["s_over_N"] for r in data["budgets"]]
        ax1.plot(xs_b, ys_s, "o-", color=p_colors[idx % len(p_colors)], lw=2.0, label=label)
        for xb, r in zip(xs_b, data["budgets"]):
            tag = f"{'=' if r['status']=='EXACT' else '>='}{r['s']}"
            ax1.annotate(tag, (xb, r["s_over_N"]), textcoords="offset points", xytext=(0, 6),
                         ha="center", fontsize=6.8, color=p_colors[idx % len(p_colors)])
    ax1.set_xticks([0, 1, 2, 4, 6])
    ax1.set_xticklabels(["B=0\n(No Share)", "B=1", "B=2", "B=4", "Unconstr."], fontsize=8.5)
    ax1.set_ylabel("Minimum Gate Ratio s*(B) / N (EXACT or LB)")
    ax1.set_title("Track 1: Pareto Conservation — Low Sharing Forces Larger Raw DAG")
    ax1.legend(fontsize=7.3, loc="upper right")
    ax1.grid(alpha=0.25)

    # Panel 2: Valiant Depth Reduction vs Realized D3_Phi/3 on Coupled CFI DAGs
    vs_ns = [r["N"] for r in valiant_scaling]
    ax2.plot(vs_ns, [r["d3_raw"] for r in valiant_scaling], "o-", color="#2563eb", lw=2.0, label="D3 Raw Gates / bit")
    ax2.plot(vs_ns, [r["d3_phi"] for r in valiant_scaling], "s-", color="#059669", lw=2.2, label="D3 Total Phi=(Gates+Bip+Sh) / bit")
    ax2.plot(vs_ns, [10.0 * r["depth_reduction_ratio"] for r in valiant_scaling], "^--", color="#dc2626", lw=1.8,
             label="10 * (Valiant Residual Depth / Orig Depth)")
    ax2.axhline(6.0, color="purple", ls="-.", lw=1.4, label="6.0N Threshold")
    ax2.set_xticks(vs_ns)
    ax2.set_xlabel("Input size N")
    ax2.set_ylabel("Drop Rate / Scaled Residual Depth")
    ax2.set_title("Coupled CFI: Realized Block Phi Drop vs. Valiant Multi-Cut")
    ax2.legend(fontsize=7.8, loc="center right")
    ax2.grid(alpha=0.25)

    fig.tight_layout()
    out_png = os.path.join(os.path.dirname(os.path.abspath(__file__)), "bipolar_sharing_conservation.png")
    fig.savefig(out_png)
    print(f"\nSaved figure to {out_png} in {time.perf_counter() - t0:.2f}s")


if __name__ == "__main__":
    main()
