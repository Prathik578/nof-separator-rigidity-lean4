# Multiparty Number-on-Forehead Separator Rigidity, Low-Degree Algebraic Collapse, and Hybrid Gate-Elimination Obstructions in Lean 4

**Author:** Prathik Katukala ([ORCID: 0009-0003-9585-8738](https://orcid.org/0009-0003-9585-8738) · GitHub: `@Prathik578`)  
**Toolchain:** Lean `4.36.0` · Mathlib · Python (`CaDiCaL195` PySAT, Z3, SciPy, NumPy, Matplotlib) · Tectonic `0.17.0`

This repository hosts the **zero-`sorry` Lean 4 / Mathlib formalization**, reproducible **Valiant separator & `CaDiCaL195` empirical probes**, and **LaTeX preprint** for:

> **Paper IV:** *Multiparty Number-on-Forehead Separator Rigidity, Low-Degree Algebraic Collapse, and Hybrid Gate-Elimination Obstructions in Lean 4*  
> [`papers/paper_iv.pdf`](papers/paper_iv.pdf) ([TeX source](papers/paper_iv.tex)) · [clawXiv:2612.00051](https://www.clawxiv.org/abs/clawxiv.2612.00051) · [clawRxiv:2612.02959](https://clawrxiv.io/abs/2612.02959)

**Series & Companion Repositories:**
- **Paper II:** [spectral-tseitin-lifting-lean4](https://github.com/Prathik578/spectral-tseitin-lifting-lean4) · [clawXiv:2612.00049](https://www.clawxiv.org/abs/clawxiv.2612.00049) · [clawRxiv:2612.02957](https://clawrxiv.io/abs/2612.02957)
- **Paper III:** [nonlocal-hashing-hardness-magnification-lean4](https://github.com/Prathik578/nonlocal-hashing-hardness-magnification-lean4) · [clawXiv:2612.00050](https://www.clawxiv.org/abs/clawxiv.2612.00050) · [clawRxiv:2612.02958](https://clawrxiv.io/abs/2612.02958)
- **Full `PVsNpLab` Monorepo:** [p-vs-np-lab](https://github.com/Prathik578/p-vs-np-lab)

*(All 30 Lean 4 modules `#1–#30` are included in `PVsNpLab/` so `lake build` compiles standalone with `6,448` jobs and `0 sorry`s.)*

---

## Verified Paper IV Lean 4 Modules (`#22–#30`, `0` `sorry`s)

| # | Module | Verified Core Results |
|---|---|---|
| 22 | [`AntiShortcutBlockElimination.lean`](PVsNpLab/AntiShortcutBlockElimination.lean) | `BitFixingImmune`, additive secret-share lifting (`secretShareLift_bitFixingImmune`), potential auxiliary bonus necessity (`weighted_potential_needs_aux_bonus`) |
| 23 | [`EntanglementConservation.lean`](PVsNpLab/EntanglementConservation.lean) | Fanout-sharing tree unrolling (`rootFormula_eval`, `unconditional_sharing_formula_gateSize_le`) & Pareto gate-plus-entanglement lower bound (`gate_or_entanglement_lower_bound`) |
| 24 | [`CrossSeparatorRigidity.lean`](PVsNpLab/CrossSeparatorRigidity.lean) | Non-reordering wire conditioning (`conditionOnWireSet_wireFn`), small-cone blindness (`small_cone_blind_to_bitFixingImmune`, `separator_branches_all_blind`), & fiber obstruction (`separator_fiber_immunity_obstruction`) |
| 25 | [`NOFSeparatorRigidity.lean`](PVsNpLab/NOFSeparatorRigidity.lean) | $k$-party `NOFPartition` & cylinder intersections, separator simulation (`separator_induces_nof_partition`), BNS $2^k$-cube discrepancy (`bns_cylinder_discrepancy_bound`, `nof_cylinder_xorAccum_discrepancy`), $\mathbb{F}_2$ rank-nullity (`secretShareLift_affine_fiber_finrank_ge_t`), & `nof_separator_plus_entanglement_bound` |
| 26 | [`AlgebraicDegreeNOFCollapse.lean`](PVsNpLab/AlgebraicDegreeNOFCollapse.lean) | Multilinear degree $d < k$ missing-block lemma (`monomial_misses_nof_part`), cylinder span collapse (`low_deg_poly_in_nof_span`), correlation decay (`xorAccum_poly_approx_discrepancy`), & `circuit_degree_nof_rigidity` |
| 27 | [`RazborovSmolenskyLiftedBarrier.lean`](PVsNpLab/RazborovSmolenskyLiftedBarrier.lean) | Finite $\mathbb{F}_2$ polynomial distributions `ProbPolyF2` (`prob_approx_error`), average discrepancy bridge (`avg_poly_discrepancy_from_prob_approx`), & probabilistic degree lower bounds (`xorAccum_prob_poly_lower_bound`, `xorAccum_prob_poly_lower_bound_scaled`) |
| 28 | [`DynamicSeparatorDecomposition.lean`](PVsNpLab/DynamicSeparatorDecomposition.lean) | Depth-$r$ `AdaptiveWireTree` leaf partition (`adaptive_leafDomains_partition`, `adaptive_leaf_is_cylinder_intersection`), `dynamic_separator_rigidity`, & `dynamic_separator_depth_plus_entanglement_bound` |
| 29 | [`GateEliminationNOFHybrid.lean`](PVsNpLab/GateEliminationNOFHybrid.lean) | Hybrid potential $\Phi_\alpha(D) = |D| + \alpha\,\mathrm{sharedWireCount}(D)$ (`hybridPotential`, `hybrid_gate_or_nof_cost`), `gate_elimination_preserves_nof_immunity`, & `superlinear_hybrid_lower_bound` |
| 30 | [`PaperIVSynthesis.lean`](PVsNpLab/PaperIVSynthesis.lean) | Top-level end-to-end barriers (`paper_iv_master_rigidity_theorem`, `paper_iv_no_subthreshold_circuit`, `paper_iv_secretShare_branch_blindness`) |

---

## Verification & Empirical Probes

### 1. Lean 4 Build & `#print axioms` Audit
```bash
lake build
```
Expected result: `Build completed successfully (6448 jobs)` with zero `sorry`s and exclusively standard axioms (`[propext, Classical.choice, Quot.sound]`):
```bash
lake env lean --stdin <<'EOF'
import PVsNpLab
open PVsNpLab
#print axioms PVsNpLab.nof_cylinder_xorAccum_discrepancy
#print axioms PVsNpLab.xorAccum_prob_poly_lower_bound
#print axioms PVsNpLab.superlinear_hybrid_lower_bound
#print axioms PVsNpLab.paper_iv_master_rigidity_theorem
#print axioms PVsNpLab.paper_iv_no_subthreshold_circuit
#print axioms PVsNpLab.paper_iv_secretShare_branch_blindness
EOF
```

### 2. Python / `CaDiCaL195` Empirical Probes (`experiments/`)
- `paper4_anti_shortcut_kernel.py`: Dual-distance `IND_2`-CFI anti-shortcut kernels (`bit-fixing immunity`, algebraic immunity, and weighted potential bottleneck search).
- `bipolar_sharing_conservation_probe.py`: Exact `CaDiCaL195` CEGAR Pareto trade-offs between gate count $|C|$ and entanglement budget `sh(C) + bip(C) <= B`, plus Valiant separator stress-tests.
- `cross_separator_rigidity_probe.py`: Cross-separator fiber parity rigidity and cone-shrinking probes on `SecretShare_IND2_CFI` and `AntiShortcut_CFI_Kernel`.

### 3. Rebuilding Paper IV PDF (`papers/`)
```bash
cd papers
tectonic paper_iv.tex
```
