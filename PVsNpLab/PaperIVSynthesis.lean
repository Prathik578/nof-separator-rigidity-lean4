import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import PVsNpLab.RazborovSmolenskyLiftedBarrier
import PVsNpLab.GateEliminationNOFHybrid

/-!
Copyright (c) 2026 Prathik Naidu. All rights reserved.
Released under Apache 2.0 license.

# Paper IV Master Rigidity Synthesis (Module #30)

Capstone synthesis module aggregating Modules #24–#29:
- Module #24 (`CrossSeparatorRigidity.lean`): `secretShare_small_cone_all_blind`,
  `separator_branches_all_blind`.
- Module #25 (`NOFSeparatorRigidity.lean`): `nof_separator_size_lower_bound`,
  `nof_separator_rigidity_bound`, `nof_separator_plus_entanglement_bound`,
  `secretShareLift_forehead_survives`, `secretShareLift_affine_fiber_finrank_ge_t`.
- Module #26 (`AlgebraicDegreeNOFCollapse.lean`): `xorAccum_poly_approx_discrepancy`,
  `circuit_degree_nof_rigidity`.
- Module #27 (`RazborovSmolenskyLiftedBarrier.lean`): `xorAccum_prob_poly_lower_bound_scaled`,
  `secretShare_xorAccum_prob_poly_obstruction`.
- Module #28 (`DynamicSeparatorDecomposition.lean`): `adaptive_leaf_is_cylinder_intersection`,
  `dynamic_separator_rigidity`, `dynamic_separator_depth_plus_entanglement_bound`.
- Module #29 (`GateEliminationNOFHybrid.lean`): `hybrid_gate_or_nof_cost`,
  `gate_elimination_preserves_nof_immunity`, `superlinear_hybrid_lower_bound`.

## Main Capstone Theorems
- `paper_iv_master_rigidity_theorem`: single unifying theorem combining superlinear gate count,
  hybrid potential, static + dynamic adaptive NOF separator rigidity, deterministic + probabilistic
  `ZMod 2` degree lower bounds, formula depth lower bound, and multi-block `secretShareLift`
  affine fiber & bit-fixing immunity.
- `paper_iv_no_subthreshold_circuit`: rules out any circuit simultaneously achieving sub-threshold
  gate count, shallow adaptive/static NOF separators, low entanglement, or low algebraic degree.
- `paper_iv_secretShare_branch_blindness`: integrates small-cone branch blindness (Module #24)
  with uncollapsed multi-block affine immunity (Module #29).
-/

namespace PVsNpLab

section PaperIVCapstone

/-- **Paper IV Master Rigidity Theorem (`paper_iv_master_rigidity_theorem`):**
    Aggregates Modules #24–#29 for `xorAccum` over `m * 2 ^ k` disjoint `k`-party `AND_k` blocks
    coupled with `secretShareLift` blocks, simultaneously establishing:
    1. Superlinear gate count `(C₀ + 1) * N < D.length` and hybrid potential
       `(C₀ + 1) * N + α * (B + 1) < hybridPotential α D`,
    2. Entanglement conservation `B + 1 ≤ GenDAG.sharedWireCount D`, static separator rigidity
       `s_min + (B + 1) ≤ S.card + GenDAG.sharedWireCount D`, and dynamic adaptive tree rigidity
       `r_min + (B + 1) ≤ T.depth + GenDAG.sharedWireCount D`,
    3. Probabilistic polynomial degree `k ≤ d`, unrolled formula depth `k ≤ 2 ^ (rootFormula D).depth`,
       and deterministic correlation collapse for every degree `< k` polynomial,
    4. Multi-block `secretShareLift` survival (`m_share - c / (t + 1) ≤ (survivingBlocks S_share).card`)
       with `ZMod 2` affine kernel rank `≥ t` and surviving `YES`/`NO` witnesses, and
    5. Impossibility of any sub-threshold gate count, NOF separator, entanglement, or degree escape. -/
theorem paper_iv_master_rigidity_theorem
    {m k n s_min r_min d m_share t B_share c : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hBShare : 2 ≤ B_share)
    (P : NOFPartition n k) (blocks : Fin (m * 2 ^ k) → Fin k → Fin n)
    (hIn : ∀ j i, blocks j i ∈ P.parts i)
    (hInj : ∀ i : Fin k, Function.Injective (fun j => blocks j i))
    (D : List (GenGate (Fin n))) (hCompD : GenDAG.wireFn D 0 = gipXorAccumFn blocks)
    (S : Finset ℕ)
    (hSepCross : ∀ idx ∈ S, idx < D.length →
      (P.touchedParts (wireCone ∅ D (D.length - 1 - idx))).card < k)
    (hResCross : (P.touchedParts (residualCone S D)).card < k)
    (hStaticThresh : ∀ s : ℕ, s < s_min →
      ((2 ^ s : ℝ) * (2 ^ n : ℝ)) ^ (2 ^ k) * (1 - 2 / (2 : ℝ) ^ k) ^ (m * 2 ^ k) <
        ((Finset.univ.filter (fun ρ => gipXorAccumFn blocks ρ = true)).card : ℝ) ^ (2 ^ k))
    (T : AdaptiveWireTree n) (hCompT : T.eval D = gipXorAccumFn blocks)
    (hQ : T.queriesBounded P D)
    (hDynThresh : ∀ r : ℕ, r < r_min →
      ((2 ^ r : ℝ) * (2 ^ n : ℝ)) ^ (2 ^ k) * (1 - 2 / (2 : ℝ) ^ k) ^ (m * 2 ^ k) <
        ((Finset.univ.filter (fun ρ => gipXorAccumFn blocks ρ = true)).card : ℝ) ^ (2 ^ k))
    (α : ℕ) (W : DAGPotentialWeights)
    (BlockInv : ℕ → Finset (Fin n → Bool) → Finset (Fin n → Bool) → Prop)
    (N C₀ blockWidth stepDelta T_formula B t_rounds : ℕ)
    (hPosN : 0 < N) (hCov : N ≤ t_rounds * blockWidth)
    (hRate : blockWidth * (W.alpha * (C₀ + 1)) < stepDelta)
    (hStep : ∀ r' (C' : List (GenGate (Fin n))) (Y' N' : Finset (Fin n → Bool)),
      SeparatesPromise C' Y' N' → BlockInv (r' + 1) Y' N' →
      ∃ (S' : Finset (Fin n)) (_val : Fin n → Bool)
        (Y'' N'' : Finset (Fin n → Bool)) (C'' : List (GenGate (Fin n))),
        S'.card ≤ blockWidth ∧
        SeparatesPromise C'' Y'' N'' ∧
        BlockInv r' Y'' N'' ∧
        evalPotential W C'' + stepDelta ≤ evalPotential W C')
    (Y L_no : Finset (Fin n → Bool))
    (hSep : SeparatesPromise D Y L_no) (hInv : BlockInv t_rounds Y L_no)
    (hFormulaLB : ∀ F : GenFormula (Fin n), SeparatesFormula F Y L_no → T_formula < F.gateSize)
    (hSizeCap : D.length * (2 * D.length + 1) ^ B ≤ T_formula)
    (P_prob : ProbPolyF2 n d) {ε : ℝ}
    (hApprox : ProbApproximates P_prob (gipXorAccumFn blocks) ε)
    (hEps : ε < 1 / 2 - (1 - 2 / (2 : ℝ) ^ k) ^ m / 2)
    (S_share : Finset (Fin m_share × Fin (t + 1) × Fin B_share)) (hSShare : S_share.card ≤ c)
    (Y₀ N₀ : Finset (Fin B_share → Bool)) (hY₀ : Y₀.Nonempty) (hN₀ : N₀.Nonempty) :
    ((C₀ + 1) * N < D.length ∧
      (C₀ + 1) * N + α * (B + 1) < hybridPotential α D) ∧
    (B + 1 ≤ GenDAG.sharedWireCount D ∧
      s_min + (B + 1) ≤ S.card + GenDAG.sharedWireCount D ∧
      r_min + (B + 1) ≤ T.depth + GenDAG.sharedWireCount D) ∧
    (k ≤ d ∧ k ≤ 2 ^ (rootFormula D).depth ∧
      (∀ d' < k, ∀ p : MultilinearPolyF2 n, p.hasDegLe d' →
        (corrReal (GenDAG.wireFn D 0) p.eval) ^ (2 ^ k) ≤
          (1 - 2 / (2 : ℝ) ^ k) ^ (m * 2 ^ k) ∧
        p.eval ≠ GenDAG.wireFn D 0)) ∧
    (m_share - c / (t + 1) ≤ (survivingBlocks S_share).card ∧
      (∀ j ∈ survivingBlocks S_share,
        t ≤ Module.finrank (ZMod 2)
          (LinearMap.ker (shareConstraintMap t B_share (blockSlice S_share j))) ∧
        (∀ val : Fin (t + 1) × Fin B_share → Bool,
          (∃ y ∈ secretShareLift t B_share Y₀, ∀ a ∈ blockSlice S_share j, y a = val a) ∧
          (∃ x ∈ secretShareLift t B_share N₀, ∀ a ∈ blockSlice S_share j, x a = val a)))) ∧
    ¬ (D.length ≤ (C₀ + 1) * N ∨ S.card < s_min ∨ T.depth < r_min ∨
        GenDAG.sharedWireCount D ≤ B ∨ d < k ∨ 2 ^ (rootFormula D).depth < k) := by
  have hmScaled : 1 ≤ m * 2 ^ k := by
    have h2K : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    exact Nat.mul_le_mul hm h2K
  rcases circuit_degree_nof_rigidity hmScaled hk P blocks hIn hInj D hCompD S
    hSepCross hResCross hStaticThresh hFormulaLB hSep hSizeCap with
    ⟨hStaticJoint, hPolyCollapse, hFormulaDepth⟩
  rcases superlinear_hybrid_lower_bound hk α P blocks hIn hInj D T hCompT hQ hDynThresh
    W BlockInv N C₀ blockWidth stepDelta T_formula B t_rounds hPosN hCov hRate hStep
    Y L_no hSep hInv hFormulaLB hSizeCap with
    ⟨hHybridStrict, hGateStrict, hDynJoint, _⟩
  have hProbDeg : k ≤ d :=
    xorAccum_prob_poly_lower_bound_scaled hk P blocks hIn hInj P_prob hApprox hEps
  have hEnt : B + 1 ≤ GenDAG.sharedWireCount D := by
    by_contra hLow
    have hLe : GenDAG.sharedWireCount D ≤ B := by omega
    have hBlow := low_sharing_forces_large_dag hFormulaLB D hSep hLe
    omega
  have hStaticSize := nof_separator_size_lower_bound hk P blocks hIn hInj D hCompD S
    hSepCross hResCross
  have hSMin : s_min ≤ S.card := by
    by_contra hLt
    exact (not_le_of_gt (hStaticThresh S.card (by omega))) hStaticSize
  have hDynSize := adaptive_tree_xorAccum_size_bound hk P blocks hIn hInj D T hCompT hQ
    (le_refl T.depth)
  have hRMin : r_min ≤ T.depth := by
    by_contra hLt
    exact (not_le_of_gt (hDynThresh T.depth (by omega))) hDynSize
  rcases gate_elimination_preserves_nof_immunity hBShare S_share hSShare Y₀ N₀ hY₀ hN₀ with
    ⟨hSurvCard, _, hSurvProps⟩
  refine ⟨⟨hGateStrict, hHybridStrict⟩, ⟨hEnt, hStaticJoint, hDynJoint⟩,
    ⟨hProbDeg, hFormulaDepth, hPolyCollapse⟩, ⟨hSurvCard, ?_⟩, ?_⟩
  · intro j hj
    exact ⟨(hSurvProps j hj).2.1, (hSurvProps j hj).2.2⟩
  · rintro (h1 | h2 | h3 | h4 | h5 | h6) <;> omega

/-- **Sub-Threshold Circuit Impossibility (`paper_iv_no_subthreshold_circuit`):**
    Concise contradiction corollary of `paper_iv_master_rigidity_theorem`: no `GenDAG` computing
    `gipXorAccumFn blocks` can simultaneously escape any of the gate-count, static/adaptive NOF
    separator, entanglement, probabilistic degree, or unrolled-depth thresholds. -/
theorem paper_iv_no_subthreshold_circuit
    {m k n s_min r_min d m_share t B_share c : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hBShare : 2 ≤ B_share)
    (P : NOFPartition n k) (blocks : Fin (m * 2 ^ k) → Fin k → Fin n)
    (hIn : ∀ j i, blocks j i ∈ P.parts i)
    (hInj : ∀ i : Fin k, Function.Injective (fun j => blocks j i))
    (D : List (GenGate (Fin n))) (hCompD : GenDAG.wireFn D 0 = gipXorAccumFn blocks)
    (S : Finset ℕ)
    (hSepCross : ∀ idx ∈ S, idx < D.length →
      (P.touchedParts (wireCone ∅ D (D.length - 1 - idx))).card < k)
    (hResCross : (P.touchedParts (residualCone S D)).card < k)
    (hStaticThresh : ∀ s : ℕ, s < s_min →
      ((2 ^ s : ℝ) * (2 ^ n : ℝ)) ^ (2 ^ k) * (1 - 2 / (2 : ℝ) ^ k) ^ (m * 2 ^ k) <
        ((Finset.univ.filter (fun ρ => gipXorAccumFn blocks ρ = true)).card : ℝ) ^ (2 ^ k))
    (T : AdaptiveWireTree n) (hCompT : T.eval D = gipXorAccumFn blocks)
    (hQ : T.queriesBounded P D)
    (hDynThresh : ∀ r : ℕ, r < r_min →
      ((2 ^ r : ℝ) * (2 ^ n : ℝ)) ^ (2 ^ k) * (1 - 2 / (2 : ℝ) ^ k) ^ (m * 2 ^ k) <
        ((Finset.univ.filter (fun ρ => gipXorAccumFn blocks ρ = true)).card : ℝ) ^ (2 ^ k))
    (W : DAGPotentialWeights)
    (BlockInv : ℕ → Finset (Fin n → Bool) → Finset (Fin n → Bool) → Prop)
    (N C₀ blockWidth stepDelta T_formula B t_rounds : ℕ)
    (hPosN : 0 < N) (hCov : N ≤ t_rounds * blockWidth)
    (hRate : blockWidth * (W.alpha * (C₀ + 1)) < stepDelta)
    (hStep : ∀ r' (C' : List (GenGate (Fin n))) (Y' N' : Finset (Fin n → Bool)),
      SeparatesPromise C' Y' N' → BlockInv (r' + 1) Y' N' →
      ∃ (S' : Finset (Fin n)) (_val : Fin n → Bool)
        (Y'' N'' : Finset (Fin n → Bool)) (C'' : List (GenGate (Fin n))),
        S'.card ≤ blockWidth ∧
        SeparatesPromise C'' Y'' N'' ∧
        BlockInv r' Y'' N'' ∧
        evalPotential W C'' + stepDelta ≤ evalPotential W C')
    (Y L_no : Finset (Fin n → Bool))
    (hSep : SeparatesPromise D Y L_no) (hInv : BlockInv t_rounds Y L_no)
    (hFormulaLB : ∀ F : GenFormula (Fin n), SeparatesFormula F Y L_no → T_formula < F.gateSize)
    (hSizeCap : D.length * (2 * D.length + 1) ^ B ≤ T_formula)
    (P_prob : ProbPolyF2 n d) {ε : ℝ}
    (hApprox : ProbApproximates P_prob (gipXorAccumFn blocks) ε)
    (hEps : ε < 1 / 2 - (1 - 2 / (2 : ℝ) ^ k) ^ m / 2)
    (S_share : Finset (Fin m_share × Fin (t + 1) × Fin B_share)) (hSShare : S_share.card ≤ c)
    (Y₀ N₀ : Finset (Fin B_share → Bool)) (hY₀ : Y₀.Nonempty) (hN₀ : N₀.Nonempty) :
    ¬ (D.length ≤ (C₀ + 1) * N ∨ S.card < s_min ∨ T.depth < r_min ∨
        GenDAG.sharedWireCount D ≤ B ∨ d < k ∨ 2 ^ (rootFormula D).depth < k) :=
  (paper_iv_master_rigidity_theorem hm hk hBShare P blocks hIn hInj D hCompD S
    hSepCross hResCross hStaticThresh T hCompT hQ hDynThresh 1 W BlockInv
    N C₀ blockWidth stepDelta T_formula B t_rounds hPosN hCov hRate hStep
    Y L_no hSep hInv hFormulaLB hSizeCap P_prob hApprox hEps
    S_share hSShare Y₀ N₀ hY₀ hN₀).2.2.2.2

/-- **Module #24–#29 `secretShareLift` Branch Blindness & Surviving Immunity:**
    For any separator wire cut `S_wire` leaving `(residualCone S_wire C).card ≤ t` on a
    `secretShareLift` promise, EVERY conditioned branch `conditionOnWireSet S_wire a C` is blind
    (`CrossSeparatorRigidity`), while any multi-block conditioning `S_share` (`S_share.card ≤ c`)
    leaves `≥ m_share - c / (t + 1)` blocks with uncollapsed `ZMod 2` affine kernel rank `≥ t`. -/
theorem paper_iv_secretShare_branch_blindness
    {m_share t B c : ℕ} (hB : 2 ≤ B)
    (Y₀ N₀ : Finset (Fin B → Bool)) (hY : Y₀.Nonempty) (hN : N₀.Nonempty)
    (C : List (GenGate (Fin (t + 1) × Fin B))) (S_wire : Finset ℕ)
    (hCone : (residualCone S_wire C).card ≤ t)
    (S_share : Finset (Fin m_share × Fin (t + 1) × Fin B)) (hSShare : S_share.card ≤ c) :
    (∀ a : ℕ → Bool,
      ¬ SeparatesPromise (conditionOnWireSet S_wire a C)
        (secretShareLift t B Y₀) (secretShareLift t B N₀)) ∧
    (m_share - c / (t + 1) ≤ (survivingBlocks S_share).card ∧
      ∀ j ∈ survivingBlocks S_share,
        t ≤ Module.finrank (ZMod 2)
          (LinearMap.ker (shareConstraintMap t B (blockSlice S_share j)))) := by
  refine ⟨secretShare_small_cone_all_blind Y₀ N₀ hY hN S_wire C hCone, ?_⟩
  rcases gate_elimination_preserves_nof_immunity hB S_share hSShare Y₀ N₀ hY hN with
    ⟨hCard, _, hProps⟩
  exact ⟨hCard, fun j hj => (hProps j hj).2.1⟩

end PaperIVCapstone

end PVsNpLab
