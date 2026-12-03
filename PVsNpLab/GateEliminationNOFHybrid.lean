import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import PVsNpLab.DynamicSeparatorDecomposition

/-!
Copyright (c) 2026 Prathik Naidu. All rights reserved.
Released under Apache 2.0 license.

# Hybrid Gate-Elimination & Dynamic NOF Separator Rigidity (Module #29)

Unifies Paper III linear block gate-elimination (`> 6N` gate threshold on `xorAccum`,
`BlockGateElimination.lean` & `AntiShortcutBlockElimination.lean`) with Module #28's dynamic
adaptive NOF separator rigidity (`DynamicSeparatorDecomposition.lean`):

1. **Hybrid Gate-or-Entanglement Potential (`HybridPotential`):**
   - `hybridPotential α D := D.length + α * GenDAG.sharedWireCount D`.
   - `hybridPotential_le_mul_length`: `hybridPotential α D ≤ (1 + α) * D.length`.
   - `hybrid_gate_or_nof_cost`: combines weighted block gate elimination and entanglement
     conservation (`gate_or_entanglement_lower_bound`) to force any separating `GenDAG` `D`
     to pay either high gate count (`t_rounds * stepDelta ≤ W.alpha * D.length`) or high
     shared-wire entanglement (`B + 1 ≤ GenDAG.sharedWireCount D`), yielding a strict lower
     bound on `hybridPotential α D` whenever formula unrolling bounds `T_formula`.
2. **Block Conditioning Preserves Multi-Block NOF Immunity (`MultiBlockImmunityPreservation`):**
   - `blockSlice S j`: projection of a conditioned coordinate set
     `S : Finset (Fin m × Fin (t + 1) × Fin B)` onto block `j : Fin m`.
   - `survivingBlocks S t`: subset of blocks `j : Fin m` with `(blockSlice S j).card ≤ t`.
   - `gate_elimination_preserves_nof_immunity`: conditioning any `S` of size `S.card ≤ c` leaves
     `m' ≥ m - c` (in fact `(t + 1) * bad.card ≤ c` and `m - c / (t + 1) ≤ m'`) uncollapsed
     blocks, every one of which retains `t ≤ Module.finrank (ZMod 2) (ker (shareConstraintMap t B _))`
     via `secretShareLift_affine_fiber_finrank_ge_t` and survives for both `YES` and `NO` witnesses
     via `secretShareLift_forehead_survives`.
3. **Superlinear Hybrid Lower Bound (`SuperlinearHybridBound`):**
   - `superlinear_hybrid_lower_bound`: unifies `blockWidth * (W.alpha * (C₀ + 1)) < stepDelta`
     (`> (C₀ + 1) * N`, e.g., `6N` when `C₀ = 5`) with `dynamic_separator_rigidity`, proving
     BOTH `(C₀ + 1) * N + α * (B + 1) < hybridPotential α D` AND
     `r_min + (B + 1) ≤ T.depth + GenDAG.sharedWireCount D`.
-/

namespace PVsNpLab

section HybridPotential

/-- Hybrid structural complexity potential `Φ(D) = gateCount(D) + α * sharedWireCount(D)`. -/
def hybridPotential {ι : Type*} (α : ℕ) (D : List (GenGate ι)) : ℕ :=
  D.length + α * GenDAG.sharedWireCount D

lemma hybridPotential_le_mul_length {ι : Type*} (α : ℕ) (D : List (GenGate ι)) :
    hybridPotential α D ≤ (1 + α) * D.length := by
  unfold hybridPotential
  have hSh := GenDAG.sharedWireCount_le_length D
  have hMul : α * GenDAG.sharedWireCount D ≤ α * D.length := Nat.mul_le_mul_left α hSh
  calc
    D.length + α * GenDAG.sharedWireCount D ≤ D.length + α * D.length :=
      Nat.add_le_add_left hMul D.length
    _ = (1 + α) * D.length := by ring

/-- **Hybrid Gate-or-NOF Cost (`hybrid_gate_or_nof_cost`):**
    Any `GenDAG` `D` computing `gipXorAccumFn blocks` via a bounded-crossing `AdaptiveWireTree` `T`
    and separating `(Y, N)` under block elimination `(blockWidth, stepDelta, t)` satisfies:
    1. `t * stepDelta ≤ W.alpha * D.length` AND `B + 1 ≤ GenDAG.sharedWireCount D`
       (when `D.length * (2 * D.length + 1) ^ B ≤ T_formula`), yielding
       `t * stepDelta + W.alpha * (α * (B + 1)) ≤ W.alpha * hybridPotential α D`,
    2. Joint adaptive depth-plus-entanglement lower bound `r_min + (B + 1) ≤ T.depth + sharedWireCount D`. -/
theorem hybrid_gate_or_nof_cost {m k n r_min : ℕ} (hk : 1 ≤ k) (α : ℕ)
    (P : NOFPartition n k) (blocks : Fin m → Fin k → Fin n)
    (hIn : ∀ j i, blocks j i ∈ P.parts i)
    (hInj : ∀ i : Fin k, Function.Injective (fun j => blocks j i))
    (D : List (GenGate (Fin n))) (T : AdaptiveWireTree n)
    (hComp : T.eval D = gipXorAccumFn blocks)
    (hQ : T.queriesBounded P D)
    (hThreshold : ∀ r : ℕ, r < r_min →
      ((2 ^ r : ℝ) * (2 ^ n : ℝ)) ^ (2 ^ k) * (1 - 2 / (2 : ℝ) ^ k) ^ m <
        ((Finset.univ.filter (fun ρ => gipXorAccumFn blocks ρ = true)).card : ℝ) ^ (2 ^ k))
    (W : DAGPotentialWeights)
    (BlockInv : ℕ → Finset (Fin n → Bool) → Finset (Fin n → Bool) → Prop)
    (blockWidth stepDelta T_formula B t : ℕ)
    (hStep : ∀ r' (C' : List (GenGate (Fin n))) (Y' N' : Finset (Fin n → Bool)),
      SeparatesPromise C' Y' N' → BlockInv (r' + 1) Y' N' →
      ∃ (S' : Finset (Fin n)) (_val : Fin n → Bool)
        (Y'' N'' : Finset (Fin n → Bool)) (C'' : List (GenGate (Fin n))),
        S'.card ≤ blockWidth ∧
        SeparatesPromise C'' Y'' N'' ∧
        BlockInv r' Y'' N'' ∧
        evalPotential W C'' + stepDelta ≤ evalPotential W C')
    (Y N : Finset (Fin n → Bool))
    (hSep : SeparatesPromise D Y N) (hInv : BlockInv t Y N)
    (hFormulaLB : ∀ F : GenFormula (Fin n), SeparatesFormula F Y N → T_formula < F.gateSize)
    (hSizeCap : D.length * (2 * D.length + 1) ^ B ≤ T_formula) :
    t * stepDelta ≤ W.alpha * D.length ∧
      B + 1 ≤ GenDAG.sharedWireCount D ∧
      t * stepDelta + W.alpha * (α * (B + 1)) ≤ W.alpha * hybridPotential α D ∧
      r_min + (B + 1) ≤ T.depth + GenDAG.sharedWireCount D := by
  have hDyn := dynamic_separator_rigidity hk P blocks hIn hInj D T hComp hQ (le_refl T.depth)
    W BlockInv blockWidth stepDelta T_formula B t hStep Y N hSep hInv hFormulaLB
  have hJoint := dynamic_separator_depth_plus_entanglement_bound hk P blocks hIn hInj D T hComp hQ
    hThreshold hFormulaLB hSep hSizeCap
  have hEnt : B + 1 ≤ GenDAG.sharedWireCount D := by
    by_contra hLow
    have hLe : GenDAG.sharedWireCount D ≤ B := by omega
    have hBlow := low_sharing_forces_large_dag hFormulaLB D hSep hLe
    omega
  have hGate : t * stepDelta ≤ W.alpha * D.length := hDyn.2.1
  have hPhi : t * stepDelta + W.alpha * (α * (B + 1)) ≤ W.alpha * hybridPotential α D := by
    have hMulAlpha : α * (B + 1) ≤ α * GenDAG.sharedWireCount D := Nat.mul_le_mul_left α hEnt
    have hMulW : W.alpha * (α * (B + 1)) ≤ W.alpha * (α * GenDAG.sharedWireCount D) :=
      Nat.mul_le_mul_left W.alpha hMulAlpha
    calc
      t * stepDelta + W.alpha * (α * (B + 1))
          ≤ W.alpha * D.length + W.alpha * (α * GenDAG.sharedWireCount D) :=
            Nat.add_le_add hGate hMulW
      _ = W.alpha * hybridPotential α D := by
            unfold hybridPotential
            ring
  exact ⟨hGate, hEnt, hPhi, hJoint⟩

end HybridPotential

section MultiBlockImmunityPreservation

/-- Coordinate slice of `S : Finset (Fin m × Fin (t + 1) × Fin B)` inside block `j : Fin m`. -/
def blockSlice {m t B : ℕ} (S : Finset (Fin m × Fin (t + 1) × Fin B)) (j : Fin m) :
    Finset (Fin (t + 1) × Fin B) :=
  (S.filter (fun p => p.1 = j)).image Prod.snd

/-- Subset of blocks `j : Fin m` whose conditioned slice has size `≤ t`. -/
def survivingBlocks {m t B : ℕ} (S : Finset (Fin m × Fin (t + 1) × Fin B)) :
    Finset (Fin m) :=
  Finset.univ.filter (fun j => (blockSlice S j).card ≤ t)

lemma sum_blockSlice_card_eq {m t B : ℕ} (S : Finset (Fin m × Fin (t + 1) × Fin B)) :
    ∑ j : Fin m, (blockSlice S j).card = S.card := by
  have hEach : ∀ j : Fin m, (blockSlice S j).card = (S.filter (fun p => p.1 = j)).card := by
    intro j
    unfold blockSlice
    refine Finset.card_image_of_injOn ?_
    intro p₁ hp₁ p₂ hp₂ hSnd
    have h1 := (Finset.mem_filter.mp hp₁).2
    have h2 := (Finset.mem_filter.mp hp₂).2
    exact Prod.ext (h1.trans h2.symm) hSnd
  simp_rw [hEach]
  have hFib := Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset (Fin m)))
    (g := Prod.fst) (fun _ _ => Finset.mem_univ _) (fun _ => (1 : ℕ))
  simpa using hFib

/-- **Block Elimination Preserves NOF & Affine Fiber Immunity (`gate_elimination_preserves_nof_immunity`):**
    Conditioning any set `S` of at most `c` coordinates across `m` `secretShareLift t B` blocks
    collapses at most `c / (t + 1) ≤ c` blocks, leaving `m' ≥ m - c` (and `m - c / (t + 1) ≤ m'`)
    surviving blocks `j ∈ survivingBlocks S` where:
    1. `(blockSlice S j).card ≤ t`,
    2. `t ≤ Module.finrank (ZMod 2) (LinearMap.ker (shareConstraintMap t B (blockSlice S j)))`
       (when `2 ≤ B`), and
    3. Both `YES` and `NO` witnesses of `secretShareLift t B` survive every assignment on `blockSlice S j`. -/
theorem gate_elimination_preserves_nof_immunity {m t B c : ℕ} (hB : 2 ≤ B)
    (S : Finset (Fin m × Fin (t + 1) × Fin B)) (hS : S.card ≤ c)
    (Y₀ N₀ : Finset (Fin B → Bool)) (hY : Y₀.Nonempty) (hN : N₀.Nonempty) :
    m - c / (t + 1) ≤ (survivingBlocks S).card ∧
      m - c ≤ (survivingBlocks S).card ∧
      (∀ j ∈ survivingBlocks S,
        (blockSlice S j).card ≤ t ∧
        t ≤ Module.finrank (ZMod 2) (LinearMap.ker (shareConstraintMap t B (blockSlice S j))) ∧
        (∀ val : Fin (t + 1) × Fin B → Bool,
          (∃ y ∈ secretShareLift t B Y₀, ∀ a ∈ blockSlice S j, y a = val a) ∧
          (∃ x ∈ secretShareLift t B N₀, ∀ a ∈ blockSlice S j, x a = val a))) := by
  let bad := Finset.univ.filter (fun j : Fin m => t < (blockSlice S j).card)
  have hPartCard : (survivingBlocks S).card + bad.card = m := by
    have hDisj : Disjoint (survivingBlocks S) bad := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [survivingBlocks, Finset.mem_filter, Finset.mem_univ, true_and] at hj1
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hj2
      omega
    have hUnion : survivingBlocks S ∪ bad = Finset.univ := by
      ext j
      simp only [Finset.mem_union, survivingBlocks, bad, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      omega
    rw [← Finset.card_union_of_disjoint hDisj, hUnion, Finset.card_univ, Fintype.card_fin]
  have hBadMul : bad.card * (t + 1) ≤ c := by
    have hSumBad : bad.card * (t + 1) ≤ ∑ j ∈ bad, (blockSlice S j).card := by
      calc
        bad.card * (t + 1) = ∑ _j ∈ bad, (t + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ j ∈ bad, (blockSlice S j).card := by
              refine Finset.sum_le_sum fun j hj => ?_
              simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              omega
    have hSubSum : ∑ j ∈ bad, (blockSlice S j).card ≤ ∑ j : Fin m, (blockSlice S j).card :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ bad)
    rw [sum_blockSlice_card_eq] at hSubSum
    exact (hSumBad.trans hSubSum).trans hS
  have hBadDiv : bad.card ≤ c / (t + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr hBadMul
  have hBadLeC : bad.card ≤ c := hBadDiv.trans (Nat.div_le_self c (t + 1))
  refine ⟨by omega, by omega, ?_⟩
  intro j hj
  have hjLe : (blockSlice S j).card ≤ t := by
    simpa [survivingBlocks] using hj
  exact ⟨hjLe,
    secretShareLift_affine_fiber_finrank_ge_t hB (blockSlice S j) hjLe,
    fun val => secretShareLift_forehead_survives Y₀ N₀ hY hN (blockSlice S j) hjLe val⟩

end MultiBlockImmunityPreservation

section SuperlinearHybridBound

/-- **Superlinear Hybrid Lower Bound (`superlinear_hybrid_lower_bound`):**
    Combines super-threshold block gate elimination (`blockWidth * (W.alpha * (C₀ + 1)) < stepDelta`,
    e.g., `> 6N` when `C₀ = 5`) with Module #28's `dynamic_separator_rigidity` for any `GenDAG` `D`
    computed via a bounded-crossing adaptive conditioning tree `T`:
    - `(C₀ + 1) * N + α * (B + 1) < hybridPotential α D` (strict super-`6N` + entanglement bound),
    - `r_min + (B + 1) ≤ T.depth + GenDAG.sharedWireCount D`, and
    - `t_rounds * stepDelta + W.alpha * (α * (B + 1)) ≤ W.alpha * hybridPotential α D`. -/
theorem superlinear_hybrid_lower_bound {m k n r_min : ℕ} (hk : 1 ≤ k) (α : ℕ)
    (P : NOFPartition n k) (blocks : Fin m → Fin k → Fin n)
    (hIn : ∀ j i, blocks j i ∈ P.parts i)
    (hInj : ∀ i : Fin k, Function.Injective (fun j => blocks j i))
    (D : List (GenGate (Fin n))) (T : AdaptiveWireTree n)
    (hComp : T.eval D = gipXorAccumFn blocks)
    (hQ : T.queriesBounded P D)
    (hThreshold : ∀ r : ℕ, r < r_min →
      ((2 ^ r : ℝ) * (2 ^ n : ℝ)) ^ (2 ^ k) * (1 - 2 / (2 : ℝ) ^ k) ^ m <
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
    (hSizeCap : D.length * (2 * D.length + 1) ^ B ≤ T_formula) :
    (C₀ + 1) * N + α * (B + 1) < hybridPotential α D ∧
      (C₀ + 1) * N < D.length ∧
      r_min + (B + 1) ≤ T.depth + GenDAG.sharedWireCount D ∧
      t_rounds * stepDelta + W.alpha * (α * (B + 1)) ≤ W.alpha * hybridPotential α D := by
  rcases hybrid_gate_or_nof_cost hk α P blocks hIn hInj D T hComp hQ hThreshold W BlockInv
    blockWidth stepDelta T_formula B t_rounds hStep Y L_no hSep hInv hFormulaLB hSizeCap with
    ⟨hGate, hEnt, hPhi, hJoint⟩
  have hPosRounds : 0 < t_rounds := by
    by_contra hZero
    have hr0 : t_rounds = 0 := by omega
    rw [hr0, zero_mul] at hCov
    omega
  have hStrictW : W.alpha * ((C₀ + 1) * N) < t_rounds * stepDelta := by
    calc
      W.alpha * ((C₀ + 1) * N)
          ≤ W.alpha * ((C₀ + 1) * (t_rounds * blockWidth)) :=
            Nat.mul_le_mul_left W.alpha (Nat.mul_le_mul_left (C₀ + 1) hCov)
      _ = t_rounds * (blockWidth * (W.alpha * (C₀ + 1))) := by ring
      _ < t_rounds * stepDelta := Nat.mul_lt_mul_of_pos_left hRate hPosRounds
  have hGateStrict : (C₀ + 1) * N < D.length :=
    Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hStrictW hGate)
  have hHybridStrict : (C₀ + 1) * N + α * (B + 1) < hybridPotential α D := by
    unfold hybridPotential
    have hMulAlpha : α * (B + 1) ≤ α * GenDAG.sharedWireCount D := Nat.mul_le_mul_left α hEnt
    omega
  exact ⟨hHybridStrict, hGateStrict, hJoint, hPhi⟩

end SuperlinearHybridBound

end PVsNpLab
