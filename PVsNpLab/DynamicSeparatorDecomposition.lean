import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import PVsNpLab.NOFSeparatorRigidity

/-!
Copyright (c) 2026 Prathik Naidu. All rights reserved.
Released under Apache 2.0 license.

# Dynamic Adaptive Separator Decomposition & NOF Rigidity (Module #28)

Builds on `PVsNpLab.NOFSeparatorRigidity` (Module #25) and `PVsNpLab.CrossSeparatorRigidity`
(Module #24) to generalize static separator wire sets `S` to adaptive decision-tree
decompositions (`AdaptiveWireTree`) over unrestricted `GenDAG` circuits:

1. **Adaptive Wire Query Trees (`AdaptiveWireTrees`):**
   - `AdaptiveWireTree n`: binary decision tree branching on internal circuit wire values
     `actualWireAssign D ρ wireIdx`.
   - `AdaptiveWireTree.depth`, `AdaptiveWireTree.eval`, `AdaptiveWireTree.leafDomains`,
     `AdaptiveWireTree.trueLeaves`.
   - `adaptive_leafDomains_length_le`: at most `2 ^ T.depth` leaf sub-domains.
   - `adaptive_leafDomains_partition`: `Finset.univ` is partitioned across leaf sub-domains,
     each monochromatic for `T.eval D`, and `{ρ | T.eval D ρ = true}` equals the union of
     `trueLeaves D T`.
2. **Cylinder-Intersection Collapse (`AdaptiveCylinderCollapse`):**
   - `AdaptiveWireTree.queriesBounded P D T`: every queried wire `w < D.length` along `T` has
     `(P.touchedParts (wireCone ∅ D (D.length - 1 - w))).card < k`.
   - `adaptive_leaf_is_cylinder_intersection`: every leaf sub-domain of a bounded-crossing
     `AdaptiveWireTree` is a `k`-party `IsCylinderIntersection P`.
3. **Dynamic Separator Rigidity (`DynamicSeparatorRigidityBound`):**
   - `adaptive_tree_xorAccum_size_bound`: bounds `|Acc(gipXorAccumFn blocks)| ^ (2 ^ k)` by
     `((2 ^ r : ℝ) * 2 ^ n) ^ (2 ^ k) * (1 - 2 / 2 ^ k) ^ m` for any depth-`≤ r` bounded-crossing
     `AdaptiveWireTree` computing `gipXorAccumFn blocks`.
   - `dynamic_separator_rigidity` & `dynamic_separator_depth_plus_entanglement_bound`: couples
     the adaptive tree BNS bound with `gate_or_entanglement_lower_bound` (`EntanglementConservation`)
     to enforce `r_min + (B + 1) ≤ T.depth + GenDAG.sharedWireCount D`.
-/

namespace PVsNpLab

section AdaptiveWireTrees

/-- Adaptive binary decision tree of depth `≤ r` querying internal `GenDAG` wire values. -/
inductive AdaptiveWireTree (n : ℕ) where
  | leaf (ans : Bool) : AdaptiveWireTree n
  | branch (wireIdx : ℕ) (lo hi : AdaptiveWireTree n) : AdaptiveWireTree n

/-- Query depth of an `AdaptiveWireTree`. -/
def AdaptiveWireTree.depth {n : ℕ} : AdaptiveWireTree n → ℕ
  | .leaf _ => 0
  | .branch _ lo hi => 1 + max lo.depth hi.depth

/-- Evaluate an `AdaptiveWireTree` on `ρ : Fin n → Bool` by querying `actualWireAssign D ρ`. -/
def AdaptiveWireTree.eval {n : ℕ} (D : List (GenGate (Fin n))) :
    AdaptiveWireTree n → (Fin n → Bool) → Bool
  | .leaf ans, _ => ans
  | .branch w lo hi, ρ => if actualWireAssign D ρ w then hi.eval D ρ else lo.eval D ρ

/-- List of `(subdomain, leafLabel)` pairs induced by all root-to-leaf paths of `T`. -/
def AdaptiveWireTree.leafDomains {n : ℕ} (D : List (GenGate (Fin n))) :
    AdaptiveWireTree n → List (Finset (Fin n → Bool) × Bool)
  | .leaf ans => [(Finset.univ, ans)]
  | .branch w lo hi =>
      (lo.leafDomains D).map (fun p => (p.1.filter (fun ρ => actualWireAssign D ρ w = false), p.2)) ++
      (hi.leafDomains D).map (fun p => (p.1.filter (fun ρ => actualWireAssign D ρ w = true), p.2))

/-- Leaf subdomains whose label is `true`. -/
noncomputable def AdaptiveWireTree.trueLeaves {n : ℕ} (D : List (GenGate (Fin n)))
    (T : AdaptiveWireTree n) : Finset (Finset (Fin n → Bool)) := by
  classical
  exact ((T.leafDomains D).toFinset.filter (fun p => p.2 = true)).image Prod.fst

/-- An `AdaptiveWireTree` induces at most `2 ^ T.depth` leaf sub-domains. -/
theorem adaptive_leafDomains_length_le {n : ℕ} (D : List (GenGate (Fin n))) :
    ∀ T : AdaptiveWireTree n, (T.leafDomains D).length ≤ 2 ^ T.depth
  | .leaf _ => by simp [AdaptiveWireTree.leafDomains, AdaptiveWireTree.depth]
  | .branch w lo hi => by
    have hLo := adaptive_leafDomains_length_le D lo
    have hHi := adaptive_leafDomains_length_le D hi
    have hPowLo : 2 ^ lo.depth ≤ 2 ^ max lo.depth hi.depth :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hPowHi : 2 ^ hi.depth ≤ 2 ^ max lo.depth hi.depth :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    simp only [AdaptiveWireTree.leafDomains, List.length_append, List.length_map,
      AdaptiveWireTree.depth]
    rw [Nat.add_comm 1 (max lo.depth hi.depth), pow_succ]
    omega

theorem adaptive_trueLeaves_card_le {n : ℕ} (D : List (GenGate (Fin n)))
    (T : AdaptiveWireTree n) :
    (T.trueLeaves D).card ≤ 2 ^ T.depth := by
  classical
  calc
    (T.trueLeaves D).card
        ≤ ((T.leafDomains D).toFinset.filter (fun p => p.2 = true)).card :=
          Finset.card_image_le
    _ ≤ (T.leafDomains D).toFinset.card := Finset.card_filter_le _ _
    _ ≤ (T.leafDomains D).length := List.toFinset_card_le _
    _ ≤ 2 ^ T.depth := adaptive_leafDomains_length_le D T

/-- Every input `ρ` lands in a leaf subdomain with matching label, and every leaf subdomain is
    monochromatic for `T.eval D`. -/
theorem adaptive_leafDomains_partition {n : ℕ} (D : List (GenGate (Fin n))) :
    ∀ (T : AdaptiveWireTree n),
      (∀ ρ : Fin n → Bool, ∃ p ∈ T.leafDomains D, ρ ∈ p.1 ∧ p.2 = T.eval D ρ) ∧
      (∀ p ∈ T.leafDomains D, ∀ ρ ∈ p.1, T.eval D ρ = p.2)
  | .leaf ans => by
    refine ⟨fun ρ => ⟨(Finset.univ, ans), by simp [AdaptiveWireTree.leafDomains],
      Finset.mem_univ ρ, rfl⟩, ?_⟩
    intro p hp ρ _
    simp only [AdaptiveWireTree.leafDomains, List.mem_singleton] at hp
    subst hp
    rfl
  | .branch w lo hi => by
    rcases adaptive_leafDomains_partition D lo with ⟨hLoCov, hLoMono⟩
    rcases adaptive_leafDomains_partition D hi with ⟨hHiCov, hHiMono⟩
    constructor
    · intro ρ
      cases hW : actualWireAssign D ρ w
      · rcases hLoCov ρ with ⟨p, hpMem, hpIn, hpEq⟩
        refine ⟨(p.1.filter (fun r => actualWireAssign D r w = false), p.2), ?_, ?_, ?_⟩
        · simp only [AdaptiveWireTree.leafDomains, List.mem_append, List.mem_map]
          exact Or.inl ⟨p, hpMem, rfl⟩
        · simp [hpIn, hW]
        · simpa [AdaptiveWireTree.eval, hW] using hpEq
      · rcases hHiCov ρ with ⟨p, hpMem, hpIn, hpEq⟩
        refine ⟨(p.1.filter (fun r => actualWireAssign D r w = true), p.2), ?_, ?_, ?_⟩
        · simp only [AdaptiveWireTree.leafDomains, List.mem_append, List.mem_map]
          exact Or.inr ⟨p, hpMem, rfl⟩
        · simp [hpIn, hW]
        · simpa [AdaptiveWireTree.eval, hW] using hpEq
    · intro p hp ρ hρ
      simp only [AdaptiveWireTree.leafDomains, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hqMem, rfl⟩ | ⟨q, hqMem, rfl⟩
      · simp only [Finset.mem_filter] at hρ
        have hMono := hLoMono q hqMem ρ hρ.1
        simp [AdaptiveWireTree.eval, hρ.2, hMono]
      · simp only [Finset.mem_filter] at hρ
        have hMono := hHiMono q hqMem ρ hρ.1
        simp [AdaptiveWireTree.eval, hρ.2, hMono]

theorem adaptive_trueLeaves_cover {n : ℕ} (D : List (GenGate (Fin n)))
    (T : AdaptiveWireTree n) :
    (Finset.univ.filter (fun ρ => T.eval D ρ = true) = (T.trueLeaves D).biUnion id) ∧
    (∀ C ∈ T.trueLeaves D, ∀ ρ ∈ C, T.eval D ρ = true) := by
  classical
  rcases adaptive_leafDomains_partition D T with ⟨hCov, hMono⟩
  constructor
  · ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, id_eq,
      AdaptiveWireTree.trueLeaves, Finset.mem_image, List.mem_toFinset]
    constructor
    · intro hTrue
      rcases hCov ρ with ⟨p, hpMem, hpIn, hpEq⟩
      refine ⟨p.1, ⟨p, ⟨hpMem, ?_⟩, rfl⟩, hpIn⟩
      rw [hpEq, hTrue]
    · rintro ⟨C, ⟨p, ⟨hpMem, hpTrue⟩, rfl⟩, hpIn⟩
      rw [hMono p hpMem ρ hpIn, hpTrue]
  · intro C hC ρ hρ
    simp only [AdaptiveWireTree.trueLeaves, Finset.mem_image, Finset.mem_filter,
      List.mem_toFinset] at hC
    rcases hC with ⟨p, ⟨hpMem, hpTrue⟩, rfl⟩
    rw [hMono p hpMem ρ hρ, hpTrue]

end AdaptiveWireTrees

section AdaptiveCylinderCollapse

/-- Every queried wire `w < D.length` in `T` touches strictly fewer than `k` blocks of `P`. -/
def AdaptiveWireTree.queriesBounded {n k : ℕ} (P : NOFPartition n k)
    (D : List (GenGate (Fin n))) : AdaptiveWireTree n → Prop
  | .leaf _ => True
  | .branch w lo hi =>
      (w < D.length → (P.touchedParts (wireCone ∅ D (D.length - 1 - w))).card < k) ∧
      lo.queriesBounded P D ∧
      hi.queriesBounded P D

private lemma actualWireAssign_of_ge_length {α : Type*} (D : List (GenGate α))
    (ρ : α → Bool) {w : ℕ} (hw : D.length ≤ w) :
    actualWireAssign D ρ w = false := by
  unfold actualWireAssign
  have hLen : (GenDAG.evalPrefix ρ D).reverse.length ≤ w := by
    rw [List.length_reverse, evalPrefix_length_eq]
    exact hw
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hLen]
  rfl

private lemma wireEvent_isCylinderIntersection {n k : ℕ} (hk : 1 ≤ k)
    (P : NOFPartition n k) (D : List (GenGate (Fin n))) (w : ℕ)
    (hBound : w < D.length → (P.touchedParts (wireCone ∅ D (D.length - 1 - w))).card < k)
    (b : Bool) :
    IsCylinderIntersection P (Finset.univ.filter fun ρ => actualWireAssign D ρ w = b) := by
  by_cases hw : w < D.length
  · rcases exists_disjoint_part_of_touchedParts_lt P _ (hBound hw) with ⟨p, hDisj⟩
    let evt : Finset (Fin n → Bool) := Finset.univ.filter fun ρ => actualWireAssign D ρ w = b
    have hCylP : NOFCylinder (P.parts p) evt := by
      dsimp [evt]
      apply nofCylinder_of_disjoint_support (P.parts p) _ hDisj
        (fun ρ => actualWireAssign D ρ w)
      intro r₁ r₂ hAgree
      have hWireIdx : ∀ r, actualWireAssign D r w = GenDAG.wireFn D (D.length - 1 - w) r := by
        intro r
        unfold actualWireAssign GenDAG.wireFn
        have hLen : (GenDAG.evalPrefix r D).length = D.length := evalPrefix_length_eq r D
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_reverse (by omega), hLen]
      rw [hWireIdx r₁, hWireIdx r₂]
      exact wireFn_eq_of_eqOn_fullWireCone D (D.length - 1 - w) r₁ r₂ hAgree
    refine ⟨fun i => if i = p then evt else Finset.univ, ?_, ?_⟩
    · intro i
      by_cases hi : i = p
      · subst hi; simpa using hCylP
      · simp [hi, nofCylinder_univ]
    · intro ρ
      constructor
      · intro hρ i
        by_cases hi : i = p
        · subst hi; simpa [evt] using hρ
        · simp [hi]
      · intro hAll
        have hp := hAll p
        simpa [evt] using hp
  · have hGe : D.length ≤ w := Nat.le_of_not_lt hw
    have hConst : ∀ ρ, actualWireAssign D ρ w = false := fun ρ =>
      actualWireAssign_of_ge_length D ρ hGe
    refine ⟨fun _ => Finset.univ.filter fun ρ => actualWireAssign D ρ w = b, ?_, ?_⟩
    · intro i ρ₁ ρ₂ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hConst ρ₁, hConst ρ₂]
    · intro ρ
      have hi0 : Fin k := ⟨0, hk⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h _ => h, fun h => h hi0⟩

/-- **Adaptive Leaf Cylinder Intersection (`adaptive_leaf_is_cylinder_intersection`):**
    If `1 ≤ k` and every queried wire along `T` touches at most `k - 1` blocks of `P`, then
    every leaf subdomain `p.1` in `T.leafDomains D` (and every `C ∈ T.trueLeaves D`) is an
    `IsCylinderIntersection P`. -/
theorem adaptive_leaf_is_cylinder_intersection {n k : ℕ} (hk : 1 ≤ k)
    (P : NOFPartition n k) (D : List (GenGate (Fin n))) :
    ∀ (T : AdaptiveWireTree n), T.queriesBounded P D →
      ∀ p ∈ T.leafDomains D, IsCylinderIntersection P p.1
  | .leaf _, _, p, hp => by
    simp only [AdaptiveWireTree.leafDomains, List.mem_singleton] at hp
    subst hp
    refine ⟨fun _ => Finset.univ, fun i => nofCylinder_univ (P.parts i), ?_⟩
    intro ρ
    simp
  | .branch w lo hi, hQ, p, hp => by
    rcases hQ with ⟨hw, hLoQ, hHiQ⟩
    simp only [AdaptiveWireTree.leafDomains, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hqMem, rfl⟩ | ⟨q, hqMem, rfl⟩
    · have hQInter := adaptive_leaf_is_cylinder_intersection hk P D lo hLoQ q hqMem
      have hEvt := wireEvent_isCylinderIntersection hk P D w hw false
      dsimp only
      have hEq : q.1.filter (fun ρ => actualWireAssign D ρ w = false) =
          q.1 ∩ Finset.univ.filter (fun ρ => actualWireAssign D ρ w = false) := by
        ext ρ
        simp
      rw [hEq]
      exact isCylinderIntersection_inter hQInter hEvt
    · have hQInter := adaptive_leaf_is_cylinder_intersection hk P D hi hHiQ q hqMem
      have hEvt := wireEvent_isCylinderIntersection hk P D w hw true
      dsimp only
      have hEq : q.1.filter (fun ρ => actualWireAssign D ρ w = true) =
          q.1 ∩ Finset.univ.filter (fun ρ => actualWireAssign D ρ w = true) := by
        ext ρ
        simp
      rw [hEq]
      exact isCylinderIntersection_inter hQInter hEvt

theorem adaptive_trueLeaves_isCylinderIntersection {n k : ℕ} (hk : 1 ≤ k)
    (P : NOFPartition n k) (D : List (GenGate (Fin n))) (T : AdaptiveWireTree n)
    (hQ : T.queriesBounded P D) :
    ∀ C ∈ T.trueLeaves D, IsCylinderIntersection P C := by
  classical
  intro C hC
  simp only [AdaptiveWireTree.trueLeaves, Finset.mem_image, Finset.mem_filter,
    List.mem_toFinset] at hC
  rcases hC with ⟨p, ⟨hpMem, _⟩, rfl⟩
  exact adaptive_leaf_is_cylinder_intersection hk P D T hQ p hpMem

end AdaptiveCylinderCollapse

section DynamicSeparatorRigidityBound

/-- **Adaptive Tree Size-vs-Discrepancy Bound (`adaptive_tree_xorAccum_size_bound`):**
    Any `AdaptiveWireTree` `T` of depth `≤ r` whose queried wires each touch `< k` blocks of `P`
    and which computes `gipXorAccumFn blocks` satisfies:
    `|Acc(gipXorAccumFn blocks)| ^ (2 ^ k) ≤ ((2 ^ r : ℝ) * 2 ^ n) ^ (2 ^ k) * (1 - 2 / 2 ^ k) ^ m`. -/
theorem adaptive_tree_xorAccum_size_bound {m k n r : ℕ} (hk : 1 ≤ k)
    (P : NOFPartition n k) (blocks : Fin m → Fin k → Fin n)
    (hIn : ∀ j i, blocks j i ∈ P.parts i)
    (hInj : ∀ i : Fin k, Function.Injective (fun j => blocks j i))
    (D : List (GenGate (Fin n))) (T : AdaptiveWireTree n)
    (hComp : T.eval D = gipXorAccumFn blocks)
    (hQ : T.queriesBounded P D) (hDepth : T.depth ≤ r) :
    ((Finset.univ.filter (fun ρ => gipXorAccumFn blocks ρ = true)).card : ℝ) ^ (2 ^ k) ≤
      ((2 ^ r : ℝ) * (2 ^ n : ℝ)) ^ (2 ^ k) * (1 - 2 / (2 : ℝ) ^ k) ^ m := by
  classical
  rcases adaptive_trueLeaves_cover D T with ⟨hCover, hMono⟩
  let ℱ := T.trueLeaves D
  have hℱCard : ℱ.card ≤ 2 ^ r :=
    (adaptive_trueLeaves_card_le D T).trans (Nat.pow_le_pow_right (by omega) hDepth)
  have hℱCyl : ∀ C ∈ ℱ, IsCylinderIntersection P C :=
    adaptive_trueLeaves_isCylinderIntersection hk P D T hQ
  let accSet := Finset.univ.filter (fun ρ => gipXorAccumFn blocks ρ = true)
  have hAccEq : accSet = ℱ.biUnion id := by
    dsimp [accSet, ℱ]
    simp_rw [← hComp]
    exact hCover
  have hCardLe : (accSet.card : ℝ) ≤ ∑ C ∈ ℱ, (C.card : ℝ) := by
    have hNat : accSet.card ≤ ∑ C ∈ ℱ, C.card := by
      rw [hAccEq]
      exact Finset.card_biUnion_le
    exact_mod_cast hNat
  have hEachBound : ∀ C ∈ ℱ, (C.card : ℝ) ^ (2 ^ k) ≤
      ((2 ^ n : ℝ) ^ (2 ^ k)) * (1 - 2 / (2 : ℝ) ^ k) ^ m := by
    intro C hC
    have hBNS := nof_cylinder_xorAccum_discrepancy hk P blocks hIn hInj (hℱCyl C hC)
    have hDiscEq : discReal (gipXorAccumFn blocks) C = -((C.card : ℝ) / (2 ^ n : ℝ)) := by
      unfold discReal
      have hAllTrue : ∀ ρ ∈ C, signBool (gipXorAccumFn blocks ρ) = -1 := by
        intro ρ hρ
        have hT := hMono C hC ρ hρ
        rw [hComp] at hT
        simp [signBool, hT]
      rw [Finset.sum_congr rfl hAllTrue, Finset.sum_const, nsmul_eq_mul]
      ring
    have hEven : Even (2 ^ k) := even_two.pow_of_ne_zero (by omega)
    rw [hDiscEq, hEven.neg_pow, div_pow] at hBNS
    have hTwoPowPos : 0 < (2 ^ n : ℝ) ^ (2 ^ k) := by positivity
    exact ((div_le_iff₀ hTwoPowPos).mp hBNS).trans_eq (mul_comm _ _)
  have hOneSubNonneg : 0 ≤ 1 - 2 / (2 : ℝ) ^ k := by
    have h2K : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      have : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
      exact_mod_cast this
    have hDiv : 2 / (2 : ℝ) ^ k ≤ 1 := (div_le_one (by positivity)).mpr h2K
    linarith
  have hPowSubNonneg : 0 ≤ ((1 - 2 / (2 : ℝ) ^ k) ^ m) ^ ((2 ^ k : ℝ)⁻¹) :=
    Real.rpow_nonneg (pow_nonneg hOneSubNonneg m) _
  have hPerC : ∀ C ∈ ℱ, (C.card : ℝ) ≤
      (2 ^ n : ℝ) * ((1 - 2 / (2 : ℝ) ^ k) ^ m) ^ ((2 ^ k : ℝ)⁻¹) := by
    intro C hC
    have hPow := hEachBound C hC
    have hRhsEq : ((2 ^ n : ℝ) ^ (2 ^ k)) * (1 - 2 / (2 : ℝ) ^ k) ^ m =
        ((2 ^ n : ℝ) * ((1 - 2 / (2 : ℝ) ^ k) ^ m) ^ ((2 ^ k : ℝ)⁻¹)) ^ (2 ^ k) := by
      rw [mul_pow, ← Real.rpow_natCast (((1 - 2 / (2 : ℝ) ^ k) ^ m) ^ ((2 ^ k : ℝ)⁻¹)) (2 ^ k),
        ← Real.rpow_mul (pow_nonneg hOneSubNonneg m)]
      push_cast
      have hNe : (2 ^ k : ℝ) ≠ 0 := by positivity
      rw [inv_mul_cancel₀ hNe, Real.rpow_one]
    rw [hRhsEq] at hPow
    exact le_of_pow_le_pow_left₀ (by positivity) (mul_nonneg (by positivity) hPowSubNonneg) hPow
  have hSumLe : (accSet.card : ℝ) ≤
      (2 ^ r : ℝ) * ((2 ^ n : ℝ) * ((1 - 2 / (2 : ℝ) ^ k) ^ m) ^ ((2 ^ k : ℝ)⁻¹)) := by
    calc
      (accSet.card : ℝ) ≤ ∑ C ∈ ℱ, (C.card : ℝ) := hCardLe
      _ ≤ ∑ _C ∈ ℱ, (2 ^ n : ℝ) * ((1 - 2 / (2 : ℝ) ^ k) ^ m) ^ ((2 ^ k : ℝ)⁻¹) :=
            Finset.sum_le_sum hPerC
      _ = (ℱ.card : ℝ) * ((2 ^ n : ℝ) * ((1 - 2 / (2 : ℝ) ^ k) ^ m) ^ ((2 ^ k : ℝ)⁻¹)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 ^ r : ℝ) * ((2 ^ n : ℝ) * ((1 - 2 / (2 : ℝ) ^ k) ^ m) ^ ((2 ^ k : ℝ)⁻¹)) := by
            apply mul_le_mul_of_nonneg_right (by exact_mod_cast hℱCard)
              (mul_nonneg (by positivity) hPowSubNonneg)
  have hPowAll := pow_le_pow_left₀ (by positivity) hSumLe (2 ^ k)
  refine hPowAll.trans_eq ?_
  rw [mul_pow, mul_pow,
    ← Real.rpow_natCast (((1 - 2 / (2 : ℝ) ^ k) ^ m) ^ ((2 ^ k : ℝ)⁻¹)) (2 ^ k),
    ← Real.rpow_mul (pow_nonneg hOneSubNonneg m)]
  push_cast
  have hNe : (2 ^ k : ℝ) ≠ 0 := by positivity
  rw [inv_mul_cancel₀ hNe, Real.rpow_one]
  ring

/-- **Dynamic Separator Rigidity (`dynamic_separator_rigidity`):**
    Extends `nof_separator_rigidity_bound` to adaptive conditioning trees `T` of depth `≤ r`,
    proving simultaneously:
    1. BNS discrepancy upper bound `|Acc(gipXorAccumFn)|^(2^k) ≤ (2^r * 2^n)^(2^k) * (1 - 2/2^k)^m`,
    2. Weighted potential lower bound `t * stepDelta ≤ W.alpha * D.length`, and
    3. Entanglement conservation `B + 1 ≤ sharedWireCount D ∨ T_formula < |D| * (2|D| + 1)^B`. -/
theorem dynamic_separator_rigidity {m k n r : ℕ} (hk : 1 ≤ k)
    (P : NOFPartition n k) (blocks : Fin m → Fin k → Fin n)
    (hIn : ∀ j i, blocks j i ∈ P.parts i)
    (hInj : ∀ i : Fin k, Function.Injective (fun j => blocks j i))
    (D : List (GenGate (Fin n))) (T : AdaptiveWireTree n)
    (hComp : T.eval D = gipXorAccumFn blocks)
    (hQ : T.queriesBounded P D) (hDepth : T.depth ≤ r)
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
    (hFormulaLB : ∀ F : GenFormula (Fin n), SeparatesFormula F Y N → T_formula < F.gateSize) :
    ((Finset.univ.filter (fun ρ => gipXorAccumFn blocks ρ = true)).card : ℝ) ^ (2 ^ k) ≤
        ((2 ^ r : ℝ) * (2 ^ n : ℝ)) ^ (2 ^ k) * (1 - 2 / (2 : ℝ) ^ k) ^ m ∧
      t * stepDelta ≤ W.alpha * D.length ∧
      (B + 1 ≤ GenDAG.sharedWireCount D ∨
        T_formula < D.length * (2 * D.length + 1) ^ B) :=
  ⟨adaptive_tree_xorAccum_size_bound hk P blocks hIn hInj D T hComp hQ hDepth,
    gate_or_entanglement_lower_bound W BlockInv blockWidth stepDelta T_formula B t
      hStep D Y N hSep hInv hFormulaLB⟩

/-- **Joint Adaptive Tree Depth + Entanglement Lower Bound:**
    Under threshold `hThreshold` (ruling out adaptive trees of depth `< r_min`) and formula
    unrolling cap `hSizeCap`, EVERY bounded-crossing adaptive decomposition `T` satisfies
    `r_min + (B + 1) ≤ T.depth + GenDAG.sharedWireCount D`. -/
theorem dynamic_separator_depth_plus_entanglement_bound {m k n r_min : ℕ} (hk : 1 ≤ k)
    (P : NOFPartition n k) (blocks : Fin m → Fin k → Fin n)
    (hIn : ∀ j i, blocks j i ∈ P.parts i)
    (hInj : ∀ i : Fin k, Function.Injective (fun j => blocks j i))
    (D : List (GenGate (Fin n))) (T : AdaptiveWireTree n)
    (hComp : T.eval D = gipXorAccumFn blocks)
    (hQ : T.queriesBounded P D)
    (hThreshold : ∀ r : ℕ, r < r_min →
      ((2 ^ r : ℝ) * (2 ^ n : ℝ)) ^ (2 ^ k) * (1 - 2 / (2 : ℝ) ^ k) ^ m <
        ((Finset.univ.filter (fun ρ => gipXorAccumFn blocks ρ = true)).card : ℝ) ^ (2 ^ k))
    {T_formula B : ℕ} {Y N : Finset (Fin n → Bool)}
    (hFormulaLB : ∀ F : GenFormula (Fin n), SeparatesFormula F Y N → T_formula < F.gateSize)
    (hSep : SeparatesPromise D Y N)
    (hSizeCap : D.length * (2 * D.length + 1) ^ B ≤ T_formula) :
    r_min + (B + 1) ≤ T.depth + GenDAG.sharedWireCount D := by
  have hBNS := adaptive_tree_xorAccum_size_bound hk P blocks hIn hInj D T hComp hQ (le_refl T.depth)
  have hRMin : r_min ≤ T.depth := by
    by_contra hLt
    have hStrict := hThreshold T.depth (by omega)
    exact (not_le_of_gt hStrict) hBNS
  have hEnt : B + 1 ≤ GenDAG.sharedWireCount D := by
    by_contra hLow
    have hLe : GenDAG.sharedWireCount D ≤ B := by omega
    have hBlow := low_sharing_forces_large_dag hFormulaLB D hSep hLe
    omega
  exact Nat.add_le_add hRMin hEnt

end DynamicSeparatorRigidityBound

end PVsNpLab
