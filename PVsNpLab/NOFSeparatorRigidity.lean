import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic
import PVsNpLab.CrossSeparatorRigidity

/-!
Copyright (c) 2026 Prathik Naidu. All rights reserved.
Released under Apache 2.0 license.

# Multiparty NOF & Leakage-Resilient Separator Rigidity (Module #25)

Builds directly on `PVsNpLab.CrossSeparatorRigidity` (`24/24` active modules),
`PVsNpLab.EntanglementConservation`, `PVsNpLab.AntiShortcutBlockElimination`, and
`PVsNpLab.SuperlinearDischarge` (`xorAccum`):

## 1. $k$-Party NOF Partition & Cylinder Intersections (`NOFCylinders`)
- `NOFPartition n k`: partition of input coordinates `Fin n` into `k` pairwise-disjoint subsets
  `parts : Fin k → Finset (Fin n)` covering `Fin n`, where party `i` sees all inputs outside
  `parts i`.
- `NOFCylinder X C`: cylinder subset `C : Finset (Fin n → Bool)` independent of coordinates in `X`.
- `IsCylinderIntersection P C`: intersection `⋂ i, cyl i` of `k` party cylinders wrt `P`.

## 2. Separator-to-NOF Simulation (`SeparatorToNOFSimulation`)
- `NOFPartition.touchedParts` & `exists_disjoint_part_of_card_lt`: pigeonhole lemma proving any
  wire cone hitting `< k` partition blocks misses some party's blind spot `parts i` and thus forms
  a valid `NOFCylinder (P.parts i)`.
- `separator_induces_nof_partition` & `separator_fanin_lt_induces_nof_partition`: ANY `GenDAG` `D`
  with separator wire cut `S` (`S.card ≤ s`) whose separator wires and residual cone each touch
  `< k` partition blocks covers `{ρ | GenDAG.wireFn D 0 ρ = true}` by at most `2 ^ s`
  monochromatic `k`-party cylinder intersections.

## 3. BNS Discrepancy & Bit-Fixing / Affine Immunity (`BNSDiscrepancyAndBitFixing`)
- `bns_cylinder_discrepancy_bound`: exact finite Babai–Nisan–Szegedy `2^k`-cube-norm inequality
  `(discReal f C) ^ (2 ^ L.length) ≤ cubeExp P L f` proved from first principles via Cauchy–Schwarz
  and involution `swapOn`.
- `nof_cylinder_xorAccum_discrepancy`: proves that for the `5m + 1` Repeat-Accumulate hash
  `xorAccum` evaluated over `m` disjoint `k`-party `AND_k` blocks (`gipXorAccumFn blocks`), every
  `k`-party cylinder intersection `C` (`1 ≤ k`) satisfies
  `(discReal (gipXorAccumFn blocks) C) ^ (2 ^ k) ≤ (1 - 2 / (2 : ℝ) ^ k) ^ m`.
- `secretShareLift_forehead_survives` & `secretShareLift_affine_fiber_finrank`: links directly to
  `secretShareLift_bitFixingImmune` and proves via `ZMod 2` rank-nullity that fixing any
  coordinate subset `S` (`S.card ≤ t`, e.g. from `k - 1` foreheads) leaves a nonempty affine
  fiber of dimension `≥ t * B - S.card` (and `≥ t` whenever `2 ≤ B`).

## 4. Main Rigidity Theorem (`NOFSeparatorRigidityBound`)
- `nof_separator_size_lower_bound`: combines `separator_induces_nof_partition` and
  `nof_cylinder_xorAccum_discrepancy` to bound `|Acc(gipXorAccumFn)| ^ (2^k)` by
  `((2 ^ S.card) * 2 ^ n) ^ (2^k) * (1 - 2 / 2^k) ^ m`.
- `nof_separator_rigidity_bound` & `nof_separator_plus_entanglement_bound`: unifies the BNS
  separator lower bound with `gate_or_entanglement_lower_bound` (`EntanglementConservation.lean`)
  for joint `S.card + GenDAG.sharedWireCount D` rigidity against bounded-fanout separators.
-/

namespace PVsNpLab

section NOFCylinders

/-- A `k`-party Number-on-the-Forehead (NOF) partition of `Fin n`: `parts i` is the blind spot on
    party `i`'s forehead, so party `i` sees every input bit outside `parts i`. -/
structure NOFPartition (n k : ℕ) where
  parts : Fin k → Finset (Fin n)
  pairwiseDisjoint : ∀ i j : Fin k, i ≠ j → Disjoint (parts i) (parts j)
  covers : ∀ x : Fin n, ∃ i : Fin k, x ∈ parts i

/-- A subset `C : Finset (Fin n → Bool)` is a cylinder for a blind-spot coordinate set `X` iff
    membership in `C` is completely independent of coordinates inside `X`. -/
def NOFCylinder {n : ℕ} (X : Finset (Fin n)) (C : Finset (Fin n → Bool)) : Prop :=
  ∀ ρ₁ ρ₂ : Fin n → Bool, (∀ x : Fin n, x ∉ X → ρ₁ x = ρ₂ x) → (ρ₁ ∈ C ↔ ρ₂ ∈ C)

/-- Canonical `Finset` cylinder intersection of a `k`-tuple of sets `cyl`. -/
noncomputable def cylinderIntersection {n k : ℕ} (cyl : Fin k → Finset (Fin n → Bool)) :
    Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter (fun ρ => ∀ i : Fin k, ρ ∈ cyl i)

/-- A set `C : Finset (Fin n → Bool)` is a `k`-party cylinder intersection wrt `P` iff
    `C = ⋂ i, cyl i` where each `cyl i` is a cylinder independent of `P.parts i`. -/
def IsCylinderIntersection {n k : ℕ} (P : NOFPartition n k) (C : Finset (Fin n → Bool)) : Prop :=
  ∃ cyl : Fin k → Finset (Fin n → Bool),
    (∀ i : Fin k, NOFCylinder (P.parts i) (cyl i)) ∧ (∀ ρ : Fin n → Bool, ρ ∈ C ↔ ∀ i, ρ ∈ cyl i)

lemma nofCylinder_univ {n : ℕ} (X : Finset (Fin n)) :
    NOFCylinder X (Finset.univ : Finset (Fin n → Bool)) := by
  intro _ _ _
  simp

lemma nofCylinder_inter {n : ℕ} {X : Finset (Fin n)} {A B : Finset (Fin n → Bool)}
    (hA : NOFCylinder X A) (hB : NOFCylinder X B) :
    NOFCylinder X (A ∩ B) := by
  intro ρ₁ ρ₂ hEq
  simp only [Finset.mem_inter]
  exact and_congr (hA ρ₁ ρ₂ hEq) (hB ρ₁ ρ₂ hEq)

lemma nofCylinder_of_disjoint_support {n : ℕ} (X V : Finset (Fin n))
    (hDisj : Disjoint V X) (g : (Fin n → Bool) → Bool)
    (hSupp : ∀ ρ₁ ρ₂ : Fin n → Bool, (∀ x ∈ V, ρ₁ x = ρ₂ x) → g ρ₁ = g ρ₂) (target : Bool) :
    NOFCylinder X (Finset.univ.filter fun ρ => g ρ = target) := by
  classical
  intro ρ₁ ρ₂ hOut
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hOnV : ∀ x ∈ V, ρ₁ x = ρ₂ x := by
    intro x hx
    exact hOut x (Finset.disjoint_left.mp hDisj hx)
  rw [hSupp ρ₁ ρ₂ hOnV]

lemma isCylinderIntersection_cylinderIntersection {n k : ℕ} (P : NOFPartition n k)
    (cyl : Fin k → Finset (Fin n → Bool)) (hCyl : ∀ i, NOFCylinder (P.parts i) (cyl i)) :
    IsCylinderIntersection P (cylinderIntersection cyl) := by
  refine ⟨cyl, hCyl, ?_⟩
  intro ρ
  simp [cylinderIntersection]

theorem isCylinderIntersection_inter {n k : ℕ} {P : NOFPartition n k}
    {A B : Finset (Fin n → Bool)}
    (hA : IsCylinderIntersection P A) (hB : IsCylinderIntersection P B) :
    IsCylinderIntersection P (A ∩ B) := by
  rcases hA with ⟨cA, hcA, hMemA⟩
  rcases hB with ⟨cB, hcB, hMemB⟩
  refine ⟨fun i => cA i ∩ cB i, fun i => nofCylinder_inter (hcA i) (hcB i), ?_⟩
  intro ρ
  simp only [Finset.mem_inter, hMemA, hMemB]
  exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

end NOFCylinders

section SeparatorToNOFSimulation

/-- The subset of NOF partition blocks `P.parts i` intersecting coordinate set `V`. -/
noncomputable def NOFPartition.touchedParts {n k : ℕ} (P : NOFPartition n k)
    (V : Finset (Fin n)) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun i => ¬ Disjoint V (P.parts i))

theorem NOFPartition.touchedParts_card_le {n k : ℕ} (P : NOFPartition n k)
    (V : Finset (Fin n)) :
    (P.touchedParts V).card ≤ V.card := by
  classical
  have hEx : ∀ i ∈ P.touchedParts V, ∃ x ∈ V, x ∈ P.parts i := by
    intro i hi
    simp only [NOFPartition.touchedParts, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.not_disjoint_iff.mp hi
  choose f hfV hfPart using fun i : {i // i ∈ P.touchedParts V} => hEx i.1 i.2
  have hInj : Function.Injective f := by
    intro i j hEq
    by_contra hNe
    have hValNe : i.1 ≠ j.1 := fun h => hNe (Subtype.ext h)
    have hDisj := P.pairwiseDisjoint i.1 j.1 hValNe
    have hIn : f i ∈ P.parts i.1 ∩ P.parts j.1 :=
      Finset.mem_inter.mpr ⟨hfPart i, hEq ▸ hfPart j⟩
    exact Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp hIn).1 (Finset.mem_inter.mp hIn).2
  have hSub : Finset.univ.image f ⊆ V := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact hfV i
  calc
    (P.touchedParts V).card = (Finset.univ : Finset {i // i ∈ P.touchedParts V}).card := by
        simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hInj).symm
    _ ≤ V.card := Finset.card_le_card hSub

/-- **Pigeonhole Blind-Spot Lemma:** Any variable set `V` intersecting fewer than `k` partition
    blocks misses at least one party `i`'s blind spot `P.parts i` (`Disjoint V (P.parts i)`). -/
theorem exists_disjoint_part_of_touchedParts_lt {n k : ℕ} (P : NOFPartition n k)
    (V : Finset (Fin n)) (hLt : (P.touchedParts V).card < k) :
    ∃ i : Fin k, Disjoint V (P.parts i) := by
  classical
  by_contra hAll
  push Not at hAll
  have hSub : (Finset.univ : Finset (Fin k)) ⊆ P.touchedParts V := fun i _ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hAll i⟩
  have hLe : k ≤ (P.touchedParts V).card := by
    calc
      k = (Finset.univ : Finset (Fin k)).card := by simp
      _ ≤ (P.touchedParts V).card := Finset.card_le_card hSub
  omega

theorem exists_disjoint_part_of_card_lt {n k : ℕ} (P : NOFPartition n k)
    (V : Finset (Fin n)) (hLt : V.card < k) :
    ∃ i : Fin k, Disjoint V (P.parts i) :=
  exists_disjoint_part_of_touchedParts_lt P V (lt_of_le_of_lt (P.touchedParts_card_le V) hLt)

lemma conditionOnWireSet_filter_lt {α : Type*} (S : Finset ℕ) (a : ℕ → Bool)
    (D : List (GenGate α)) :
    conditionOnWireSet S a D = conditionOnWireSet (S.filter (· < D.length)) a D := by
  have hGen : ∀ T : Finset ℕ, (∀ m, m ∈ T → m < D.length → m ∈ S) →
      (∀ m, m < D.length → m ∈ S → m ∈ T) →
      conditionOnWireSet S a D = conditionOnWireSet T a D := by
    intro T hTS hST
    induction D generalizing T with
    | nil => rfl
    | cons g gs ih =>
      have hIff : gs.length ∈ S ↔ gs.length ∈ T :=
        ⟨fun h => hST gs.length (Nat.lt_succ_self _) h,
         fun h => hTS gs.length h (Nat.lt_succ_self _)⟩
      have hTail := ih T
        (fun m hm hLt => hTS m hm (Nat.lt_succ_of_lt hLt))
        (fun m hLt hm => hST m (Nat.lt_succ_of_lt hLt) hm)
      by_cases hMem : gs.length ∈ S
      · have hMemT : gs.length ∈ T := hIff.mp hMem
        simp [conditionOnWireSet, hMem, hMemT, hTail]
      · have hMemT : gs.length ∉ T := fun h => hMem (hIff.mpr h)
        simp [conditionOnWireSet, hMem, hMemT, hTail]
  exact hGen (S.filter (· < D.length))
    (fun m hm _ => (Finset.mem_filter.mp hm).1)
    (fun m hLt hm => Finset.mem_filter.mpr ⟨hm, hLt⟩)

lemma wireCone_filter_lt {α : Type*} [DecidableEq α] (S : Finset ℕ)
    (D : List (GenGate α)) (k : ℕ) :
    wireCone S D k = wireCone (S.filter (· < D.length)) D k := by
  have hGen : ∀ T : Finset ℕ, (∀ m, m ∈ T → m < D.length → m ∈ S) →
      (∀ m, m < D.length → m ∈ S → m ∈ T) → wireCone S D k = wireCone T D k := by
    intro T hTS hST
    induction D generalizing k T with
    | nil => simp [wireCone]
    | cons g gs ih =>
      have hTailTS : ∀ m, m ∈ T → m < gs.length → m ∈ S := fun m hm hLt =>
        hTS m hm (Nat.lt_succ_of_lt hLt)
      have hTailST : ∀ m, m < gs.length → m ∈ S → m ∈ T := fun m hLt hm =>
        hST m (Nat.lt_succ_of_lt hLt) hm
      cases k with
      | zero =>
        have hIff : gs.length ∈ S ↔ gs.length ∈ T :=
          ⟨fun h => hST gs.length (Nat.lt_succ_self _) h,
           fun h => hTS gs.length h (Nat.lt_succ_self _)⟩
        by_cases hMem : gs.length ∈ S
        · have hMemT : gs.length ∈ T := hIff.mp hMem
          simp [wireCone, hMem, hMemT]
        · have hMemT : gs.length ∉ T := fun h => hMem (hIff.mpr h)
          cases g with
          | const _ => simp [wireCone, hMem, hMemT]
          | var _ => simp [wireCone, hMem, hMemT]
          | not i =>
            simp only [wireCone, hMem, hMemT, ↓reduceIte]
            exact ih i T hTailTS hTailST
          | and i j =>
            simp only [wireCone, hMem, hMemT, ↓reduceIte]
            rw [ih i T hTailTS hTailST, ih j T hTailTS hTailST]
          | or i j =>
            simp only [wireCone, hMem, hMemT, ↓reduceIte]
            rw [ih i T hTailTS hTailST, ih j T hTailTS hTailST]
      | succ m =>
        simp only [wireCone]
        exact ih m T hTailTS hTailST
  exact hGen (S.filter (· < D.length))
    (fun m hm _ => (Finset.mem_filter.mp hm).1)
    (fun m hLt hm => Finset.mem_filter.mpr ⟨hm, hLt⟩)

/-- **Separator-to-NOF Simulation (`separator_induces_nof_partition`):**
    Any `GenDAG` `D` with separator `S` (`S.card ≤ s`) whose separator wires `idx ∈ S` and
    residual cone `residualCone S D` each touch `< k` partition blocks induces a covering of its
    accepted inputs `{ρ | GenDAG.wireFn D 0 ρ = true}` by at most `2 ^ s` monochromatic
    `k`-party cylinder intersections. -/
theorem separator_induces_nof_partition {n k s : ℕ} (P : NOFPartition n k)
    (D : List (GenGate (Fin n))) (S : Finset ℕ) (hS : S.card ≤ s)
    (hSepCross : ∀ idx ∈ S, idx < D.length →
      (P.touchedParts (wireCone ∅ D (D.length - 1 - idx))).card < k)
    (hResCross : (P.touchedParts (residualCone S D)).card < k) :
    ∃ ℱ : Finset (Finset (Fin n → Bool)),
      ℱ.card ≤ 2 ^ s ∧
      (∀ C ∈ ℱ, IsCylinderIntersection P C) ∧
      (∀ C ∈ ℱ, ∀ ρ ∈ C, GenDAG.wireFn D 0 ρ = true) ∧
      (Finset.univ.filter (fun ρ => GenDAG.wireFn D 0 ρ = true) =
        ℱ.biUnion id) := by
  classical
  let validS : Finset ℕ := S.filter (· < D.length)
  let fiberSet (a : {i // i ∈ validS} → Bool) : Finset (Fin n → Bool) :=
    Finset.univ.filter (fun ρ => sepFiberAssign validS D ρ = a ∧ GenDAG.wireFn D 0 ρ = true)
  let ℱ : Finset (Finset (Fin n → Bool)) := Finset.univ.image fiberSet
  have hResEq : residualCone validS D = residualCone S D := by
    unfold residualCone
    exact (wireCone_filter_lt S D 0).symm
  refine ⟨ℱ, ?_, ?_, ?_, ?_⟩
  · calc
      ℱ.card ≤ (Finset.univ : Finset ({i // i ∈ validS} → Bool)).card := Finset.card_image_le
      _ = 2 ^ validS.card := by rw [Finset.card_univ, separator_fiber_card_eq_two_pow validS]
      _ ≤ 2 ^ S.card := Nat.pow_le_pow_right (by omega) (Finset.card_filter_le S (· < D.length))
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hS
  · intro C hC
    rcases Finset.mem_image.mp hC with ⟨a, _, rfl⟩
    have hPartyIdx : ∀ idx : {idx // idx ∈ validS}, ∃ i : Fin k,
        Disjoint (wireCone ∅ D (D.length - 1 - idx.1)) (P.parts i) := by
      intro idx
      have hMem := Finset.mem_filter.mp idx.2
      exact exists_disjoint_part_of_touchedParts_lt P _ (hSepCross idx.1 hMem.1 hMem.2)
    choose partyOf hDisjOf using hPartyIdx
    rcases exists_disjoint_part_of_touchedParts_lt P (residualCone validS D)
      (hResEq ▸ hResCross) with ⟨resParty, hResDisj⟩
    let branchDAG := conditionOnWireSet validS (extendSepAssign validS a) D
    let resSet : Finset (Fin n → Bool) :=
      Finset.univ.filter (fun ρ => GenDAG.wireFn branchDAG 0 ρ = true)
    let wireSet (idx : {idx // idx ∈ validS}) : Finset (Fin n → Bool) :=
      Finset.univ.filter (fun ρ => actualWireAssign D ρ idx.1 = a idx)
    let sepCylFor (p : Fin k) : Finset (Fin n → Bool) :=
      Finset.univ.filter (fun ρ => ∀ idx : {idx // idx ∈ validS}, partyOf idx = p → ρ ∈ wireSet idx)
    let cyl (p : Fin k) : Finset (Fin n → Bool) :=
      if p = resParty then resSet ∩ sepCylFor p else sepCylFor p
    refine ⟨cyl, ?_, ?_⟩
    · intro p
      have hSepCyl : NOFCylinder (P.parts p) (sepCylFor p) := by
        intro ρ₁ ρ₂ hOut
        simp only [sepCylFor, Finset.mem_filter, Finset.mem_univ, true_and]
        have hWireEq : ∀ idx : {idx // idx ∈ validS}, partyOf idx = p →
            (ρ₁ ∈ wireSet idx ↔ ρ₂ ∈ wireSet idx) := by
          intro idx hParty
          have hDisj : Disjoint (wireCone ∅ D (D.length - 1 - idx.1)) (P.parts p) :=
            hParty ▸ hDisjOf idx
          have hCylIdx : NOFCylinder (P.parts p) (wireSet idx) := by
            apply nofCylinder_of_disjoint_support (P.parts p) _ hDisj
              (fun ρ => actualWireAssign D ρ idx.1)
            intro r₁ r₂ hAgree
            have hIn : idx.1 < D.length := (Finset.mem_filter.mp idx.2).2
            have hWireIdx : ∀ r, actualWireAssign D r idx.1 =
                GenDAG.wireFn D (D.length - 1 - idx.1) r := by
              intro r
              unfold actualWireAssign GenDAG.wireFn
              have hLen : (GenDAG.evalPrefix r D).length = D.length := evalPrefix_length_eq r D
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_reverse (by omega)]
              have hSub : (GenDAG.evalPrefix r D).length - 1 - idx.1 = D.length - 1 - idx.1 := by
                rw [hLen]
              rw [hSub]
            rw [hWireIdx r₁, hWireIdx r₂]
            exact wireFn_eq_of_eqOn_fullWireCone D (D.length - 1 - idx.1) r₁ r₂ hAgree
          exact hCylIdx ρ₁ ρ₂ hOut
        exact ⟨fun h idx hp => (hWireEq idx hp).mp (h idx hp),
               fun h idx hp => (hWireEq idx hp).mpr (h idx hp)⟩
      by_cases hp : p = resParty
      · subst hp
        simp only [cyl, ↓reduceIte]
        refine nofCylinder_inter ?_ hSepCyl
        apply nofCylinder_of_disjoint_support (P.parts p) (residualCone validS D) hResDisj
          (GenDAG.wireFn branchDAG 0)
        intro r₁ r₂ hAgree
        exact conditionOnWireSet_wireFn_eq_of_eqOn_wireCone validS (extendSepAssign validS a) D 0
          r₁ r₂ hAgree
      · simp only [cyl, hp, ↓reduceIte]
        exact hSepCyl
    · intro ρ
      simp only [fiberSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hFib, hTrue⟩ p
        have hInSep : ρ ∈ sepCylFor p := by
          simp only [sepCylFor, Finset.mem_filter, Finset.mem_univ, true_and]
          intro idx _
          simp only [wireSet, Finset.mem_filter, Finset.mem_univ, true_and]
          have := congrFun hFib idx
          simpa [sepFiberAssign] using this
        by_cases hp : p = resParty
        · subst hp
          simp only [cyl, ↓reduceIte, Finset.mem_inter, resSet, Finset.mem_filter,
            Finset.mem_univ, true_and]
          refine ⟨?_, hInSep⟩
          have hBranchEq : GenDAG.wireFn branchDAG 0 ρ = GenDAG.wireFn D 0 ρ := by
            dsimp [branchDAG]
            rw [← hFib, ← separator_eval_via_branches validS D ρ]
          rw [hBranchEq, hTrue]
        · simp only [cyl, hp, ↓reduceIte]
          exact hInSep
      · intro hAll
        have hSepEq : sepFiberAssign validS D ρ = a := by
          ext idx
          have hIn : ρ ∈ sepCylFor (partyOf idx) := by
            have hP := hAll (partyOf idx)
            dsimp only [cyl] at hP
            split at hP
            · exact (Finset.mem_inter.mp hP).2
            · exact hP
          simp only [sepCylFor, Finset.mem_filter, Finset.mem_univ, true_and] at hIn
          have hW := hIn idx rfl
          simp only [wireSet, Finset.mem_filter, Finset.mem_univ, true_and] at hW
          exact hW
        refine ⟨hSepEq, ?_⟩
        have hPRes := hAll resParty
        simp only [cyl, ↓reduceIte, Finset.mem_inter, resSet, Finset.mem_filter,
          Finset.mem_univ, true_and] at hPRes
        have hBranchEq : GenDAG.wireFn branchDAG 0 ρ = GenDAG.wireFn D 0 ρ := by
          dsimp [branchDAG]
          rw [← hSepEq, ← separator_eval_via_branches validS D ρ]
        rw [← hBranchEq]
        exact hPRes.1
  · intro C hC ρ hρ
    rcases Finset.mem_image.mp hC with ⟨a, _, rfl⟩
    simp only [fiberSet, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    exact hρ.2
  · ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, id_eq]
    constructor
    · intro hTrue
      refine ⟨fiberSet (sepFiberAssign validS D ρ), Finset.mem_image.mpr
        ⟨sepFiberAssign validS D ρ, Finset.mem_univ _, rfl⟩, ?_⟩
      simp only [fiberSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hTrue
    · rintro ⟨C, hC, hMem⟩
      rcases Finset.mem_image.mp hC with ⟨a, _, rfl⟩
      simp only [fiberSet, Finset.mem_filter, Finset.mem_univ, true_and] at hMem
      exact hMem.2

theorem separator_fanin_lt_induces_nof_partition {n k s : ℕ} (P : NOFPartition n k)
    (D : List (GenGate (Fin n))) (S : Finset ℕ) (hS : S.card ≤ s)
    (hSepFanin : ∀ idx ∈ S, idx < D.length → (wireCone ∅ D (D.length - 1 - idx)).card < k)
    (hResFanin : (residualCone S D).card < k) :
    ∃ ℱ : Finset (Finset (Fin n → Bool)),
      ℱ.card ≤ 2 ^ s ∧
      (∀ C ∈ ℱ, IsCylinderIntersection P C) ∧
      (∀ C ∈ ℱ, ∀ ρ ∈ C, GenDAG.wireFn D 0 ρ = true) ∧
      (Finset.univ.filter (fun ρ => GenDAG.wireFn D 0 ρ = true) = ℱ.biUnion id) :=
  separator_induces_nof_partition P D S hS
    (fun idx h1 h2 => lt_of_le_of_lt (P.touchedParts_card_le _) (hSepFanin idx h1 h2))
    (lt_of_le_of_lt (P.touchedParts_card_le _) hResFanin)

end SeparatorToNOFSimulation

section BNSDiscrepancyAndBitFixing

/-- Multiplicative sign `(-1)^{b}` in `ℝ`. -/
def signBool (b : Bool) : ℝ :=
  if b then (-1 : ℝ) else (1 : ℝ)

@[simp]
lemma signBool_xor (a b : Bool) : signBool (xor a b) = signBool a * signBool b := by
  cases a <;> cases b <;> norm_num [signBool]

@[simp]
lemma signBool_sq (b : Bool) : (signBool b) ^ 2 = 1 := by
  cases b <;> norm_num [signBool]

@[simp]
lemma abs_signBool (b : Bool) : |signBool b| = 1 := by
  cases b <;> norm_num [signBool]

/-- Uniform Cauchy–Schwarz inequality for finite `ℝ` sums proved cleanly from `(f x - f y)^2 ≥ 0`. -/
lemma sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have hNonneg : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hId : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 - (∑ x ∈ s, f x) ^ 2) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

/-- Override coordinates in `X` by `v` while keeping coordinates outside `X` from `w`. -/
def patchPart {n : ℕ} (X : Finset (Fin n)) (v w : Fin n → Bool) : Fin n → Bool :=
  fun x => if x ∈ X then v x else w x

/-- Coordinate-swapping involution `(v, w) ↦ (patchPart X v w, patchPart X w v)`. -/
def swapOn {n : ℕ} (X : Finset (Fin n)) :
    (Fin n → Bool) × (Fin n → Bool) ≃ (Fin n → Bool) × (Fin n → Bool) where
  toFun p := (patchPart X p.1 p.2, patchPart X p.2 p.1)
  invFun p := (patchPart X p.1 p.2, patchPart X p.2 p.1)
  left_inv p := by
    ext x <;> dsimp [patchPart] <;> by_cases hx : x ∈ X <;> simp [hx]
  right_inv p := by
    ext x <;> dsimp [patchPart] <;> by_cases hx : x ∈ X <;> simp [hx]

lemma sum_split_patchPart {n : ℕ} (X : Finset (Fin n)) (H : (Fin n → Bool) → ℝ) :
    ∑ w : Fin n → Bool, ∑ v : Fin n → Bool, H (patchPart X v w) =
      (2 ^ n : ℝ) * ∑ ρ : Fin n → Bool, H ρ := by
  have hSwap := Fintype.sum_equiv (swapOn X)
    (fun p => H (patchPart X p.1 p.2)) (fun p => H p.1) (fun _ => rfl)
  have hL : (∑ p : (Fin n → Bool) × (Fin n → Bool), H p.1) =
      (2 ^ n : ℝ) * ∑ ρ : Fin n → Bool, H ρ := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    rfl
  rw [hL] at hSwap
  rw [← hSwap, Fintype.sum_prod_type_right]

/-- Normalized correlation (discrepancy) of `f` restricted to subset `C ⊆ (Fin n → Bool)`. -/
noncomputable def discReal {n : ℕ} (f : (Fin n → Bool) → Bool)
    (C : Finset (Fin n → Bool)) : ℝ :=
  ((2 ^ n : ℝ)⁻¹) * ∑ ρ ∈ C, signBool (f ρ)

/-- Cylinder intersection over a list of parties `L : List (Fin k)`. -/
noncomputable def interOn {n k : ℕ} (L : List (Fin k))
    (cyl : Fin k → Finset (Fin n → Bool)) : Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter fun ρ => ∀ i ∈ L, ρ ∈ cyl i

/-- Iterated `2^|L|`-cube expectation along party list `L` for function `f`. -/
noncomputable def cubeExp {n k : ℕ} (P : NOFPartition n k) :
    List (Fin k) → ((Fin n → Bool) → Bool) → ℝ
  | [], f => discReal f Finset.univ
  | i :: is, f =>
      ((2 ^ n : ℝ)⁻¹) * ∑ v₀ : Fin n → Bool,
        ((2 ^ n : ℝ)⁻¹) * ∑ v₁ : Fin n → Bool,
          cubeExp P is (fun ρ =>
            xor (f (patchPart (P.parts i) v₀ ρ)) (f (patchPart (P.parts i) v₁ ρ)))

private lemma sum_filter_eq_sum_ite_real {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (g : α → ℝ) :
    ∑ x ∈ s, g x = ∑ x : α, if x ∈ s then g x else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp

private lemma bns_peel_step {n k : ℕ} (P : NOFPartition n k)
    (f : (Fin n → Bool) → Bool) (i : Fin k) (is : List (Fin k)) (hiNot : i ∉ is)
    (cyl : Fin k → Finset (Fin n → Bool)) (hCyl : ∀ j, NOFCylinder (P.parts j) (cyl j)) :
    (discReal f (interOn (i :: is) cyl)) ^ 2 ≤
      ((2 ^ n : ℝ)⁻¹) * ∑ v₀ : Fin n → Bool,
        ((2 ^ n : ℝ)⁻¹) * ∑ v₁ : Fin n → Bool,
          discReal (fun ρ => xor (f (patchPart (P.parts i) v₀ ρ))
                                 (f (patchPart (P.parts i) v₁ ρ)))
                   (interOn is (fun j => Finset.univ.filter fun ρ =>
                     patchPart (P.parts i) v₀ ρ ∈ cyl j ∧ patchPart (P.parts i) v₁ ρ ∈ cyl j)) := by
  classical
  let X := P.parts i
  let twoN : ℝ := (2 ^ n : ℝ)
  have hTwoNPos : 0 < twoN := by positivity
  let term (ρ : Fin n → Bool) : ℝ :=
    if ρ ∈ interOn (i :: is) cyl then signBool (f ρ) else 0
  let restTerm (v w : Fin n → Bool) : ℝ :=
    if patchPart X v w ∈ interOn is cyl then signBool (f (patchPart X v w)) else 0
  have hCylI : ∀ v w : Fin n → Bool, patchPart X v w ∈ cyl i ↔ w ∈ cyl i := by
    intro v w
    apply hCyl i
    intro x hx
    simp [patchPart, X, hx]
  have hDecomp : twoN * ∑ ρ ∈ interOn (i :: is) cyl, signBool (f ρ) =
      ∑ w : Fin n → Bool, (if w ∈ cyl i then (1 : ℝ) else 0) * ∑ v : Fin n → Bool, restTerm v w := by
    rw [sum_filter_eq_sum_ite_real]
    have hSplit := (sum_split_patchPart X term).symm
    dsimp [twoN] at hSplit ⊢
    rw [hSplit]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hMemIff : patchPart X v w ∈ interOn (i :: is) cyl ↔
        (w ∈ cyl i ∧ patchPart X v w ∈ interOn is cyl) := by
      simp only [interOn, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons]
      constructor
      · intro h
        exact ⟨(hCylI v w).mp (h i (Or.inl rfl)), fun j hj => h j (Or.inr hj)⟩
      · rintro ⟨hw, hRest⟩ j (rfl | hj)
        · exact (hCylI v w).mpr hw
        · exact hRest j hj
    dsimp [term, restTerm]
    simp only [hMemIff]
    by_cases hw : w ∈ cyl i <;> by_cases hr : patchPart X v w ∈ interOn is cyl <;> simp [hw, hr]
  have hAbsLe : |twoN * ∑ ρ ∈ interOn (i :: is) cyl, signBool (f ρ)| ≤
      ∑ w : Fin n → Bool, |∑ v : Fin n → Bool, restTerm v w| := by
    rw [hDecomp]
    calc
      |∑ w : Fin n → Bool, (if w ∈ cyl i then (1 : ℝ) else 0) * ∑ v, restTerm v w|
          ≤ ∑ w : Fin n → Bool, |(if w ∈ cyl i then (1 : ℝ) else 0) * ∑ v, restTerm v w| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ w : Fin n → Bool, |∑ v, restTerm v w| := by
            refine Finset.sum_le_sum fun w _ => ?_
            rw [abs_mul]
            by_cases hw : w ∈ cyl i <;> simp [hw]
  have hSq1 : (twoN * ∑ ρ ∈ interOn (i :: is) cyl, signBool (f ρ)) ^ 2 ≤
      twoN * ∑ w : Fin n → Bool, (∑ v : Fin n → Bool, restTerm v w) ^ 2 := by
    calc
      (twoN * ∑ ρ ∈ interOn (i :: is) cyl, signBool (f ρ)) ^ 2
          = |twoN * ∑ ρ ∈ interOn (i :: is) cyl, signBool (f ρ)| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ w : Fin n → Bool, |∑ v : Fin n → Bool, restTerm v w|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hAbsLe 2
      _ ≤ ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) *
            ∑ w : Fin n → Bool, |∑ v : Fin n → Bool, restTerm v w| ^ 2 :=
            sq_sum_le_card_mul_sum_sq_real Finset.univ _
      _ = twoN * ∑ w : Fin n → Bool, (∑ v : Fin n → Bool, restTerm v w) ^ 2 := by
            have hCard : ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) = twoN := by
              simp [twoN]
            rw [hCard]
            refine congrArg (twoN * ·) (Finset.sum_congr rfl fun w _ => sq_abs _)
  have hExpand : ∑ w : Fin n → Bool, (∑ v : Fin n → Bool, restTerm v w) ^ 2 =
      ∑ v₀ : Fin n → Bool, ∑ v₁ : Fin n → Bool, ∑ w : Fin n → Bool,
        restTerm v₀ w * restTerm v₁ w := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₀ _ => ?_
    exact Finset.sum_comm
  have hInnerEq : ∀ v₀ v₁ : Fin n → Bool,
      ∑ w : Fin n → Bool, restTerm v₀ w * restTerm v₁ w =
        ∑ ρ ∈ interOn is (fun j => Finset.univ.filter fun ρ =>
          patchPart X v₀ ρ ∈ cyl j ∧ patchPart X v₁ ρ ∈ cyl j),
          signBool (xor (f (patchPart X v₀ ρ)) (f (patchPart X v₁ ρ))) := by
    intro v₀ v₁
    conv_rhs => rw [sum_filter_eq_sum_ite_real]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have hMemIff :
        (patchPart X v₀ ρ ∈ interOn is cyl ∧ patchPart X v₁ ρ ∈ interOn is cyl) ↔
        ρ ∈ interOn is (fun j => Finset.univ.filter fun r =>
          patchPart X v₀ r ∈ cyl j ∧ patchPart X v₁ r ∈ cyl j) := by
      simp only [interOn, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h0, h1⟩ j hj => ⟨h0 j hj, h1 j hj⟩,
             fun h => ⟨fun j hj => (h j hj).1, fun j hj => (h j hj).2⟩⟩
    dsimp [restTerm]
    by_cases h0 : patchPart X v₀ ρ ∈ interOn is cyl <;>
      by_cases h1 : patchPart X v₁ ρ ∈ interOn is cyl
    · have hr : ρ ∈ interOn is (fun j => Finset.univ.filter fun r =>
          patchPart X v₀ r ∈ cyl j ∧ patchPart X v₁ r ∈ cyl j) := hMemIff.mp ⟨h0, h1⟩
      simp [h0, h1, hr, signBool_xor]
    · have hr : ρ ∉ interOn is (fun j => Finset.univ.filter fun r =>
          patchPart X v₀ r ∈ cyl j ∧ patchPart X v₁ r ∈ cyl j) :=
        fun h => h1 (hMemIff.mpr h).2
      simp [h0, h1, hr]
    · have hr : ρ ∉ interOn is (fun j => Finset.univ.filter fun r =>
          patchPart X v₀ r ∈ cyl j ∧ patchPart X v₁ r ∈ cyl j) :=
        fun h => h0 (hMemIff.mpr h).1
      simp [h0, h1, hr]
    · have hr : ρ ∉ interOn is (fun j => Finset.univ.filter fun r =>
          patchPart X v₀ r ∈ cyl j ∧ patchPart X v₁ r ∈ cyl j) :=
        fun h => h0 (hMemIff.mpr h).1
      simp [h0, h1, hr]
  have hRHS := hSq1
  rw [hExpand] at hRHS
  simp_rw [hInnerEq] at hRHS
  have hInv4 : 0 ≤ twoN⁻¹ ^ 4 := by positivity
  have hScaled := mul_le_mul_of_nonneg_left hRHS hInv4
  have hL : twoN⁻¹ ^ 4 * (twoN * ∑ ρ ∈ interOn (i :: is) cyl, signBool (f ρ)) ^ 2 =
      (discReal f (interOn (i :: is) cyl)) ^ 2 := by
    dsimp [discReal, twoN]
    field_simp [hTwoNPos.ne']
  have hR : twoN⁻¹ ^ 4 * (twoN * ∑ v₀ : Fin n → Bool, ∑ v₁ : Fin n → Bool,
      ∑ ρ ∈ interOn is (fun j => Finset.univ.filter fun r =>
        patchPart X v₀ r ∈ cyl j ∧ patchPart X v₁ r ∈ cyl j),
        signBool (xor (f (patchPart X v₀ ρ)) (f (patchPart X v₁ ρ)))) =
      twoN⁻¹ * ∑ v₀ : Fin n → Bool, twoN⁻¹ * ∑ v₁ : Fin n → Bool,
        discReal (fun ρ => xor (f (patchPart X v₀ ρ)) (f (patchPart X v₁ ρ)))
          (interOn is (fun j => Finset.univ.filter fun r =>
            patchPart X v₀ r ∈ cyl j ∧ patchPart X v₁ r ∈ cyl j)) := by
    dsimp [discReal, twoN]
    simp_rw [← Finset.mul_sum]
    field_simp [hTwoNPos.ne']
  linarith

private lemma two_pow_even_sum_pow_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (r : ℕ) (hr : 1 ≤ r) (g : ι → ℝ) :
    ((s.card : ℝ)⁻¹ * ∑ x ∈ s, g x) ^ (2 ^ r) ≤ (s.card : ℝ)⁻¹ * ∑ x ∈ s, (g x) ^ (2 ^ r) := by
  have hPos : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      simp only [zero_add, pow_one]
      have hCS := sq_sum_le_card_mul_sum_sq_real s g
      have hMul := mul_le_mul_of_nonneg_left hCS (by positivity : 0 ≤ (s.card : ℝ)⁻¹ ^ 2)
      calc
        ((s.card : ℝ)⁻¹ * ∑ x ∈ s, g x) ^ 2
            = (s.card : ℝ)⁻¹ ^ 2 * (∑ x ∈ s, g x) ^ 2 := by ring
        _ ≤ (s.card : ℝ)⁻¹ ^ 2 * ((s.card : ℝ) * ∑ x ∈ s, g x ^ 2) := hMul
        _ = (s.card : ℝ)⁻¹ * ∑ x ∈ s, g x ^ 2 := by field_simp [hPos.ne']
    · have hGe : 1 ≤ r := by omega
      have hStep := ih hGe
      have hPowSq : ((s.card : ℝ)⁻¹ * ∑ x ∈ s, g x) ^ (2 ^ (r + 1)) =
          (((s.card : ℝ)⁻¹ * ∑ x ∈ s, g x) ^ (2 ^ r)) ^ 2 := by
        rw [pow_succ, pow_mul]
      have hNonnegLHS : 0 ≤ ((s.card : ℝ)⁻¹ * ∑ x ∈ s, g x) ^ (2 ^ r) := by
        have hEven : Even (2 ^ r) := even_two.pow_of_ne_zero (by omega)
        exact hEven.pow_nonneg _
      have hOuterCS := sq_sum_le_card_mul_sum_sq_real s (fun x => g x ^ (2 ^ r))
      have hOuter : ((s.card : ℝ)⁻¹ * ∑ x ∈ s, g x ^ (2 ^ r)) ^ 2 ≤
          (s.card : ℝ)⁻¹ * ∑ x ∈ s, (g x ^ (2 ^ r)) ^ 2 := by
        have hMul := mul_le_mul_of_nonneg_left hOuterCS (by positivity : 0 ≤ (s.card : ℝ)⁻¹ ^ 2)
        calc
          ((s.card : ℝ)⁻¹ * ∑ x ∈ s, g x ^ (2 ^ r)) ^ 2
              = (s.card : ℝ)⁻¹ ^ 2 * (∑ x ∈ s, g x ^ (2 ^ r)) ^ 2 := by ring
          _ ≤ (s.card : ℝ)⁻¹ ^ 2 * ((s.card : ℝ) * ∑ x ∈ s, (g x ^ (2 ^ r)) ^ 2) := hMul
          _ = (s.card : ℝ)⁻¹ * ∑ x ∈ s, (g x ^ (2 ^ r)) ^ 2 := by field_simp [hPos.ne']
      rw [hPowSq]
      refine (pow_le_pow_left₀ hNonnegLHS hStep 2).trans ?_
      refine hOuter.trans_eq ?_
      refine congrArg ((s.card : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun x _ => ?_)
      rw [← pow_mul, ← pow_succ]

/-- **Babai–Nisan–Szegedy (1992) Cube-Norm Discrepancy Theorem:**
    For ANY Boolean function `f`, ANY `NOFPartition n k`, ANY nonempty list `L` of distinct parties,
    and ANY cylinder intersection `interOn L cyl`,
    `discReal f (interOn L cyl) ^ (2 ^ L.length) ≤ cubeExp P L f`. -/
theorem bns_cylinder_discrepancy_bound {n k : ℕ} (P : NOFPartition n k) :
    ∀ (L : List (Fin k)), L ≠ [] → L.Nodup →
    ∀ (f : (Fin n → Bool) → Bool) (cyl : Fin k → Finset (Fin n → Bool)),
      (∀ i, NOFCylinder (P.parts i) (cyl i)) →
      (discReal f (interOn L cyl)) ^ (2 ^ L.length) ≤ cubeExp P L f
  | [], hNe, _, _, _, _ => absurd rfl hNe
  | [i], _, _, f, cyl, hCyl => by
    have hPeel := bns_peel_step P f i [] (by simp) cyl hCyl
    have hUniv : ∀ v₀ v₁ : Fin n → Bool,
        interOn ([] : List (Fin k)) (fun j => Finset.univ.filter fun ρ =>
          patchPart (P.parts i) v₀ ρ ∈ cyl j ∧ patchPart (P.parts i) v₁ ρ ∈ cyl j) =
        Finset.univ := by
      intro v₀ v₁
      ext ρ
      simp [interOn]
    simp only [hUniv] at hPeel
    simpa [List.length_singleton, pow_one, cubeExp] using hPeel
  | i :: j :: is, _, hNodup, f, cyl, hCyl => by
    rw [List.nodup_cons] at hNodup
    rcases hNodup with ⟨hiNot, hjisNodup⟩
    have hPeel := bns_peel_step P f i (j :: is) hiNot cyl hCyl
    let r : ℕ := (j :: is).length
    have hrPos : 1 ≤ r := by simp [r]
    have hNonneg : 0 ≤ (discReal f (interOn (i :: j :: is) cyl)) ^ 2 := sq_nonneg _
    have hPow : (discReal f (interOn (i :: j :: is) cyl)) ^ (2 ^ (i :: j :: is).length) =
        ((discReal f (interOn (i :: j :: is) cyl)) ^ 2) ^ (2 ^ r) := by
      have hLen : (i :: j :: is).length = r + 1 := rfl
      rw [hLen, pow_succ, mul_comm (2 ^ r) 2, pow_mul]
    rw [hPow]
    refine (pow_le_pow_left₀ hNonneg hPeel (2 ^ r)).trans ?_
    let twoN : ℝ := (2 ^ n : ℝ)
    have hCardU : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
    have hOuter := two_pow_even_sum_pow_le Finset.univ Finset.univ_nonempty r hrPos
      (fun v₀ : Fin n → Bool =>
        twoN⁻¹ * ∑ v₁ : Fin n → Bool,
          discReal (fun ρ => xor (f (patchPart (P.parts i) v₀ ρ))
                                 (f (patchPart (P.parts i) v₁ ρ)))
            (interOn (j :: is) (fun t => Finset.univ.filter fun ρ =>
              patchPart (P.parts i) v₀ ρ ∈ cyl t ∧ patchPart (P.parts i) v₁ ρ ∈ cyl t)))
    rw [hCardU] at hOuter
    have hCast : ((2 ^ n : ℕ) : ℝ) = twoN := by simp [twoN]
    rw [hCast] at hOuter
    refine hOuter.trans ?_
    dsimp [cubeExp]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v₀ _ => ?_) (by positivity)
    have hInner := two_pow_even_sum_pow_le Finset.univ Finset.univ_nonempty r hrPos
      (fun v₁ : Fin n → Bool =>
        discReal (fun ρ => xor (f (patchPart (P.parts i) v₀ ρ))
                               (f (patchPart (P.parts i) v₁ ρ)))
          (interOn (j :: is) (fun t => Finset.univ.filter fun ρ =>
            patchPart (P.parts i) v₀ ρ ∈ cyl t ∧ patchPart (P.parts i) v₁ ρ ∈ cyl t)))
    rw [hCardU, hCast] at hInner
    refine hInner.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v₁ _ => ?_) (by positivity))
    apply bns_cylinder_discrepancy_bound P (j :: is) (by simp) hjisNodup
    intro t
    by_cases hEq : t = i
    · subst hEq
      intro ρ₁ ρ₂ hAgree
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h0 : patchPart (P.parts t) v₀ ρ₁ ∈ cyl t ↔ patchPart (P.parts t) v₀ ρ₂ ∈ cyl t :=
        hCyl t _ _ (fun x hx => by simp only [patchPart, hx, ↓reduceIte]; exact hAgree x hx)
      have h1 : patchPart (P.parts t) v₁ ρ₁ ∈ cyl t ↔ patchPart (P.parts t) v₁ ρ₂ ∈ cyl t :=
        hCyl t _ _ (fun x hx => by simp only [patchPart, hx, ↓reduceIte]; exact hAgree x hx)
      exact and_congr h0 h1
    · intro ρ₁ ρ₂ hAgree
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h0 : patchPart (P.parts i) v₀ ρ₁ ∈ cyl t ↔ patchPart (P.parts i) v₀ ρ₂ ∈ cyl t := by
        apply hCyl t
        intro x hx
        dsimp [patchPart]
        by_cases hxI : x ∈ P.parts i <;> simp [hxI, hAgree x hx]
      have h1 : patchPart (P.parts i) v₁ ρ₁ ∈ cyl t ↔ patchPart (P.parts i) v₁ ρ₂ ∈ cyl t := by
        apply hCyl t
        intro x hx
        dsimp [patchPart]
        by_cases hxI : x ∈ P.parts i <;> simp [hxI, hAgree x hx]
      exact and_congr h0 h1
termination_by L => L.length
decreasing_by
  simp

/-- Iterated discrete XOR derivative along party list `L` parameterized by pair choices `pairs`. -/
def cubeDeriv {n k : ℕ} (P : NOFPartition n k)
    (pairs : Fin k → (Fin n → Bool) × (Fin n → Bool)) :
    List (Fin k) → ((Fin n → Bool) → Bool) → (Fin n → Bool) → Bool
  | [], f, ρ => f ρ
  | i :: is, f, ρ =>
      cubeDeriv P pairs is
        (fun ρ' => xor (f (patchPart (P.parts i) (pairs i).1 ρ'))
                       (f (patchPart (P.parts i) (pairs i).2 ρ'))) ρ

lemma cubeExp_eq_avg_cubeDeriv {n k : ℕ} (P : NOFPartition n k) :
    ∀ (L : List (Fin k)), L.Nodup →
    ∀ (f : (Fin n → Bool) → Bool),
    cubeExp P L f =
      ((2 ^ n : ℝ) ^ (2 * k + 1))⁻¹ *
        ∑ pairs : Fin k → (Fin n → Bool) × (Fin n → Bool),
          ∑ ρ : Fin n → Bool, signBool (cubeDeriv P pairs L f ρ)
  | [], _, f => by
    simp only [cubeExp, cubeDeriv, discReal]
    have hPairsCard : (Finset.univ : Finset (Fin k → (Fin n → Bool) × (Fin n → Bool))).card =
        (2 ^ n) ^ (2 * k) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
      rw [← pow_add, ← pow_mul, ← pow_mul]
      congr 1
      ring
    rw [Finset.sum_const, hPairsCard, nsmul_eq_mul]
    have hNe : (2 ^ n : ℝ) ≠ 0 := by positivity
    rw [pow_add, pow_one]
    push_cast
    field_simp [hNe]
  | i :: is, hNodup, f => by
    rw [List.nodup_cons] at hNodup
    rcases hNodup with ⟨hiNot, hisNodup⟩
    dsimp only [cubeExp]
    have hIH : ∀ v₀ v₁ : Fin n → Bool,
        cubeExp P is (fun ρ =>
          xor (f (patchPart (P.parts i) v₀ ρ)) (f (patchPart (P.parts i) v₁ ρ))) =
        ((2 ^ n : ℝ) ^ (2 * k + 1))⁻¹ *
          ∑ pairs : Fin k → (Fin n → Bool) × (Fin n → Bool),
            ∑ ρ : Fin n → Bool, signBool (cubeDeriv P pairs is
              (fun ρ' => xor (f (patchPart (P.parts i) v₀ ρ'))
                             (f (patchPart (P.parts i) v₁ ρ'))) ρ) := by
      intro v₀ v₁
      exact cubeExp_eq_avg_cubeDeriv P is hisNodup _
    simp_rw [hIH]
    have hIndep : ∀ (is' : List (Fin k)) (hNot : i ∉ is')
        (pairs : Fin k → (Fin n → Bool) × (Fin n → Bool)) (v₀ v₁ : Fin n → Bool)
        (g : (Fin n → Bool) → Bool) (ρ : Fin n → Bool),
        cubeDeriv P (Function.update pairs i (v₀, v₁)) is' g ρ = cubeDeriv P pairs is' g ρ := by
      intro is' hNot pairs v₀ v₁ g ρ
      induction is' generalizing g with
      | nil => rfl
      | cons j js ihJs =>
        have hNe : j ≠ i := fun hEq => hNot (hEq ▸ List.mem_cons_self)
        have hJsNot : i ∉ js := fun hMem => hNot (List.mem_cons_of_mem j hMem)
        simp only [cubeDeriv, Function.update_of_ne hNe]
        exact ihJs hJsNot _
    have hSwapPairs : ∀ (g : (Fin n → Bool) → (Fin n → Bool) → ((Fin n → Bool) → Bool))
        (G : ((Fin n → Bool) → Bool) → ℝ),
        ∑ v₀ : Fin n → Bool, ∑ v₁ : Fin n → Bool,
          ∑ pairs : Fin k → (Fin n → Bool) × (Fin n → Bool),
            G (cubeDeriv P pairs is (g v₀ v₁)) =
        (2 ^ n : ℝ) ^ 2 *
          ∑ pairs : Fin k → (Fin n → Bool) × (Fin n → Bool),
            G (cubeDeriv P pairs is (g (pairs i).1 (pairs i).2)) := by
      intro g G
      let e : ((Fin n → Bool) × (Fin n → Bool)) ×
                (Fin k → (Fin n → Bool) × (Fin n → Bool)) ≃
              ((Fin n → Bool) × (Fin n → Bool)) ×
                (Fin k → (Fin n → Bool) × (Fin n → Bool)) :=
        { toFun := fun x => (x.2 i, Function.update x.2 i x.1)
          invFun := fun x => (x.2 i, Function.update x.2 i x.1)
          left_inv := fun ⟨p, pf⟩ => by
            apply Prod.ext
            · simp
            · funext j
              by_cases hj : j = i
              · subst hj; simp
              · simp [hj]
          right_inv := fun ⟨p, pf⟩ => by
            apply Prod.ext
            · simp
            · funext j
              by_cases hj : j = i
              · subst hj; simp
              · simp [hj] }
      have hLHS : ∑ v₀ : Fin n → Bool, ∑ v₁ : Fin n → Bool,
            ∑ pairs : Fin k → (Fin n → Bool) × (Fin n → Bool),
              G (cubeDeriv P pairs is (g v₀ v₁)) =
          ∑ x : ((Fin n → Bool) × (Fin n → Bool)) ×
                (Fin k → (Fin n → Bool) × (Fin n → Bool)),
            G (cubeDeriv P x.2 is (g x.1.1 x.1.2)) := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
      rw [hLHS]
      have hEquiv := Fintype.sum_equiv e
        (fun x => G (cubeDeriv P x.2 is (g x.1.1 x.1.2)))
        (fun x => G (cubeDeriv P x.2 is (g (x.2 i).1 (x.2 i).2))) (by
          intro ⟨p, pairs⟩
          dsimp [e]
          simp only [Function.update_self]
          congr 1
          funext ρ
          exact (hIndep is hiNot pairs p.1 p.2 (g p.1 p.2) ρ).symm)
      rw [hEquiv, Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hC : (Fintype.card ((Fin n → Bool) × (Fin n → Bool)) : ℝ) =
          (2 ^ n : ℝ) ^ 2 := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        push_cast
        ring
      rw [hC]
    let twoN : ℝ := (2 ^ n : ℝ)
    have hNe : twoN ≠ 0 := by positivity
    have hMain := hSwapPairs
      (fun v₀ v₁ ρ' => xor (f (patchPart (P.parts i) v₀ ρ'))
                           (f (patchPart (P.parts i) v₁ ρ')))
      (fun fn => ∑ ρ : Fin n → Bool, signBool (fn ρ))
    have hPull1 : ∀ v₀ : Fin n → Bool,
        (twoN⁻¹ * ∑ v₁ : Fin n → Bool, (twoN ^ (2 * k + 1))⁻¹ *
          ∑ pairs : Fin k → (Fin n → Bool) × (Fin n → Bool),
            ∑ ρ : Fin n → Bool, signBool (cubeDeriv P pairs is
              (fun ρ' => xor (f (patchPart (P.parts i) v₀ ρ'))
                             (f (patchPart (P.parts i) v₁ ρ'))) ρ)) =
        (twoN⁻¹ * (twoN ^ (2 * k + 1))⁻¹) * ∑ v₁ : Fin n → Bool,
          ∑ pairs : Fin k → (Fin n → Bool) × (Fin n → Bool),
            ∑ ρ : Fin n → Bool, signBool (cubeDeriv P pairs is
              (fun ρ' => xor (f (patchPart (P.parts i) v₀ ρ'))
                             (f (patchPart (P.parts i) v₁ ρ'))) ρ) := by
      intro v₀
      rw [← Finset.mul_sum]
      ring
    dsimp only [twoN] at hPull1
    simp_rw [hPull1]
    rw [← Finset.mul_sum]
    calc
      ((2 ^ n : ℝ)⁻¹) * (((2 ^ n : ℝ)⁻¹ * ((2 ^ n : ℝ) ^ (2 * k + 1))⁻¹) *
          ∑ v₀ : Fin n → Bool, ∑ v₁ : Fin n → Bool,
            ∑ pairs : Fin k → (Fin n → Bool) × (Fin n → Bool),
              ∑ ρ : Fin n → Bool, signBool (cubeDeriv P pairs is
                (fun ρ' => xor (f (patchPart (P.parts i) v₀ ρ'))
                               (f (patchPart (P.parts i) v₁ ρ'))) ρ))
          = ((twoN⁻¹ * (twoN⁻¹ * (twoN ^ (2 * k + 1))⁻¹)) * twoN ^ 2) *
              ∑ pairs : Fin k → (Fin n → Bool) × (Fin n → Bool),
                ∑ ρ : Fin n → Bool, signBool (cubeDeriv P pairs (i :: is) f ρ) := by
            rw [hMain]
            dsimp only [cubeDeriv, twoN]
            ring
      _ = ((twoN ^ (2 * k + 1))⁻¹) *
            ∑ pairs : Fin k → (Fin n → Bool) × (Fin n → Bool),
              ∑ ρ : Fin n → Bool, signBool (cubeDeriv P pairs (i :: is) f ρ) := by
            field_simp [hNe]

/-- `m`-block `k`-way `AND` predicate array `(⋀_{i} ρ (blocks j i))_{j < m}`. -/
def gipBlockAnd {m k n : ℕ} (blocks : Fin m → Fin k → Fin n)
    (ρ : Fin n → Bool) (j : Fin m) : Bool :=
  decide (∀ i : Fin k, ρ (blocks j i) = true)

/-- Target `xorAccum` Repeat-Accumulate hash evaluated over `m` disjoint `k`-party `AND` blocks. -/
def gipXorAccumFn {m k n : ℕ} (blocks : Fin m → Fin k → Fin n) (ρ : Fin n → Bool) : Bool :=
  GenDAG.wireFn (xorAccum (List.finRange m)) 0 (gipBlockAnd blocks ρ)

private def gipActiveTerm {m k n : ℕ} (blocks : Fin m → Fin k → Fin n)
    (pairs : Fin k → (Fin n → Bool) × (Fin n → Bool))
    (done : Finset (Fin k)) (ρ : Fin n → Bool) (j : Fin m) : Bool :=
  decide ((∀ i ∈ done, xor ((pairs i).1 (blocks j i)) ((pairs i).2 (blocks j i)) = true) ∧
          (∀ i ∉ done, ρ (blocks j i) = true))

private lemma listXor_xor_distrib {α : Type*} (f g : α → Bool) :
    ∀ xs : List α, listXor (fun x => xor (f x) (g x)) xs = xor (listXor f xs) (listXor g xs)
  | [] => rfl
  | x :: xs => by
    dsimp [listXor]
    rw [listXor_xor_distrib f g xs]
    cases f x <;> cases g x <;> cases listXor f xs <;> cases listXor g xs <;> rfl

private lemma gipActiveTerm_step {m k n : ℕ} (P : NOFPartition n k)
    (blocks : Fin m → Fin k → Fin n) (hIn : ∀ j i, blocks j i ∈ P.parts i)
    (pairs : Fin k → (Fin n → Bool) × (Fin n → Bool))
    (done : Finset (Fin k)) {i : Fin k} (hiNot : i ∉ done) (ρ : Fin n → Bool) (j : Fin m) :
    xor (gipActiveTerm blocks pairs done (patchPart (P.parts i) (pairs i).1 ρ) j)
        (gipActiveTerm blocks pairs done (patchPart (P.parts i) (pairs i).2 ρ) j) =
      gipActiveTerm blocks pairs (insert i done) ρ j := by
  classical
  dsimp [gipActiveTerm]
  by_cases hDone : ∀ r ∈ done, xor ((pairs r).1 (blocks j r)) ((pairs r).2 (blocks j r)) = true
  · by_cases hRest : ∀ r ∉ insert i done, ρ (blocks j r) = true
    · have hOut1 : ∀ r ∉ done,
          patchPart (P.parts i) (pairs i).1 ρ (blocks j r) = true ↔
            (if r = i then (pairs i).1 (blocks j i) = true else True) := by
        intro r hr
        by_cases hEq : r = i
        · subst hEq
          simp [patchPart, hIn j r]
        · have hNotIns : r ∉ insert i done := by simp [Finset.mem_insert, hEq, hr]
          have hDisj := P.pairwiseDisjoint r i hEq
          have hNotMem : blocks j r ∉ P.parts i :=
            Finset.disjoint_left.mp hDisj (hIn j r)
          simp [patchPart, hNotMem, hEq, hRest r hNotIns]
      have hOut2 : ∀ r ∉ done,
          patchPart (P.parts i) (pairs i).2 ρ (blocks j r) = true ↔
            (if r = i then (pairs i).2 (blocks j i) = true else True) := by
        intro r hr
        by_cases hEq : r = i
        · subst hEq
          simp [patchPart, hIn j r]
        · have hNotIns : r ∉ insert i done := by simp [Finset.mem_insert, hEq, hr]
          have hDisj := P.pairwiseDisjoint r i hEq
          have hNotMem : blocks j r ∉ P.parts i :=
            Finset.disjoint_left.mp hDisj (hIn j r)
          simp [patchPart, hNotMem, hEq, hRest r hNotIns]
      have hd1' : decide ((∀ r ∈ done, xor ((pairs r).1 (blocks j r)) ((pairs r).2 (blocks j r)) = true) ∧
          ∀ r ∉ done, patchPart (P.parts i) (pairs i).1 ρ (blocks j r) = true) =
          (pairs i).1 (blocks j i) := by
        by_cases hp1 : (pairs i).1 (blocks j i) = true
        · rw [hp1]
          refine decide_eq_true ⟨hDone, fun r hr => ?_⟩
          have hR := (hOut1 r hr).mpr
          by_cases hEq : r = i
          · subst hEq; exact hR (by simp [hp1])
          · exact hR (by simp [hEq])
        · have hp1f : (pairs i).1 (blocks j i) = false := Bool.eq_false_iff.mpr hp1
          rw [hp1f]
          refine decide_eq_false ?_
          intro ⟨_, hA⟩
          have hR := (hOut1 i hiNot).mp (hA i hiNot)
          simp [hp1] at hR
      have hd2' : decide ((∀ r ∈ done, xor ((pairs r).1 (blocks j r)) ((pairs r).2 (blocks j r)) = true) ∧
          ∀ r ∉ done, patchPart (P.parts i) (pairs i).2 ρ (blocks j r) = true) =
          (pairs i).2 (blocks j i) := by
        by_cases hp2 : (pairs i).2 (blocks j i) = true
        · rw [hp2]
          refine decide_eq_true ⟨hDone, fun r hr => ?_⟩
          have hR := (hOut2 r hr).mpr
          by_cases hEq : r = i
          · subst hEq; exact hR (by simp [hp2])
          · exact hR (by simp [hEq])
        · have hp2f : (pairs i).2 (blocks j i) = false := Bool.eq_false_iff.mpr hp2
          rw [hp2f]
          refine decide_eq_false ?_
          intro ⟨_, hA⟩
          have hR := (hOut2 i hiNot).mp (hA i hiNot)
          simp [hp2] at hR
      rw [hd1', hd2']
      have hDoneIns : (∀ r ∈ insert i done,
            xor ((pairs r).1 (blocks j r)) ((pairs r).2 (blocks j r)) = true) ↔
          xor ((pairs i).1 (blocks j i)) ((pairs i).2 (blocks j i)) = true := by
        simp only [Finset.mem_insert]
        exact ⟨fun h => h i (Or.inl rfl),
               fun hi r hr => hr.elim (fun hEq => hEq ▸ hi) (hDone r)⟩
      cases hb1 : (pairs i).1 (blocks j i) <;> cases hb2 : (pairs i).2 (blocks j i)
      · change xor false false = decide _
        symm
        refine decide_eq_false fun ⟨hA, _⟩ => ?_
        have hX := hDoneIns.mp hA
        simp [hb1, hb2] at hX
      · change xor false true = decide _
        symm
        refine decide_eq_true ⟨hDoneIns.mpr (by simp [hb1, hb2]), hRest⟩
      · change xor true false = decide _
        symm
        refine decide_eq_true ⟨hDoneIns.mpr (by simp [hb1, hb2]), hRest⟩
      · change xor true true = decide _
        symm
        refine decide_eq_false fun ⟨hA, _⟩ => ?_
        have hX := hDoneIns.mp hA
        simp [hb1, hb2] at hX
    · push Not at hRest
      rcases hRest with ⟨r₀, hr₀Not, hr₀Val⟩
      have hNe : r₀ ≠ i := fun hEq => hr₀Not (by simp [hEq])
      have hr₀NotDone : r₀ ∉ done := fun h => hr₀Not (by simp [h])
      have hNotMem : blocks j r₀ ∉ P.parts i :=
        Finset.disjoint_left.mp (P.pairwiseDisjoint r₀ i hNe) (hIn j r₀)
      have hf1 : patchPart (P.parts i) (pairs i).1 ρ (blocks j r₀) ≠ true := by
        simp [patchPart, hNotMem, hr₀Val]
      have hf2 : patchPart (P.parts i) (pairs i).2 ρ (blocks j r₀) ≠ true := by
        simp [patchPart, hNotMem, hr₀Val]
      have hd1 : decide ((∀ r ∈ done, xor ((pairs r).1 (blocks j r)) ((pairs r).2 (blocks j r)) = true) ∧
          ∀ r ∉ done, patchPart (P.parts i) (pairs i).1 ρ (blocks j r) = true) = false := by
        refine decide_eq_false ?_
        intro ⟨_, hA⟩
        exact hf1 (hA r₀ hr₀NotDone)
      have hd2 : decide ((∀ r ∈ done, xor ((pairs r).1 (blocks j r)) ((pairs r).2 (blocks j r)) = true) ∧
          ∀ r ∉ done, patchPart (P.parts i) (pairs i).2 ρ (blocks j r) = true) = false := by
        refine decide_eq_false ?_
        intro ⟨_, hA⟩
        exact hf2 (hA r₀ hr₀NotDone)
      have hdr : decide ((∀ r ∈ insert i done, xor ((pairs r).1 (blocks j r)) ((pairs r).2 (blocks j r)) = true) ∧
          ∀ r ∉ insert i done, ρ (blocks j r) = true) = false := by
        refine decide_eq_false ?_
        intro ⟨_, hA⟩
        exact hr₀Val (hA r₀ hr₀Not)
      rw [hd1, hd2, hdr]
      rfl
  · have hDone' : ¬ (∀ r ∈ insert i done,
        xor ((pairs r).1 (blocks j r)) ((pairs r).2 (blocks j r)) = true) :=
      fun h => hDone fun r hr => h r (Finset.mem_insert_of_mem hr)
    have hf1 : decide ((∀ r ∈ done, xor ((pairs r).1 (blocks j r)) ((pairs r).2 (blocks j r)) = true) ∧
        ∀ r ∉ done, patchPart (P.parts i) (pairs i).1 ρ (blocks j r) = true) = false :=
      decide_eq_false (fun ⟨h, _⟩ => hDone h)
    have hf2 : decide ((∀ r ∈ done, xor ((pairs r).1 (blocks j r)) ((pairs r).2 (blocks j r)) = true) ∧
        ∀ r ∉ done, patchPart (P.parts i) (pairs i).2 ρ (blocks j r) = true) = false :=
      decide_eq_false (fun ⟨h, _⟩ => hDone h)
    have hfr : decide ((∀ r ∈ insert i done, xor ((pairs r).1 (blocks j r)) ((pairs r).2 (blocks j r)) = true) ∧
        ∀ r ∉ insert i done, ρ (blocks j r) = true) = false :=
      decide_eq_false (fun ⟨h, _⟩ => hDone' h)
    rw [hf1, hf2, hfr]
    rfl

private lemma cubeDeriv_gip_eq {m k n : ℕ} (P : NOFPartition n k)
    (blocks : Fin m → Fin k → Fin n) (hIn : ∀ j i, blocks j i ∈ P.parts i)
    (pairs : Fin k → (Fin n → Bool) × (Fin n → Bool)) :
    ∀ (L : List (Fin k)), L.Nodup →
    ∀ (done : Finset (Fin k)), Disjoint L.toFinset done →
    ∀ (ρ : Fin n → Bool),
      cubeDeriv P pairs L (fun r => listXor (gipActiveTerm blocks pairs done r) (List.finRange m)) ρ =
        listXor (gipActiveTerm blocks pairs (done ∪ L.toFinset) ρ) (List.finRange m)
  | [], _, done, _, ρ => by simp [cubeDeriv]
  | i :: is, hNodup, done, hDisj, ρ => by
    rw [List.nodup_cons] at hNodup
    rcases hNodup with ⟨hiNot, hisNodup⟩
    have hiNotDone : i ∉ done := by
      intro hMem
      exact Finset.disjoint_left.mp hDisj (by simp) hMem
    have hDisjSub : Disjoint is.toFinset (insert i done) := by
      rw [Finset.disjoint_left]
      intro x hx hxIns
      rcases Finset.mem_insert.mp hxIns with rfl | hxDone
      · exact hiNot (List.mem_toFinset.mp hx)
      · exact Finset.disjoint_left.mp hDisj (by simp [List.mem_toFinset.mp hx]) hxDone
    have hStepFun :
        (fun ρ' => xor (listXor (gipActiveTerm blocks pairs done (patchPart (P.parts i) (pairs i).1 ρ')) (List.finRange m))
                       (listXor (gipActiveTerm blocks pairs done (patchPart (P.parts i) (pairs i).2 ρ')) (List.finRange m))) =
        (fun ρ' => listXor (gipActiveTerm blocks pairs (insert i done) ρ') (List.finRange m)) := by
      ext ρ'
      rw [← listXor_xor_distrib]
      congr 1
      ext j
      exact gipActiveTerm_step P blocks hIn pairs done hiNotDone ρ' j
    dsimp only [cubeDeriv]
    rw [hStepFun, cubeDeriv_gip_eq P blocks hIn pairs is hisNodup (insert i done) hDisjSub ρ]
    have hSet : insert i done ∪ is.toFinset = done ∪ (i :: is).toFinset := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
      tauto
    rw [hSet]

private lemma signBool_listXor_eq_prod {m : ℕ} (h : Fin m → Bool) :
    ∀ js : List (Fin m), signBool (listXor h js) = (js.map (fun j => signBool (h j))).prod
  | [] => rfl
  | j :: js => by
    dsimp [listXor, List.map]
    rw [signBool_xor, signBool_listXor_eq_prod h js]

private lemma signBool_listXor_finRange {m : ℕ} (h : Fin m → Bool) :
    signBool (listXor h (List.finRange m)) = ∏ j : Fin m, signBool (h j) := by
  rw [signBool_listXor_eq_prod, Fin.prod_univ_def]

private lemma restrict_injective_fiber_card {m n : ℕ} (b : Fin m → Fin n)
    (hb : Function.Injective b) (z : Fin m → Bool) :
    ((Finset.univ : Finset (Fin n → Bool)).filter (fun u => (fun j => u (b j)) = z)).card =
      2 ^ (n - m) := by
  classical
  let Im : Finset (Fin n) := Finset.univ.image b
  have hImCard : Im.card = m := by
    rw [Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_fin]
  have hCompCard : Imᶜ.card = n - m := by
    rw [Finset.card_compl, Fintype.card_fin, hImCard]
  have hPre : ∀ y : Fin n, y ∉ Imᶜ → ∃ a : Fin m, b a = y := by
    intro y hy
    have hyIn : y ∈ Im := by simpa using hy
    rcases Finset.mem_image.mp hyIn with ⟨a, _, ha⟩
    exact ⟨a, ha⟩
  let equivFiber : {u : Fin n → Bool // (fun j => u (b j)) = z} ≃ ({x : Fin n // x ∈ Imᶜ} → Bool) :=
    { toFun := fun ⟨u, _⟩ x => u x.1
      invFun := fun w => ⟨fun y =>
        if hy : y ∈ Imᶜ then w ⟨y, hy⟩ else z (Classical.choose (hPre y hy)), by
          ext j
          have hjIn : b j ∈ Im := Finset.mem_image_of_mem b (Finset.mem_univ j)
          have hjNot : b j ∉ Imᶜ := Finset.notMem_compl.mpr hjIn
          dsimp only
          rw [dite_eq_right (fun h => absurd h hjNot)]
          exact congrArg z (hb (Classical.choose_spec (hPre (b j) hjNot)))⟩
      left_inv := fun ⟨u, hu⟩ => by
        ext y
        dsimp only
        by_cases hy : y ∈ Imᶜ
        · simp [hy]
        · rw [dite_eq_right (fun h => absurd h hy)]
          have hSpec := Classical.choose_spec (hPre y hy)
          calc
            z (Classical.choose (hPre y hy))
                = u (b (Classical.choose (hPre y hy))) := (congrFun hu _).symm
            _ = u y := congrArg u hSpec
      right_inv := fun w => by
        ext ⟨y, hy⟩
        simp [hy] }
  calc
    ((Finset.univ : Finset (Fin n → Bool)).filter (fun u => (fun j => u (b j)) = z)).card
        = Fintype.card {u : Fin n → Bool // (fun j => u (b j)) = z} := (Fintype.card_subtype _).symm
    _ = Fintype.card ({x : Fin n // x ∈ Imᶜ} → Bool) := Fintype.card_congr equivFiber
    _ = 2 ^ Imᶜ.card := by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    _ = 2 ^ (n - m) := by rw [hCompCard]

/-- Exact BNS `2^k`-cube expectation of `gipXorAccumFn blocks`:
    `cubeExp P (List.finRange k) (gipXorAccumFn blocks) = (1 - 2 / (2 : ℝ) ^ k) ^ m`. -/
theorem cubeExp_gipXorAccum_eq {m k n : ℕ} (hk : 1 ≤ k)
    (P : NOFPartition n k) (blocks : Fin m → Fin k → Fin n)
    (hIn : ∀ j i, blocks j i ∈ P.parts i)
    (hInj : ∀ i : Fin k, Function.Injective (fun j => blocks j i)) :
    cubeExp P (List.finRange k) (gipXorAccumFn blocks) = (1 - 2 / (2 : ℝ) ^ k) ^ m := by
  classical
  rw [cubeExp_eq_avg_cubeDeriv P (List.finRange k) (List.nodup_finRange k) (gipXorAccumFn blocks)]
  have hFunEq : gipXorAccumFn blocks =
      fun ρ => listXor (gipActiveTerm blocks (fun _ => (fun _ => false, fun _ => false)) ∅ ρ)
        (List.finRange m) := by
    ext ρ
    dsimp [gipXorAccumFn]
    rw [xorAccum_wireFn_zero]
    congr 1
    ext j
    simp [gipBlockAnd, gipActiveTerm]
  have hCubeEval : ∀ pairs : Fin k → (Fin n → Bool) × (Fin n → Bool), ∀ ρ : Fin n → Bool,
      cubeDeriv P pairs (List.finRange k) (gipXorAccumFn blocks) ρ =
        listXor (fun j : Fin m =>
          decide (∀ i : Fin k, xor ((pairs i).1 (blocks j i)) ((pairs i).2 (blocks j i)) = true))
          (List.finRange m) := by
    intro pairs ρ
    have hInit : gipXorAccumFn blocks =
        fun r => listXor (gipActiveTerm blocks pairs ∅ r) (List.finRange m) := by
      ext r
      dsimp [gipXorAccumFn]
      rw [xorAccum_wireFn_zero]
      congr 1
      ext j
      simp [gipBlockAnd, gipActiveTerm]
    rw [hInit, cubeDeriv_gip_eq P blocks hIn pairs (List.finRange k) (List.nodup_finRange k) ∅
      (Finset.disjoint_empty_right _) ρ]
    congr 1
    ext j
    simp [gipActiveTerm]
  simp_rw [hCubeEval, signBool_listXor_finRange]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  let xorVec (p : (Fin n → Bool) × (Fin n → Bool)) : Fin n → Bool :=
    fun x => xor (p.1 x) (p.2 x)
  have hXorFiber : ∀ u : Fin n → Bool,
      ((Finset.univ : Finset ((Fin n → Bool) × (Fin n → Bool))).filter (fun p => xorVec p = u)).card =
        2 ^ n := by
    intro u
    let eqv : {p : (Fin n → Bool) × (Fin n → Bool) // xorVec p = u} ≃ (Fin n → Bool) :=
      { toFun := fun p => p.1.2
        invFun := fun v => ⟨(fun x => xor (u x) (v x), v), by
          ext x
          dsimp [xorVec]
          cases u x <;> cases v x <;> rfl⟩
        left_inv := fun ⟨⟨p1, p2⟩, hp⟩ => by
          apply Subtype.ext
          apply Prod.ext
          · ext x
            dsimp only
            have hx := congrFun hp x
            dsimp [xorVec] at hx
            rw [← hx]
            cases p1 x <;> cases p2 x <;> rfl
          · rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr eqv, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hPairStep :
      (∑ pairs : Fin k → (Fin n → Bool) × (Fin n → Bool),
        ∏ j : Fin m, signBool (decide (∀ i : Fin k, xorVec (pairs i) (blocks j i) = true))) =
      (2 ^ n : ℝ) ^ k *
        ∑ u : Fin k → (Fin n → Bool),
          ∏ j : Fin m, signBool (decide (∀ i : Fin k, u i (blocks j i) = true)) := by
    let phi : Fin k → ((Fin n → Bool) × (Fin n → Bool)) → (Fin n → Bool) := fun _ => xorVec
    have hFib := Finset.sum_fiberwise (Finset.univ : Finset (Fin k → (Fin n → Bool) × (Fin n → Bool)))
      (fun pairs i => xorVec (pairs i))
      (fun pairs => ∏ j : Fin m, signBool (decide (∀ i : Fin k, xorVec (pairs i) (blocks j i) = true)))
    rw [← hFib]
    have hInnerConst : ∀ u : Fin k → (Fin n → Bool),
        (∑ pairs ∈ Finset.univ.filter (fun p : Fin k → (Fin n → Bool) × (Fin n → Bool) =>
            (fun i => xorVec (p i)) = u),
          ∏ j : Fin m, signBool (decide (∀ i : Fin k, xorVec (pairs i) (blocks j i) = true))) =
        (2 ^ n : ℝ) ^ k * ∏ j : Fin m, signBool (decide (∀ i : Fin k, u i (blocks j i) = true)) := by
      intro u
      have hCongr : ∑ pairs ∈ Finset.univ.filter (fun p : Fin k → (Fin n → Bool) × (Fin n → Bool) =>
            (fun i => xorVec (p i)) = u),
            ∏ j : Fin m, signBool (decide (∀ i : Fin k, xorVec (pairs i) (blocks j i) = true)) =
          ∑ _pairs ∈ Finset.univ.filter (fun p : Fin k → (Fin n → Bool) × (Fin n → Bool) =>
            (fun i => xorVec (p i)) = u),
            ∏ j : Fin m, signBool (decide (∀ i : Fin k, u i (blocks j i) = true)) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_filter] at hp
        congr 1
        ext j
        have hu := hp.2
        simp_rw [← congrFun hu]
      rw [hCongr, Finset.sum_const, nsmul_eq_mul]
      have hSetEq : (Finset.univ.filter (fun p : Fin k → (Fin n → Bool) × (Fin n → Bool) =>
            (fun i => xorVec (p i)) = u)) =
          Fintype.piFinset (fun i => Finset.univ.filter fun q => xorVec q = u i) := by
        ext p
        simp [Fintype.mem_piFinset, funext_iff]
      rw [hSetEq, Fintype.card_piFinset]
      have hProdCard : (∏ i : Fin k, (Finset.univ.filter fun q => xorVec q = u i).card) =
          (2 ^ n) ^ k := by
        simp_rw [hXorFiber]
        simp
      rw [hProdCard]
      push_cast
      rfl
    simp_rw [hInnerConst, ← Finset.mul_sum]
  have hMLeN : m ≤ n := by
    let i0 : Fin k := ⟨0, hk⟩
    calc
      m = Fintype.card (Fin m) := (Fintype.card_fin m).symm
      _ ≤ Fintype.card (Fin n) := Fintype.card_le_of_injective _ (hInj i0)
      _ = n := Fintype.card_fin n
  have hUStep :
      (∑ u : Fin k → (Fin n → Bool),
        ∏ j : Fin m, signBool (decide (∀ i : Fin k, u i (blocks j i) = true))) =
      (2 ^ (n - m) : ℝ) ^ k *
        ∑ z : Fin k → (Fin m → Bool),
          ∏ j : Fin m, signBool (decide (∀ i : Fin k, z i j = true)) := by
    have hFib := Finset.sum_fiberwise (Finset.univ : Finset (Fin k → (Fin n → Bool)))
      (fun u i j => u i (blocks j i))
      (fun u => ∏ j : Fin m, signBool (decide (∀ i : Fin k, u i (blocks j i) = true)))
    rw [← hFib]
    have hInnerConst : ∀ z : Fin k → (Fin m → Bool),
        (∑ u ∈ Finset.univ.filter (fun u : Fin k → (Fin n → Bool) =>
            (fun i j => u i (blocks j i)) = z),
          ∏ j : Fin m, signBool (decide (∀ i : Fin k, u i (blocks j i) = true))) =
        (2 ^ (n - m) : ℝ) ^ k * ∏ j : Fin m, signBool (decide (∀ i : Fin k, z i j = true)) := by
      intro z
      have hCongr : ∑ u ∈ Finset.univ.filter (fun u : Fin k → (Fin n → Bool) =>
            (fun i j => u i (blocks j i)) = z),
            ∏ j : Fin m, signBool (decide (∀ i : Fin k, u i (blocks j i) = true)) =
          ∑ _u ∈ Finset.univ.filter (fun u : Fin k → (Fin n → Bool) =>
            (fun i j => u i (blocks j i)) = z),
            ∏ j : Fin m, signBool (decide (∀ i : Fin k, z i j = true)) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.mem_filter] at hu
        congr 1
        ext j
        have hz := hu.2
        have hj : ∀ i, u i (blocks j i) = z i j := fun i => congrFun (congrFun hz i) j
        simp_rw [hj]
      rw [hCongr, Finset.sum_const, nsmul_eq_mul]
      have hSetEq : (Finset.univ.filter (fun u : Fin k → (Fin n → Bool) =>
            (fun i j => u i (blocks j i)) = z)) =
          Fintype.piFinset (fun i => Finset.univ.filter fun v => (fun j => v (blocks j i)) = z i) := by
        ext u
        simp [Fintype.mem_piFinset, funext_iff]
      rw [hSetEq, Fintype.card_piFinset]
      have hProdCard : (∏ i : Fin k,
          (Finset.univ.filter fun v : Fin n → Bool => (fun j => v (blocks j i)) = z i).card) =
          (2 ^ (n - m)) ^ k := by
        have hEach : ∀ i : Fin k,
            (Finset.univ.filter fun v : Fin n → Bool => (fun j => v (blocks j i)) = z i).card =
              2 ^ (n - m) := fun i => restrict_injective_fiber_card (fun j => blocks j i) (hInj i) (z i)
        simp_rw [hEach]
        simp
      rw [hProdCard]
      push_cast
      rfl
    simp_rw [hInnerConst, ← Finset.mul_sum]
  have hZSum :
      (∑ z : Fin k → (Fin m → Bool),
        ∏ j : Fin m, signBool (decide (∀ i : Fin k, z i j = true))) =
      ((2 : ℝ) ^ k - 2) ^ m := by
    let swapEq : (Fin k → (Fin m → Bool)) ≃ (Fin m → (Fin k → Bool)) :=
      { toFun := fun z j i => z i j
        invFun := fun w i j => w j i
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hSw := Fintype.sum_equiv swapEq
      (fun z => ∏ j : Fin m, signBool (decide (∀ i : Fin k, z i j = true)))
      (fun w => ∏ j : Fin m, signBool (decide (∀ i : Fin k, w j i = true)))
      (fun _ => rfl)
    rw [hSw, ← Fintype.sum_pow (fun a : Fin k → Bool => signBool (decide (∀ i : Fin k, a i = true))) m]
    congr 1
    let ones : Fin k → Bool := fun _ => true
    have hOnes : signBool (decide (∀ i : Fin k, ones i = true)) = -1 := by simp [ones, signBool]
    have hOther : ∀ a ∈ (Finset.univ : Finset (Fin k → Bool)).erase ones,
        signBool (decide (∀ i : Fin k, a i = true)) = 1 := by
      intro a ha
      have hNe : a ≠ ones := (Finset.mem_erase.mp ha).1
      have hNot : ¬ (∀ i : Fin k, a i = true) := fun hAll => hNe (funext hAll)
      simp [hNot, signBool]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ones), hOnes,
      Finset.sum_congr rfl hOther, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ ones),
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hOneLe : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    rw [Nat.cast_sub hOneLe]
    push_cast
    ring
  have hXorComm :
      ((2 ^ n : ℝ) ^ (2 * k + 1))⁻¹ *
        (∑ pairs : Fin k → (Fin n → Bool) × (Fin n → Bool),
          ((2 ^ n : ℕ) : ℝ) * ∏ j : Fin m,
            signBool (decide (∀ i : Fin k, xor ((pairs i).1 (blocks j i)) ((pairs i).2 (blocks j i)) = true))) =
      ((2 ^ n : ℝ) ^ (2 * k + 1))⁻¹ * ((2 ^ n : ℝ) *
        ∑ pairs : Fin k → (Fin n → Bool) × (Fin n → Bool),
          ∏ j : Fin m, signBool (decide (∀ i : Fin k, xorVec (pairs i) (blocks j i) = true))) := by
    push_cast
    rw [← Finset.mul_sum]
  rw [hXorComm, hPairStep, hUStep, hZSum]
  have hPowSplit : (2 ^ n : ℝ) = (2 ^ (n - m) : ℝ) * (2 ^ m : ℝ) := by
    rw [← pow_add, Nat.sub_add_cancel hMLeN]
  have hPow2K : (2 ^ n : ℝ) ≠ 0 := by positivity
  have hPowKNe : (2 : ℝ) ^ k ≠ 0 := by positivity
  calc
    ((2 ^ n : ℝ) ^ (2 * k + 1))⁻¹ *
        ((2 ^ n : ℝ) * ((2 ^ n : ℝ) ^ k * ((2 ^ (n - m) : ℝ) ^ k * ((2 : ℝ) ^ k - 2) ^ m)))
        = (((2 ^ n : ℝ) ^ k)⁻¹ * (2 ^ (n - m) : ℝ) ^ k) * ((2 : ℝ) ^ k - 2) ^ m := by
            have hExp : 2 * k + 1 = 1 + k + k := by omega
            rw [hExp, pow_add, pow_add, pow_one]
            field_simp [hPow2K]
    _ = ((2 ^ m : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k - 2) ^ m := by
            rw [hPowSplit, mul_pow, mul_inv]
            field_simp
    _ = ((2 : ℝ) ^ k)⁻¹ ^ m * ((2 : ℝ) ^ k - 2) ^ m := by
            rw [← pow_mul, mul_comm m k, pow_mul, ← inv_pow]
    _ = (1 - 2 / (2 : ℝ) ^ k) ^ m := by
            rw [← mul_pow]
            congr 1
            field_simp [hPowKNe]

/-- **BNS Discrepancy for Repeat-Accumulate `xorAccum` over `m` `AND_k` Blocks (`nof_cylinder_xorAccum_discrepancy`):**
    For `1 ≤ k`, ANY valid `NOFPartition n k`, `m` blockwise-disjoint `k`-tuples `blocks`, and
    ANY `k`-party cylinder intersection `C` (`IsCylinderIntersection P C`),
    `(discReal (gipXorAccumFn blocks) C) ^ (2 ^ k) ≤ (1 - 2 / (2 : ℝ) ^ k) ^ m`. -/
theorem nof_cylinder_xorAccum_discrepancy {m k n : ℕ} (hk : 1 ≤ k)
    (P : NOFPartition n k) (blocks : Fin m → Fin k → Fin n)
    (hIn : ∀ j i, blocks j i ∈ P.parts i)
    (hInj : ∀ i : Fin k, Function.Injective (fun j => blocks j i))
    {C : Finset (Fin n → Bool)} (hC : IsCylinderIntersection P C) :
    (discReal (gipXorAccumFn blocks) C) ^ (2 ^ k) ≤ (1 - 2 / (2 : ℝ) ^ k) ^ m := by
  classical
  rcases hC with ⟨cyl, hCyl, hMemC⟩
  have hCEq : C = interOn (List.finRange k) cyl := by
    ext ρ
    simp [interOn, hMemC]
  rw [hCEq]
  have hLNe : List.finRange k ≠ [] := by
    intro hEmpty
    have := congrArg List.length hEmpty
    simp at this
    omega
  have hBNS := bns_cylinder_discrepancy_bound P (List.finRange k) hLNe
    (List.nodup_finRange k) (gipXorAccumFn blocks) cyl hCyl
  rw [List.length_finRange] at hBNS
  exact hBNS.trans_eq (cubeExp_gipXorAccum_eq hk P blocks hIn hInj)

/-- **Connection to `secretShareLift_bitFixingImmune` (`secretShareLift_forehead_survives`):**
    Fixing any `S` of at most `t` coordinates (e.g., `k - 1` foreheads with `≤ t` bits) in
    `secretShareLift t B` leaves BOTH `YES` and `N` witnesses non-empty and indistinguishable on `S`. -/
theorem secretShareLift_forehead_survives {t B : ℕ}
    (Y₀ N₀ : Finset (Fin B → Bool)) (hY : Y₀.Nonempty) (hN : N₀.Nonempty)
    (S : Finset (Fin (t + 1) × Fin B)) (hS : S.card ≤ t)
    (val : Fin (t + 1) × Fin B → Bool) :
    (∃ y ∈ secretShareLift t B Y₀, ∀ a ∈ S, y a = val a) ∧
    (∃ x ∈ secretShareLift t B N₀, ∀ a ∈ S, x a = val a) :=
  secretShareLift_bitFixingImmune hY hN S hS val

/-- Linear `ZMod 2` share-decoding & coordinate-restriction constraint map used to bound the
    remaining affine fiber dimension after fixing coordinates `S`. -/
def shareConstraintMap (t B : ℕ) (S : Finset (Fin (t + 1) × Fin B)) :
    (Fin (t + 1) × Fin B → ZMod 2) →ₗ[ZMod 2] (S → ZMod 2) × (Fin B → ZMod 2) where
  toFun x := (fun a => x a.1, fun j => ∑ i : Fin (t + 1), x (i, j))
  map_add' x y := by
    ext
    · simp
    · simp [Finset.sum_add_distrib]
  map_smul' c x := by
    ext
    · simp
    · simp [Finset.mul_sum]

/-- **Uncollapsed Affine Subspace Rank (`secretShareLift_affine_fiber_finrank`):**
    After fixing any `S : Finset (Fin (t + 1) × Fin B)` (`S.card ≤ t`, e.g., `k - 1` foreheads),
    the linear translation kernel preserving all fixed bits AND `decodeShare` has `ZMod 2` dimension
    at least `t * B - S.card` (and `≥ t` whenever `2 ≤ B`). -/
theorem secretShareLift_affine_fiber_finrank {t B : ℕ}
    (S : Finset (Fin (t + 1) × Fin B)) (_hS : S.card ≤ t) :
    t * B - S.card ≤ Module.finrank (ZMod 2) (LinearMap.ker (shareConstraintMap t B S)) := by
  have hRankNull := LinearMap.finrank_range_add_finrank_ker (shareConstraintMap t B S)
  have hDom : Module.finrank (ZMod 2) (Fin (t + 1) × Fin B → ZMod 2) = t * B + B := by
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  have hCod : Module.finrank (ZMod 2) ((S → ZMod 2) × (Fin B → ZMod 2)) = S.card + B := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Fintype.card_coe,
      Fintype.card_fin]
  have hRangeLe : Module.finrank (ZMod 2) (LinearMap.range (shareConstraintMap t B S)) ≤
      S.card + B :=
    (Submodule.finrank_le (LinearMap.range (shareConstraintMap t B S))).trans_eq hCod
  rw [hDom] at hRankNull
  omega

theorem secretShareLift_affine_fiber_finrank_ge_t {t B : ℕ} (hB : 2 ≤ B)
    (S : Finset (Fin (t + 1) × Fin B)) (hS : S.card ≤ t) :
    t ≤ Module.finrank (ZMod 2) (LinearMap.ker (shareConstraintMap t B S)) := by
  have hBase := secretShareLift_affine_fiber_finrank S hS
  have hMul : t * 2 ≤ t * B := Nat.mul_le_mul_left t hB
  omega

end BNSDiscrepancyAndBitFixing

section NOFSeparatorRigidityBound

/-- **NOF Separator Size Lower Bound (`nof_separator_size_lower_bound`):**
    Combining `separator_induces_nof_partition` and `nof_cylinder_xorAccum_discrepancy`, any
    `GenDAG` `D` computing `gipXorAccumFn blocks` whose separator `S` touches `< k` partition
    blocks per wire and residual cone satisfies:
    `|Acc(gipXorAccumFn blocks)| ^ (2^k) ≤ ((2 ^ S.card : ℝ) * 2 ^ n) ^ (2^k) * (1 - 2 / 2^k) ^ m`. -/
theorem nof_separator_size_lower_bound {m k n : ℕ} (hk : 1 ≤ k)
    (P : NOFPartition n k) (blocks : Fin m → Fin k → Fin n)
    (hIn : ∀ j i, blocks j i ∈ P.parts i)
    (hInj : ∀ i : Fin k, Function.Injective (fun j => blocks j i))
    (D : List (GenGate (Fin n))) (hComp : GenDAG.wireFn D 0 = gipXorAccumFn blocks)
    (S : Finset ℕ)
    (hSepCross : ∀ idx ∈ S, idx < D.length →
      (P.touchedParts (wireCone ∅ D (D.length - 1 - idx))).card < k)
    (hResCross : (P.touchedParts (residualCone S D)).card < k) :
    ((Finset.univ.filter (fun ρ => gipXorAccumFn blocks ρ = true)).card : ℝ) ^ (2 ^ k) ≤
      ((2 ^ S.card : ℝ) * (2 ^ n : ℝ)) ^ (2 ^ k) * (1 - 2 / (2 : ℝ) ^ k) ^ m := by
  classical
  rcases separator_induces_nof_partition P D S (le_refl S.card) hSepCross hResCross with
    ⟨ℱ, hℱCard, hℱCyl, hℱMono, hℱCover⟩
  let accSet := Finset.univ.filter (fun ρ => gipXorAccumFn blocks ρ = true)
  have hAccEq : accSet = ℱ.biUnion id := by
    dsimp [accSet]
    simp_rw [← hComp]
    exact hℱCover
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
        have hT := hℱMono C hC ρ hρ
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
      (2 ^ S.card : ℝ) * ((2 ^ n : ℝ) * ((1 - 2 / (2 : ℝ) ^ k) ^ m) ^ ((2 ^ k : ℝ)⁻¹)) := by
    calc
      (accSet.card : ℝ) ≤ ∑ C ∈ ℱ, (C.card : ℝ) := hCardLe
      _ ≤ ∑ _C ∈ ℱ, (2 ^ n : ℝ) * ((1 - 2 / (2 : ℝ) ^ k) ^ m) ^ ((2 ^ k : ℝ)⁻¹) :=
            Finset.sum_le_sum hPerC
      _ = (ℱ.card : ℝ) * ((2 ^ n : ℝ) * ((1 - 2 / (2 : ℝ) ^ k) ^ m) ^ ((2 ^ k : ℝ)⁻¹)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 ^ S.card : ℝ) * ((2 ^ n : ℝ) * ((1 - 2 / (2 : ℝ) ^ k) ^ m) ^ ((2 ^ k : ℝ)⁻¹)) := by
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

/-- **Main NOF Separator Rigidity Theorem (`nof_separator_rigidity_bound`):**
    Combines `nof_separator_size_lower_bound` (BNS discrepancy + `xorAccum`) with
    `gate_or_entanglement_lower_bound` (`EntanglementConservation.lean`) for ANY `GenDAG` `D`:
    1. Enforces exponential BNS separator starvation across bounded-crossing cuts `S`,
    2. Enforces weighted potential lower bound `t * stepDelta ≤ W.alpha * D.length`, AND
    3. Enforces shared-wire / formula-unrolling conservation (`B + 1 ≤ sharedWireCount D` or
       `T_formula < D.length * (2 * D.length + 1) ^ B`). -/
theorem nof_separator_rigidity_bound {m k n : ℕ} (hk : 1 ≤ k)
    (P : NOFPartition n k) (blocks : Fin m → Fin k → Fin n)
    (hIn : ∀ j i, blocks j i ∈ P.parts i)
    (hInj : ∀ i : Fin k, Function.Injective (fun j => blocks j i))
    (D : List (GenGate (Fin n))) (hComp : GenDAG.wireFn D 0 = gipXorAccumFn blocks)
    (S : Finset ℕ)
    (hSepCross : ∀ idx ∈ S, idx < D.length →
      (P.touchedParts (wireCone ∅ D (D.length - 1 - idx))).card < k)
    (hResCross : (P.touchedParts (residualCone S D)).card < k)
    (W : DAGPotentialWeights)
    (BlockInv : ℕ → Finset (Fin n → Bool) → Finset (Fin n → Bool) → Prop)
    (blockWidth stepDelta T_formula B t : ℕ)
    (hStep : ∀ r (C' : List (GenGate (Fin n))) (Y' N' : Finset (Fin n → Bool)),
      SeparatesPromise C' Y' N' → BlockInv (r + 1) Y' N' →
      ∃ (S' : Finset (Fin n)) (_val : Fin n → Bool)
        (Y'' N'' : Finset (Fin n → Bool)) (C'' : List (GenGate (Fin n))),
        S'.card ≤ blockWidth ∧
        SeparatesPromise C'' Y'' N'' ∧
        BlockInv r Y'' N'' ∧
        evalPotential W C'' + stepDelta ≤ evalPotential W C')
    (Y N : Finset (Fin n → Bool))
    (hSep : SeparatesPromise D Y N) (hInv : BlockInv t Y N)
    (hFormulaLB : ∀ F : GenFormula (Fin n), SeparatesFormula F Y N → T_formula < F.gateSize) :
    ((Finset.univ.filter (fun ρ => gipXorAccumFn blocks ρ = true)).card : ℝ) ^ (2 ^ k) ≤
        ((2 ^ S.card : ℝ) * (2 ^ n : ℝ)) ^ (2 ^ k) * (1 - 2 / (2 : ℝ) ^ k) ^ m ∧
      t * stepDelta ≤ W.alpha * D.length ∧
      (B + 1 ≤ GenDAG.sharedWireCount D ∨
        T_formula < D.length * (2 * D.length + 1) ^ B) := by
  refine ⟨nof_separator_size_lower_bound hk P blocks hIn hInj D hComp S hSepCross hResCross, ?_⟩
  exact gate_or_entanglement_lower_bound W BlockInv blockWidth stepDelta T_formula B t
    hStep D Y N hSep hInv hFormulaLB

/-- **Strict Joint `|S| + entanglement(D)` Lower Bound (`nof_separator_plus_entanglement_bound`):**
    Whenever the BNS discrepancy threshold forces `s_min ≤ S.card` (i.e. `((2 ^ S.card) * ...)` fails
    for all `|S| < s_min`) and formula-unrolling forbids `D.length * (2 * D.length + 1)^B ≤ T_formula`,
    every separating `GenDAG` `D` satisfies `s_min + B + 1 ≤ S.card + GenDAG.sharedWireCount D`,
    ruling out sub-threshold simulation via bounded-crossing separators and low-sharing DAGs. -/
theorem nof_separator_plus_entanglement_bound {m k n s_min : ℕ} (hk : 1 ≤ k)
    (P : NOFPartition n k) (blocks : Fin m → Fin k → Fin n)
    (hIn : ∀ j i, blocks j i ∈ P.parts i)
    (hInj : ∀ i : Fin k, Function.Injective (fun j => blocks j i))
    (D : List (GenGate (Fin n))) (hComp : GenDAG.wireFn D 0 = gipXorAccumFn blocks)
    (S : Finset ℕ)
    (hSepCross : ∀ idx ∈ S, idx < D.length →
      (P.touchedParts (wireCone ∅ D (D.length - 1 - idx))).card < k)
    (hResCross : (P.touchedParts (residualCone S D)).card < k)
    (hThreshold : ∀ s : ℕ, s < s_min →
      ((2 ^ s : ℝ) * (2 ^ n : ℝ)) ^ (2 ^ k) * (1 - 2 / (2 : ℝ) ^ k) ^ m <
        ((Finset.univ.filter (fun ρ => gipXorAccumFn blocks ρ = true)).card : ℝ) ^ (2 ^ k))
    {T_formula B : ℕ} {Y N : Finset (Fin n → Bool)}
    (hFormulaLB : ∀ F : GenFormula (Fin n), SeparatesFormula F Y N → T_formula < F.gateSize)
    (hSep : SeparatesPromise D Y N)
    (hSizeCap : D.length * (2 * D.length + 1) ^ B ≤ T_formula) :
    s_min + (B + 1) ≤ S.card + GenDAG.sharedWireCount D := by
  have hBNS := nof_separator_size_lower_bound hk P blocks hIn hInj D hComp S hSepCross hResCross
  have hSMin : s_min ≤ S.card := by
    by_contra hLt
    have hStrict := hThreshold S.card (by omega)
    exact (not_le_of_gt hStrict) hBNS
  have hEnt : B + 1 ≤ GenDAG.sharedWireCount D := by
    by_contra hLow
    have hLe : GenDAG.sharedWireCount D ≤ B := by omega
    have hBlow := low_sharing_forces_large_dag hFormulaLB D hSep hLe
    omega
  exact Nat.add_le_add hSMin hEnt

end NOFSeparatorRigidityBound

end PVsNpLab
