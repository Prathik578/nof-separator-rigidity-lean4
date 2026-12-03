import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import PVsNpLab.EntanglementConservation

/-!
Copyright (c) 2026 Prathik Naidu. All rights reserved.
Released under Apache 2.0 license.

# Cross-Separator Parity & Sheaf Rigidity Against Valiant Depth Collapse (Module #24)

Builds directly on `PVsNpLab.EntanglementConservation`, `PVsNpLab.AntiShortcutBlockElimination`,
and `PVsNpLab.SuperlinearDischarge` (`23/23` active modules):

## 1. Separator Conditioning & Residual Cone (`SeparatorConditioning`)
- `actualWireAssign C ρ idx`: bottom-up Boolean wire assignment computed by `GenDAG` `C` on `ρ`.
- `conditionOnWireSet S a C`: replaces every wire with bottom-up index `idx ∈ S` by `.const (a idx)`
  without permuting indices (`(conditionOnWireSet S a C).length = C.length`).
- `conditionOnWireSet_evalPrefix` & `conditionOnWireSet_wireFn`: exact semantic conditioning law
  `GenDAG.wireFn C 0 ρ = GenDAG.wireFn (conditionOnWireSet S (actualWireAssign C ρ) C) 0 ρ`.
- `wireCone S C k` & `residualCone S C`: exact input-variable support reachable from wire `k`
  (resp. root `0`) without crossing separator wires `S`, proving
  `conditionOnWireSet_wireFn_eq_of_eqOn_wireCone` and
  `fullWireCone_subset_residual_union_sep`.

## 2. Small-Cone Blindness Against Bit-Fixing Immunity (`SmallConeBlindness`)
- `small_cone_blind_to_bitFixingImmune`: ANY Boolean function supported on `V : Finset α` with
  `V.card ≤ t` agrees on at least one pair `(y, x) ∈ Y × N` whenever `BitFixingImmune t Y N`.
- `separator_branches_all_blind`: whenever `(residualCone S C).card ≤ t` and
  `BitFixingImmune t Y N`, EVERY conditioned Valiant branch fails `SeparatesPromise`.
- `secretShare_small_cone_all_blind`: instantiates `separator_branches_all_blind` directly on
  `secretShareLift` (`2^{o(N)}`-sparse `t`-bit-fixing immune promises).

## 3. Valiant Separator Starvation & Fiber Obstruction (`ValiantSeparatorStarvation`)
- `valiant_separator_starvation_lower_bound` & `valiant_separator_degree_lower_bound`:
  for any separating `GenDAG` `C` and arbitrary wire cut `S`,
  `t + 1 ≤ (residualCone S C).card + S.card * d_sep` (when each wire in `S` has cone `≤ d_sep`).
- `separator_fiber_immunity_obstruction`: partitioning `(Y, N)` across the `≤ 2 ^ S.card`
  separator fibers `sepFiberAssign S C ρ` leaves ZERO fibers preserving `(residualCone S C).card`-
  bit-fixing immunity—forcing any Valiant collapse (`d_cone ≪ t`) to leak global parity
  information across the `k_sep` severed separator wires themselves.
-/

namespace PVsNpLab

section SeparatorConditioning

/-- Bottom-up Boolean value of wire `idx` (0-indexed from leaves) in `GenDAG` `C` on `ρ`. -/
def actualWireAssign {α : Type*} (C : List (GenGate α)) (ρ : α → Bool) (idx : ℕ) : Bool :=
  (GenDAG.evalPrefix ρ C).reverse.getD idx false

lemma evalPrefix_length_eq {α : Type*} (ρ : α → Bool) (C : List (GenGate α)) :
    (GenDAG.evalPrefix ρ C).length = C.length := by
  induction C with
  | nil => rfl
  | cons g gs ih => simp [GenDAG.evalPrefix, ih]

lemma actualWireAssign_cons_of_lt {α : Type*} (g : GenGate α) (gs : List (GenGate α))
    (ρ : α → Bool) {idx : ℕ} (hIdx : idx < gs.length) :
    actualWireAssign (g :: gs) ρ idx = actualWireAssign gs ρ idx := by
  unfold actualWireAssign
  simp only [GenDAG.evalPrefix, List.reverse_cons]
  have hLen : (GenDAG.evalPrefix ρ gs).reverse.length = gs.length := by
    rw [List.length_reverse, evalPrefix_length_eq]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
  rfl

lemma actualWireAssign_cons_head {α : Type*} (g : GenGate α) (gs : List (GenGate α))
    (ρ : α → Bool) :
    actualWireAssign (g :: gs) ρ gs.length = (GenDAG.evalPrefix ρ (g :: gs)).getD 0 false := by
  unfold actualWireAssign
  simp only [GenDAG.evalPrefix, List.reverse_cons, List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero]
  have hLen : (GenDAG.evalPrefix ρ gs).reverse.length = gs.length := by
    rw [List.length_reverse, evalPrefix_length_eq]
  have hSub : gs.length - (GenDAG.evalPrefix ρ gs).reverse.length = 0 := by omega
  rw [List.getElem?_append_right (by omega), hSub]
  simp

/-- Replace every wire whose bottom-up index belongs to `S` with `.const (a idx)`,
    preserving list length and all wire indices. -/
def conditionOnWireSet {α : Type*} (S : Finset ℕ) (a : ℕ → Bool) :
    List (GenGate α) → List (GenGate α)
  | [] => []
  | g :: gs =>
      let g' := if gs.length ∈ S then GenGate.const (a gs.length) else g
      g' :: conditionOnWireSet S a gs

@[simp]
lemma conditionOnWireSet_length {α : Type*} (S : Finset ℕ) (a : ℕ → Bool)
    (C : List (GenGate α)) :
    (conditionOnWireSet S a C).length = C.length := by
  induction C with
  | nil => rfl
  | cons g gs ih => simp [conditionOnWireSet, ih]

/-- Conditioning `C` on any `a` matching `actualWireAssign C ρ` on `S` preserves the full
    evaluation trace `GenDAG.evalPrefix ρ C`. -/
theorem conditionOnWireSet_evalPrefix {α : Type*} (S : Finset ℕ) (C : List (GenGate α))
    (ρ : α → Bool) (a : ℕ → Bool)
    (ha : ∀ idx < C.length, idx ∈ S → a idx = actualWireAssign C ρ idx) :
    GenDAG.evalPrefix ρ (conditionOnWireSet S a C) = GenDAG.evalPrefix ρ C := by
  induction C with
  | nil => rfl
  | cons g gs ih =>
    have haGs : ∀ idx < gs.length, idx ∈ S → a idx = actualWireAssign gs ρ idx := by
      intro idx hLt hMem
      rw [← actualWireAssign_cons_of_lt g gs ρ hLt]
      exact ha idx (Nat.lt_succ_of_lt hLt) hMem
    have hPrev : GenDAG.evalPrefix ρ (conditionOnWireSet S a gs) = GenDAG.evalPrefix ρ gs :=
      ih haGs
    by_cases hMem : gs.length ∈ S
    · have hEq : a gs.length = actualWireAssign (g :: gs) ρ gs.length :=
        ha gs.length (Nat.lt_succ_self gs.length) hMem
      rw [actualWireAssign_cons_head] at hEq
      simp only [conditionOnWireSet, hMem, ↓reduceIte, GenDAG.evalPrefix, hPrev]
      cases g with
      | const b => simpa [GenDAG.evalPrefix] using hEq
      | var x => simpa [GenDAG.evalPrefix] using hEq
      | not i => simpa [GenDAG.evalPrefix] using hEq
      | and i j => simpa [GenDAG.evalPrefix] using hEq
      | or i j => simpa [GenDAG.evalPrefix] using hEq
    · simp only [conditionOnWireSet, hMem, ↓reduceIte, GenDAG.evalPrefix, hPrev]

theorem conditionOnWireSet_wireFn {α : Type*} (S : Finset ℕ) (C : List (GenGate α))
    (k : ℕ) (ρ : α → Bool) :
    GenDAG.wireFn (conditionOnWireSet S (actualWireAssign C ρ) C) k ρ = GenDAG.wireFn C k ρ := by
  unfold GenDAG.wireFn
  rw [conditionOnWireSet_evalPrefix S C ρ (actualWireAssign C ρ) (fun _ _ _ => rfl)]

/-- Input variables reachable from top-down wire index `k` without crossing any separator
    wire in `S` (bottom-up indices). -/
def wireCone {α : Type*} [DecidableEq α] (S : Finset ℕ) :
    List (GenGate α) → ℕ → Finset α
  | [], _ => ∅
  | g :: gs, 0 =>
      if gs.length ∈ S then ∅
      else match g with
        | .const _ => ∅
        | .var x => {x}
        | .not i => wireCone S gs i
        | .and i j => wireCone S gs i ∪ wireCone S gs j
        | .or i j => wireCone S gs i ∪ wireCone S gs j
  | _ :: gs, k + 1 => wireCone S gs k

/-- Residual active input variables reachable from the output root `0` after cutting `S`. -/
def residualCone {α : Type*} [DecidableEq α] (S : Finset ℕ) (C : List (GenGate α)) : Finset α :=
  wireCone S C 0

lemma wireCone_subset_varsFinset {α : Type*} [DecidableEq α] (S : Finset ℕ)
    (C : List (GenGate α)) (k : ℕ) :
    wireCone S C k ⊆ GenDAG.varsFinset C := by
  induction C generalizing k with
  | nil => simp [wireCone]
  | cons g gs ih =>
    cases k with
    | zero =>
      by_cases hMem : gs.length ∈ S
      · simp [wireCone, hMem]
      · cases g with
        | const _ => simp [wireCone, hMem]
        | var x => simp [wireCone, hMem, GenDAG.varsFinset]
        | not i =>
          simp only [wireCone, hMem, ↓reduceIte, GenDAG.varsFinset]
          exact ih i
        | and i j =>
          simp only [wireCone, hMem, ↓reduceIte, GenDAG.varsFinset]
          exact Finset.union_subset (ih i) (ih j)
        | or i j =>
          simp only [wireCone, hMem, ↓reduceIte, GenDAG.varsFinset]
          exact Finset.union_subset (ih i) (ih j)
    | succ m =>
      simp only [wireCone]
      intro x hx
      have hx' := ih m hx
      cases g <;> simp [GenDAG.varsFinset, hx']

/-- Any conditioned branch `conditionOnWireSet S a C` computes wire `k` using ONLY the input
    variables inside `wireCone S C k`. -/
theorem conditionOnWireSet_wireFn_eq_of_eqOn_wireCone {α : Type*} [DecidableEq α]
    (S : Finset ℕ) (a : ℕ → Bool) (C : List (GenGate α)) (k : ℕ)
    (ρ₁ ρ₂ : α → Bool) (hEq : ∀ x ∈ wireCone S C k, ρ₁ x = ρ₂ x) :
    GenDAG.wireFn (conditionOnWireSet S a C) k ρ₁ =
      GenDAG.wireFn (conditionOnWireSet S a C) k ρ₂ := by
  induction C generalizing k with
  | nil => simp [conditionOnWireSet, GenDAG.wireFn, GenDAG.evalPrefix]
  | cons g gs ih =>
    cases k with
    | zero =>
      by_cases hMem : gs.length ∈ S
      · simp [conditionOnWireSet, hMem, GenDAG.wireFn, GenDAG.evalPrefix]
      · cases g with
        | const b =>
          simp [conditionOnWireSet, hMem, GenDAG.wireFn, GenDAG.evalPrefix]
        | var x =>
          have hx : ρ₁ x = ρ₂ x := hEq x (by simp [wireCone, hMem])
          simp [conditionOnWireSet, hMem, GenDAG.wireFn, GenDAG.evalPrefix, hx]
        | not i =>
          have hi : GenDAG.wireFn (conditionOnWireSet S a gs) i ρ₁ =
              GenDAG.wireFn (conditionOnWireSet S a gs) i ρ₂ :=
            ih i (by simpa [wireCone, hMem] using hEq)
          simpa [conditionOnWireSet, hMem, GenDAG.wireFn, GenDAG.evalPrefix] using congrArg not hi
        | and i j =>
          have hSubI : ∀ x ∈ wireCone S gs i, ρ₁ x = ρ₂ x := fun x hx =>
            hEq x (by simp [wireCone, hMem, hx])
          have hSubJ : ∀ x ∈ wireCone S gs j, ρ₁ x = ρ₂ x := fun x hx =>
            hEq x (by simp [wireCone, hMem, hx])
          have hi := ih i hSubI
          have hj := ih j hSubJ
          simpa [conditionOnWireSet, hMem, GenDAG.wireFn, GenDAG.evalPrefix] using
            congrArg₂ (· && ·) hi hj
        | or i j =>
          have hSubI : ∀ x ∈ wireCone S gs i, ρ₁ x = ρ₂ x := fun x hx =>
            hEq x (by simp [wireCone, hMem, hx])
          have hSubJ : ∀ x ∈ wireCone S gs j, ρ₁ x = ρ₂ x := fun x hx =>
            hEq x (by simp [wireCone, hMem, hx])
          have hi := ih i hSubI
          have hj := ih j hSubJ
          simpa [conditionOnWireSet, hMem, GenDAG.wireFn, GenDAG.evalPrefix] using
            congrArg₂ (· || ·) hi hj
    | succ m =>
      have hm : ∀ x ∈ wireCone S gs m, ρ₁ x = ρ₂ x := by
        simpa [wireCone] using hEq
      have hRec := ih m hm
      simpa [conditionOnWireSet, GenDAG.wireFn, GenDAG.evalPrefix] using hRec

@[simp]
lemma conditionOnWireSet_empty {α : Type*} (a : ℕ → Bool) (C : List (GenGate α)) :
    conditionOnWireSet ∅ a C = C := by
  induction C with
  | nil => rfl
  | cons g gs ih => simp only [conditionOnWireSet, Finset.notMem_empty, ↓reduceIte, ih]

/-- Evaluating the unconditioned `GenDAG` `C` on wire `k` depends only on `wireCone ∅ C k`. -/
theorem wireFn_eq_of_eqOn_fullWireCone {α : Type*} [DecidableEq α]
    (C : List (GenGate α)) (k : ℕ) (ρ₁ ρ₂ : α → Bool)
    (hEq : ∀ x ∈ wireCone ∅ C k, ρ₁ x = ρ₂ x) :
    GenDAG.wireFn C k ρ₁ = GenDAG.wireFn C k ρ₂ := by
  have hBranch := conditionOnWireSet_wireFn_eq_of_eqOn_wireCone ∅ (fun _ => false) C k ρ₁ ρ₂ hEq
  simpa only [conditionOnWireSet_empty] using hBranch

/-- Exact cone decomposition across ANY separator wire cut `S`: every variable in the
    unconditioned root cone `wireCone ∅ C k` lies either in the residual cone `wireCone S C k`
    or in the input cone of at least one separator wire `idx ∈ S` (`idx < C.length`). -/
theorem fullWireCone_subset_residual_union_sep {α : Type*} [DecidableEq α]
    (S : Finset ℕ) (C : List (GenGate α)) (k : ℕ) :
    wireCone ∅ C k ⊆
      wireCone S C k ∪
        (S.filter (· < C.length)).biUnion (fun idx => wireCone ∅ C (C.length - 1 - idx)) := by
  induction C generalizing k with
  | nil => simp [wireCone]
  | cons g gs ih =>
    have liftTail :
        (S.filter (· < gs.length)).biUnion (fun idx => wireCone ∅ gs (gs.length - 1 - idx)) ⊆
        (S.filter (· < (g :: gs).length)).biUnion
          (fun idx => wireCone ∅ (g :: gs) ((g :: gs).length - 1 - idx)) := by
      intro x hx
      rw [Finset.mem_biUnion] at hx ⊢
      rcases hx with ⟨idx, hIdx, hx⟩
      rw [Finset.mem_filter] at hIdx
      refine ⟨idx, Finset.mem_filter.mpr ⟨hIdx.1, Nat.lt_succ_of_lt hIdx.2⟩, ?_⟩
      have hSub : (g :: gs).length - 1 - idx = (gs.length - 1 - idx) + 1 := by
        simp only [List.length_cons]
        omega
      rw [hSub, wireCone]
      exact hx
    cases k with
    | zero =>
      by_cases hMem : gs.length ∈ S
      · intro x hx
        apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        refine ⟨gs.length, Finset.mem_filter.mpr ⟨hMem, Nat.lt_succ_self gs.length⟩, ?_⟩
        have hSub : (g :: gs).length - 1 - gs.length = 0 := by simp
        simpa [hSub] using hx
      · cases g with
        | const _ => simp [wireCone]
        | var x => simp [wireCone, hMem]
        | not i =>
          intro x hx
          simp only [wireCone, Finset.notMem_empty, ↓reduceIte] at hx
          rcases Finset.mem_union.mp (ih i hx) with hRes | hSep
          · exact Finset.mem_union_left _ (by simpa [wireCone, hMem] using hRes)
          · exact Finset.mem_union_right _ (liftTail hSep)
        | and i j =>
          intro x hx
          simp only [wireCone, Finset.notMem_empty, ↓reduceIte, Finset.mem_union] at hx
          rcases hx with hxI | hxJ
          · rcases Finset.mem_union.mp (ih i hxI) with hRes | hSep
            · exact Finset.mem_union_left _ (by simp [wireCone, hMem, hRes])
            · exact Finset.mem_union_right _ (liftTail hSep)
          · rcases Finset.mem_union.mp (ih j hxJ) with hRes | hSep
            · exact Finset.mem_union_left _ (by simp [wireCone, hMem, hRes])
            · exact Finset.mem_union_right _ (liftTail hSep)
        | or i j =>
          intro x hx
          simp only [wireCone, Finset.notMem_empty, ↓reduceIte, Finset.mem_union] at hx
          rcases hx with hxI | hxJ
          · rcases Finset.mem_union.mp (ih i hxI) with hRes | hSep
            · exact Finset.mem_union_left _ (by simp [wireCone, hMem, hRes])
            · exact Finset.mem_union_right _ (liftTail hSep)
          · rcases Finset.mem_union.mp (ih j hxJ) with hRes | hSep
            · exact Finset.mem_union_left _ (by simp [wireCone, hMem, hRes])
            · exact Finset.mem_union_right _ (liftTail hSep)
    | succ m =>
      intro x hx
      simp only [wireCone] at hx ⊢
      rcases Finset.mem_union.mp (ih m hx) with hRes | hSep
      · exact Finset.mem_union_left _ hRes
      · exact Finset.mem_union_right _ (liftTail hSep)

end SeparatorConditioning

section SmallConeBlindness

/-- **Small-Cone Blindness Lemma:** Any Boolean function `f` depending only on a variable set
    `V` of size `≤ t` is completely blind on at least one pair `(y, x) ∈ Y × N` whenever
    `(Y, N)` has `t`-bit-fixing immunity. -/
theorem small_cone_blind_to_bitFixingImmune {α : Type*}
    {t : ℕ} {Y N : Finset (α → Bool)} (hImm : BitFixingImmune t Y N)
    (V : Finset α) (hV : V.card ≤ t)
    (f : (α → Bool) → Bool)
    (hSupp : ∀ ρ₁ ρ₂ : α → Bool, (∀ x ∈ V, ρ₁ x = ρ₂ x) → f ρ₁ = f ρ₂) :
    ∃ y ∈ Y, ∃ x ∈ N, f y = f x := by
  rcases bitFixingImmune_no_small_certificate hImm V hV (fun _ => false) with
    ⟨y, hy, x, hx, hAgree⟩
  refine ⟨y, hy, x, hx, ?_⟩
  apply hSupp y x
  intro a ha
  exact (hAgree a ha).1.trans (hAgree a ha).2.symm

/-- No function supported on `≤ t` variables separates a `t`-bit-fixing immune promise `(Y, N)`. -/
theorem small_cone_cannot_separate {α : Type*}
    {t : ℕ} {Y N : Finset (α → Bool)} (hImm : BitFixingImmune t Y N)
    (V : Finset α) (hV : V.card ≤ t)
    (f : (α → Bool) → Bool)
    (hSupp : ∀ ρ₁ ρ₂ : α → Bool, (∀ x ∈ V, ρ₁ x = ρ₂ x) → f ρ₁ = f ρ₂) :
    ¬ ((∀ y ∈ Y, f y = true) ∧ (∀ x ∈ N, f x = false)) := by
  intro ⟨hY, hN⟩
  rcases small_cone_blind_to_bitFixingImmune hImm V hV f hSupp with ⟨y, hy, x, hx, hEq⟩
  have hyT := hY y hy
  have hxF := hN x hx
  rw [hyT, hxF] at hEq
  cases hEq

/-- Every separating `GenDAG` `C` for a `t`-bit-fixing immune promise must have active unconditioned
    root cone `(wireCone ∅ C 0).card ≥ t + 1`. -/
theorem bitFixingImmune_fullWireCone_gt {α : Type*} [DecidableEq α]
    {t : ℕ} {Y N : Finset (α → Bool)} (hImm : BitFixingImmune t Y N)
    (C : List (GenGate α)) (hSep : SeparatesPromise C Y N) :
    t + 1 ≤ (wireCone ∅ C 0).card := by
  by_contra hNot
  have hLe : (wireCone ∅ C 0).card ≤ t := by omega
  apply small_cone_cannot_separate hImm (wireCone ∅ C 0) hLe (GenDAG.wireFn C 0)
  · intro ρ₁ ρ₂ hEq
    exact wireFn_eq_of_eqOn_fullWireCone C 0 ρ₁ ρ₂ hEq
  · exact hSep

/-- **All Valiant Branches Individually Blind:** If a wire separator `S` reduces the residual root
    cone `(residualCone S C).card ≤ t`, then for EVERY separator assignment `a : ℕ → Bool`, the
    conditioned circuit `conditionOnWireSet S a C` is blind and CANNOT separate `(Y, N)`. -/
theorem separator_branches_all_blind {α : Type*} [DecidableEq α]
    {t : ℕ} {Y N : Finset (α → Bool)} (hImm : BitFixingImmune t Y N)
    (S : Finset ℕ) (C : List (GenGate α))
    (hCone : (residualCone S C).card ≤ t) :
    ∀ a : ℕ → Bool, ¬ SeparatesPromise (conditionOnWireSet S a C) Y N := by
  intro a hSep
  apply small_cone_cannot_separate hImm (residualCone S C) hCone
    (GenDAG.wireFn (conditionOnWireSet S a C) 0)
  · intro ρ₁ ρ₂ hEq
    exact conditionOnWireSet_wireFn_eq_of_eqOn_wireCone S a C 0 ρ₁ ρ₂ hEq
  · exact hSep

/-- Instantiation on `secretShareLift`: for any `t`-bit secret-sharing lift of a disjoint nonempty
    promise `(Y₀, N₀)`, every conditioned Valiant branch with `residualCone ≤ t` is 100% blind. -/
theorem secretShare_small_cone_all_blind
    {t B : ℕ} (Y₀ N₀ : Finset (Fin B → Bool))
    (hY : Y₀.Nonempty) (hN : N₀.Nonempty)
    (S : Finset ℕ) (C : List (GenGate (Fin (t + 1) × Fin B)))
    (hCone : (residualCone S C).card ≤ t) :
    ∀ a : ℕ → Bool,
      ¬ SeparatesPromise (conditionOnWireSet S a C)
          (secretShareLift t B Y₀) (secretShareLift t B N₀) :=
  separator_branches_all_blind (secretShareLift_bitFixingImmune hY hN) S C hCone

end SmallConeBlindness

section ValiantSeparatorStarvation

/-- The Boolean assignment vector carried across separator wires `S` on input `ρ`. -/
def sepFiberAssign {α : Type*} (S : Finset ℕ) (C : List (GenGate α)) (ρ : α → Bool) :
    {i // i ∈ S} → Bool :=
  fun i => actualWireAssign C ρ i.1

/-- Canonical extension of a separator assignment `s : S → Bool` to `ℕ → Bool`. -/
def extendSepAssign (S : Finset ℕ) (s : {i // i ∈ S} → Bool) : ℕ → Bool :=
  fun i => if h : i ∈ S then s ⟨i, h⟩ else false

lemma conditionOnWireSet_congr {α : Type*} (S : Finset ℕ) (a b : ℕ → Bool)
    (C : List (GenGate α)) (hEq : ∀ idx < C.length, idx ∈ S → a idx = b idx) :
    conditionOnWireSet S a C = conditionOnWireSet S b C := by
  induction C with
  | nil => rfl
  | cons g gs ih =>
    have hTail : conditionOnWireSet S a gs = conditionOnWireSet S b gs :=
      ih (fun idx hLt hMem => hEq idx (Nat.lt_succ_of_lt hLt) hMem)
    by_cases hMem : gs.length ∈ S
    · have hHead := hEq gs.length (Nat.lt_succ_self gs.length) hMem
      simp [conditionOnWireSet, hMem, hHead, hTail]
    · simp [conditionOnWireSet, hMem, hTail]

theorem conditionOnWireSet_eq_extendSep {α : Type*} (S : Finset ℕ) (C : List (GenGate α))
    (ρ : α → Bool) :
    conditionOnWireSet S (actualWireAssign C ρ) C =
      conditionOnWireSet S (extendSepAssign S (sepFiberAssign S C ρ)) C := by
  apply conditionOnWireSet_congr
  intro idx _ hMem
  simp [extendSepAssign, sepFiberAssign, hMem]

theorem separator_eval_via_branches {α : Type*} (S : Finset ℕ) (C : List (GenGate α))
    (ρ : α → Bool) :
    GenDAG.wireFn C 0 ρ =
      GenDAG.wireFn (conditionOnWireSet S (extendSepAssign S (sepFiberAssign S C ρ)) C) 0 ρ := by
  rw [← conditionOnWireSet_eq_extendSep, conditionOnWireSet_wireFn]

/-- **Valiant Separator Starvation Lower Bound (General Cone Form):**
    Every separating `GenDAG` `C` for a `t`-bit-fixing immune promise `(Y, N)` satisfies
    `t + 1 ≤ (residualCone S C).card + |⋃_{idx ∈ S, idx < |C|} wireCone ∅ C (|C|-1-idx)|`. -/
theorem valiant_separator_starvation_lower_bound {α : Type*} [DecidableEq α]
    {t : ℕ} {Y N : Finset (α → Bool)} (hImm : BitFixingImmune t Y N)
    (S : Finset ℕ) (C : List (GenGate α)) (hSep : SeparatesPromise C Y N) :
    t + 1 ≤ (residualCone S C).card +
      ((S.filter (· < C.length)).biUnion (fun idx => wireCone ∅ C (C.length - 1 - idx))).card := by
  have hCone := bitFixingImmune_fullWireCone_gt hImm C hSep
  have hSub := fullWireCone_subset_residual_union_sep S C 0
  have hCard := Finset.card_le_card hSub
  have hUnion := Finset.card_union_le (residualCone S C)
    ((S.filter (· < C.length)).biUnion (fun idx => wireCone ∅ C (C.length - 1 - idx)))
  exact hCone.trans (hCard.trans hUnion)

/-- **Valiant Separator Degree Lower Bound:**
    If each separator wire `idx ∈ S` (`idx < C.length`) touches at most `d_sep` input coords,
    then ANY separating `GenDAG` `C` satisfies `t + 1 ≤ (residualCone S C).card + S.card * d_sep`. -/
theorem valiant_separator_degree_lower_bound {α : Type*} [DecidableEq α]
    {t d_sep : ℕ} {Y N : Finset (α → Bool)} (hImm : BitFixingImmune t Y N)
    (S : Finset ℕ) (C : List (GenGate α)) (hSep : SeparatesPromise C Y N)
    (hDeg : ∀ idx ∈ S, idx < C.length → (wireCone ∅ C (C.length - 1 - idx)).card ≤ d_sep) :
    t + 1 ≤ (residualCone S C).card + S.card * d_sep := by
  have hStarv := valiant_separator_starvation_lower_bound hImm S C hSep
  have hBi :
      ((S.filter (· < C.length)).biUnion (fun idx => wireCone ∅ C (C.length - 1 - idx))).card ≤
        S.card * d_sep := by
    calc
      ((S.filter (· < C.length)).biUnion (fun idx => wireCone ∅ C (C.length - 1 - idx))).card
          ≤ ∑ idx ∈ S.filter (· < C.length), (wireCone ∅ C (C.length - 1 - idx)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _idx ∈ S.filter (· < C.length), d_sep := by
            apply Finset.sum_le_sum
            intro idx hIdx
            rw [Finset.mem_filter] at hIdx
            exact hDeg idx hIdx.1 hIdx.2
      _ = (S.filter (· < C.length)).card * d_sep := Finset.sum_const_nat (fun _ _ => rfl)
      _ ≤ S.card * d_sep := Nat.mul_le_mul_right d_sep (Finset.card_filter_le S (· < C.length))
  exact hStarv.trans (Nat.add_le_add_left hBi _)

/-- **Global Fiber Immunity Obstruction:**
    When a separator `S` partitions `(Y, N)` into at most `2 ^ S.card` fibers `Y_s, N_s` indexed by
    `s : S → Bool`, EVERY separating `GenDAG` `C` forces EVERY single fiber `(Y_s, N_s)` to FAIL
    `(residualCone S C).card`-bit-fixing immunity! -/
theorem separator_fiber_immunity_obstruction {α : Type*} [DecidableEq α]
    (S : Finset ℕ) (C : List (GenGate α)) (Y N : Finset (α → Bool))
    (hSep : SeparatesPromise C Y N) :
    ∀ s : {i // i ∈ S} → Bool,
      ¬ BitFixingImmune (residualCone S C).card
          (Y.filter (fun ρ => sepFiberAssign S C ρ = s))
          (N.filter (fun ρ => sepFiberAssign S C ρ = s)) := by
  intro s hImmFiber
  let Ys := Y.filter (fun ρ => sepFiberAssign S C ρ = s)
  let Ns := N.filter (fun ρ => sepFiberAssign S C ρ = s)
  let a := extendSepAssign S s
  have hSepBranch : SeparatesPromise (conditionOnWireSet S a C) Ys Ns := by
    refine ⟨?_, ?_⟩
    · intro ρ hρ
      rw [Finset.mem_filter] at hρ
      have hEval : GenDAG.wireFn (conditionOnWireSet S a C) 0 ρ = GenDAG.wireFn C 0 ρ := by
        dsimp [a]
        rw [← hρ.2, ← separator_eval_via_branches S C ρ]
      rw [hEval]
      exact hSep.1 ρ hρ.1
    · intro ρ hρ
      rw [Finset.mem_filter] at hρ
      have hEval : GenDAG.wireFn (conditionOnWireSet S a C) 0 ρ = GenDAG.wireFn C 0 ρ := by
        dsimp [a]
        rw [← hρ.2, ← separator_eval_via_branches S C ρ]
      rw [hEval]
      exact hSep.2 ρ hρ.1
  exact separator_branches_all_blind hImmFiber S C (le_refl _) a hSepBranch

/-- Counting ceiling on distinct separator fibers (`Fintype.card ({i // i ∈ S} → Bool)`):
    bridges separator fiber partitioning with `bipartitionF2Rank_le_two_pow_sheafBorder` in
    `SuperlinearDischarge.lean`. -/
theorem separator_fiber_card_eq_two_pow (S : Finset ℕ) :
    Fintype.card ({i // i ∈ S} → Bool) = 2 ^ S.card := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

end ValiantSeparatorStarvation

end PVsNpLab
