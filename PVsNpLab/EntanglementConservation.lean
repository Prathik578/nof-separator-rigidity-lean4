import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import PVsNpLab.AntiShortcutBlockElimination

/-!
# Conservation of Complexity: Tree-Unrolling vs. Shared-Wire & Bipolar Entanglement

Builds directly on `PVsNpLab.AntiShortcutBlockElimination`, `PVsNpLab.SymmetryCircuitObstruction`,
and `PVsNpLab.AsymmetricSymmetrization` (`23/23` active modules):

## 1. Exact `GenDAG`-to-`GenFormula` Tree Unrolling (`DAGToFormulaUnrolling`)
- `dagToFormulaList`, `rootFormula`, `dagToFormulaList_eval`, `rootFormula_eval`: exact semantic
  embedding preserving unrestricted `{AND, OR, NOT}` circuit evaluation for every `ρ : α → Bool`.

## 2. Fanout-Sharing Conservation Theorem (`SharingUnrollingConservation`)
- Proves exact wire-demand conservation across arbitrary fanout `F`:
  - `zero_sharing_formula_gateSize_le`: any DAG with `GenDAG.sharedWireCount C = 0`
    unrolls with **zero duplication** (`(rootFormula C).gateSize ≤ C.length`).
  - `bounded_sharing_formula_gateSize_le`: if every wire has fanout `≤ F` (`1 ≤ F`),
    `(rootFormula C).gateSize ≤ C.length * F ^ (GenDAG.sharedWireCount C)`.
  - `unconditional_sharing_formula_gateSize_le`: without any fanout assumption,
    `(rootFormula C).gateSize ≤ C.length * (2 * C.length + 1) ^ (GenDAG.sharedWireCount C)`.

## 3. Pareto Trade-Off: Raw Gates vs. Entanglement (`ParetoConservationLaw`)
- `low_sharing_forces_large_dag` & `gate_or_entanglement_lower_bound`: for any promise `(Y, N)`
  requiring formula size `> T_formula`, ANY unrestricted separating `GenDAG` satisfies BOTH
  formula-unrolling conservation AND `weighted_block_ge_lower_bound`:
  either `GenDAG.sharedWireCount C ≥ B + 1` (high shared-wire entanglement) OR
  `T_formula < C.length * (2 * C.length + 1) ^ B` (tree-duplication blowup, e.g. `T_formula < C.length`
  at `B = 0`).
-/

namespace PVsNpLab

section DAGToFormulaUnrolling

/-- Formula-size predicate matching `ComputesInSize` for unrolled `GenFormula` trees. -/
def SeparatesFormula {α : Type*} (F : GenFormula α) (Y N : Finset (α → Bool)) : Prop :=
  (∀ ρ ∈ Y, F.eval ρ = true) ∧ (∀ ρ ∈ N, F.eval ρ = false)

/-- Bottom-up unrolling of a shared `{AND, OR, NOT}` `GenDAG` into a list of `GenFormula` trees. -/
def dagToFormulaList {α : Type*} : List (GenGate α) → List (GenFormula α)
  | [] => []
  | g :: gs =>
    let prev := dagToFormulaList gs
    let out : GenFormula α := match g with
      | .const b => .const b
      | .var x => .var x
      | .not i => .not (prev.getD i (.const false))
      | .and i j => .and (prev.getD i (.const false)) (prev.getD j (.const false))
      | .or i j => .or (prev.getD i (.const false)) (prev.getD j (.const false))
    out :: prev

/-- The root `GenFormula` unrolled from wire `0` of `C`. -/
def rootFormula {α : Type*} (C : List (GenGate α)) : GenFormula α :=
  (dagToFormulaList C).getD 0 (.const false)

@[simp]
theorem dagToFormulaList_length {α : Type*} (C : List (GenGate α)) :
    (dagToFormulaList C).length = C.length := by
  induction C with
  | nil => rfl
  | cons g gs ih => simp [dagToFormulaList, ih]

theorem dagToFormulaList_eval {α : Type*} (ρ : α → Bool) (C : List (GenGate α)) :
    (dagToFormulaList C).map (GenFormula.eval ρ) = GenDAG.evalPrefix ρ C := by
  induction C with
  | nil => rfl
  | cons g gs ih =>
    have hGet : ∀ i : ℕ,
        ((dagToFormulaList gs).getD i (.const false)).eval ρ =
          (GenDAG.evalPrefix ρ gs).getD i false := by
      intro i
      by_cases hi : i < (dagToFormulaList gs).length
      · have hi2 : i < (GenDAG.evalPrefix ρ gs).length := by
          rw [← ih, List.length_map]
          exact hi
        simp only [List.getD, List.getElem?_eq_getElem hi,
          List.getElem?_eq_getElem hi2, Option.getD_some]
        have := congrArg (fun l => l[i]?) ih
        simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
          List.getElem?_eq_getElem hi2, Option.map_some, Option.some.injEq] at this
        exact this
      · have hi2 : (GenDAG.evalPrefix ρ gs).length ≤ i := by
          rw [← ih, List.length_map]
          exact Nat.le_of_not_lt hi
        have hi1 : (dagToFormulaList gs).length ≤ i := Nat.le_of_not_lt hi
        simp [List.getD, List.getElem?_eq_none hi1, List.getElem?_eq_none hi2, GenFormula.eval]
    cases g with
    | const b => simp [dagToFormulaList, GenDAG.evalPrefix, GenFormula.eval, ih]
    | var x => simp [dagToFormulaList, GenDAG.evalPrefix, GenFormula.eval, ih]
    | not i =>
      simp only [dagToFormulaList, GenDAG.evalPrefix, List.map_cons, GenFormula.eval, List.cons.injEq]
      exact ⟨congrArg (fun b => !b) (hGet i), ih⟩
    | and i j =>
      simp only [dagToFormulaList, GenDAG.evalPrefix, List.map_cons, GenFormula.eval, List.cons.injEq]
      exact ⟨by rw [hGet i, hGet j], ih⟩
    | or i j =>
      simp only [dagToFormulaList, GenDAG.evalPrefix, List.map_cons, GenFormula.eval, List.cons.injEq]
      exact ⟨by rw [hGet i, hGet j], ih⟩

theorem rootFormula_eval {α : Type*} (C : List (GenGate α)) (ρ : α → Bool) :
    (rootFormula C).eval ρ = GenDAG.wireFn C 0 ρ := by
  unfold rootFormula GenDAG.wireFn
  have hMap := dagToFormulaList_eval ρ C
  cases hL : dagToFormulaList C with
  | nil =>
    have h0 : GenDAG.evalPrefix ρ C = [] := by rw [← hMap, hL]; rfl
    simp [h0, GenFormula.eval]
  | cons f fs =>
    have h0 : GenDAG.evalPrefix ρ C = f.eval ρ :: fs.map (GenFormula.eval ρ) := by
      rw [← hMap, hL]; rfl
    simp [h0]

theorem separatesFormula_rootFormula {α : Type*} {C : List (GenGate α)}
    {Y N : Finset (α → Bool)} (hSep : SeparatesPromise C Y N) :
    SeparatesFormula (rootFormula C) Y N :=
  ⟨fun ρ hρ => by rw [rootFormula_eval]; exact hSep.1 ρ hρ,
   fun ρ hρ => by rw [rootFormula_eval]; exact hSep.2 ρ hρ⟩

end DAGToFormulaUnrolling

section SharingUnrollingConservation

private def slotAdd {α : Type*} (g : GenGate α) (len idx : ℕ) : ℕ :=
  match g with
  | .not i => if i < len && len - 1 - i == idx then 1 else 0
  | .and i j =>
    (if i < len && len - 1 - i == idx then 1 else 0) +
    (if j < len && len - 1 - j == idx then 1 else 0)
  | .or i j =>
    (if i < len && len - 1 - i == idx then 1 else 0) +
    (if j < len && len - 1 - j == idx then 1 else 0)
  | _ => 0

private lemma slotAdd_le_two {α : Type*} (g : GenGate α) (len idx : ℕ) :
    slotAdd g len idx ≤ 2 := by
  cases g <;> simp [slotAdd] <;> split_ifs <;> omega

private lemma slotAdd_eq_zero_of_ge {α : Type*} (g : GenGate α) {len idx : ℕ}
    (hGe : len ≤ idx) : slotAdd g len idx = 0 := by
  have hb : ∀ k : ℕ, (k < len && len - 1 - k == idx) = false := by
    intro k
    by_cases hk : k < len
    · have hLt : len - 1 - k < idx := by omega
      simp [hk, Nat.ne_of_lt hLt]
    · simp [hk]
  cases g <;> simp [slotAdd, hb]

private lemma gateFanoutCount_cons {α : Type*} (g : GenGate α) (gs : List (GenGate α)) (idx : ℕ) :
    gateFanoutCount (g :: gs) idx = slotAdd g gs.length idx + gateFanoutCount gs idx := by
  cases g <;> rfl

private lemma gateFanoutCount_eq_zero_of_ge {α : Type*} (C : List (GenGate α)) {idx : ℕ}
    (hGe : C.length ≤ idx) : gateFanoutCount C idx = 0 := by
  induction C with
  | nil => rfl
  | cons g gs ih =>
    rw [gateFanoutCount_cons]
    have hGe1 : gs.length ≤ idx := by simp at hGe; omega
    rw [slotAdd_eq_zero_of_ge g hGe1, ih hGe1]

/-- Total fanout slots referencing any fixed wire `idx` never exceeds `2 * C.length`. -/
theorem gateFanoutCount_le_two_mul_length {α : Type*} (C : List (GenGate α)) (idx : ℕ) :
    gateFanoutCount C idx ≤ 2 * C.length := by
  induction C with
  | nil => rfl
  | cons g gs ih =>
    rw [gateFanoutCount_cons]
    have hS := slotAdd_le_two g gs.length idx
    simp only [List.length_cons]
    omega

private lemma gateFanoutCount_mono_suffix {α : Type*} (gs C : List (GenGate α)) (hSuf : gs <:+ C)
    (idx : ℕ) : gateFanoutCount gs idx ≤ gateFanoutCount C idx := by
  rcases hSuf with ⟨pref, rfl⟩
  induction pref with
  | nil => simp
  | cons p ps ih =>
    rw [List.cons_append, gateFanoutCount_cons]
    omega

private def formulaSizeAt {α : Type*} (C : List (GenGate α)) (idx : ℕ) : ℕ :=
  if idx < C.length then
    ((dagToFormulaList C).getD (C.length - 1 - idx) (.const false)).gateSize
  else 0

private lemma formulaSizeAt_head {α : Type*} (g : GenGate α) (gs : List (GenGate α)) :
    formulaSizeAt (g :: gs) gs.length =
      ((dagToFormulaList (g :: gs)).getD 0 (.const false)).gateSize := by
  simp [formulaSizeAt]

private lemma formulaSizeAt_tail {α : Type*} (g : GenGate α) (gs : List (GenGate α))
    {idx : ℕ} (hLt : idx < gs.length) :
    formulaSizeAt (g :: gs) idx = formulaSizeAt gs idx := by
  have hLt1 : idx < (g :: gs).length := by simp; omega
  have hSub : (g :: gs).length - 1 - idx = (gs.length - 1 - idx) + 1 := by
    simp; omega
  simp only [formulaSizeAt, hLt1, hLt, ↓reduceIte, hSub, dagToFormulaList, List.getD_cons_succ]

private lemma formulaSizeAt_getD {α : Type*} (gs : List (GenGate α)) (i : ℕ) :
    ((dagToFormulaList gs).getD i (.const false)).gateSize =
      if i < gs.length then formulaSizeAt gs (gs.length - 1 - i) else 0 := by
  by_cases hi : i < gs.length
  · have hIdxLt : gs.length - 1 - i < gs.length := by omega
    have hRev : gs.length - 1 - (gs.length - 1 - i) = i := by omega
    simp [formulaSizeAt, hi, hIdxLt, hRev]
  · have hiLen : (dagToFormulaList gs).length ≤ i := by
      rw [dagToFormulaList_length]; exact Nat.le_of_not_lt hi
    simp [hi, List.getD, hiLen, GenFormula.gateSize]

private def demStep {α : Type*} (g : GenGate α) (len : ℕ) (dem : ℕ → ℕ) : ℕ → ℕ :=
  fun idx => dem idx + slotAdd g len idx * dem len

private lemma sum_dem_step {α : Type*} (g : GenGate α) (gs : List (GenGate α)) (dem : ℕ → ℕ) :
    ∑ idx ∈ Finset.range (g :: gs).length, dem idx * formulaSizeAt (g :: gs) idx ≤
      dem gs.length + ∑ idx ∈ Finset.range gs.length, demStep g gs.length dem idx * formulaSizeAt gs idx := by
  rw [List.length_cons, Finset.sum_range_succ, formulaSizeAt_head]
  have hTailSum :
      ∑ idx ∈ Finset.range gs.length, dem idx * formulaSizeAt (g :: gs) idx =
        ∑ idx ∈ Finset.range gs.length, dem idx * formulaSizeAt gs idx := by
    refine Finset.sum_congr rfl ?_
    intro idx hIdx
    rw [formulaSizeAt_tail g gs (Finset.mem_range.mp hIdx)]
  rw [hTailSum]
  have hSlotDist :
      ∀ (i : ℕ), (if i < gs.length then formulaSizeAt gs (gs.length - 1 - i) else 0) =
        ∑ idx ∈ Finset.range gs.length,
          (if i < gs.length && gs.length - 1 - i == idx then 1 else 0) * formulaSizeAt gs idx := by
    intro i
    by_cases hi : i < gs.length
    · have hMem : gs.length - 1 - i ∈ Finset.range gs.length := Finset.mem_range.mpr (by omega)
      have hEq :
          (∑ idx ∈ Finset.range gs.length,
            (if i < gs.length && gs.length - 1 - i == idx then 1 else 0) * formulaSizeAt gs idx) =
            formulaSizeAt gs (gs.length - 1 - i) := by
        rw [Finset.sum_eq_single (gs.length - 1 - i)]
        · simp [hi]
        · intro idx _ hNe
          simp [hi, beq_iff_eq, Ne.symm hNe]
        · intro hNot; exact absurd hMem hNot
      rw [if_pos hi, hEq]
    · rw [if_neg hi]
      refine (Finset.sum_eq_zero ?_).symm
      intro idx _
      simp [hi]
  have hHead :
      ((dagToFormulaList (g :: gs)).getD 0 (.const false)).gateSize ≤
        1 + ∑ idx ∈ Finset.range gs.length, slotAdd g gs.length idx * formulaSizeAt gs idx := by
    cases g with
    | const b => simp [dagToFormulaList, GenFormula.gateSize]
    | var x => simp [dagToFormulaList, GenFormula.gateSize]
    | not i =>
      simp only [dagToFormulaList, List.getD_cons_zero, GenFormula.gateSize, slotAdd]
      rw [formulaSizeAt_getD, hSlotDist i]
      omega
    | and i j =>
      simp only [dagToFormulaList, List.getD_cons_zero, GenFormula.gateSize, slotAdd]
      rw [formulaSizeAt_getD gs i, formulaSizeAt_getD gs j, hSlotDist i, hSlotDist j]
      have hSumAdd :
          ∑ idx ∈ Finset.range gs.length,
            ((if i < gs.length && gs.length - 1 - i == idx then 1 else 0) +
             (if j < gs.length && gs.length - 1 - j == idx then 1 else 0)) * formulaSizeAt gs idx =
          (∑ idx ∈ Finset.range gs.length,
            (if i < gs.length && gs.length - 1 - i == idx then 1 else 0) * formulaSizeAt gs idx) +
          (∑ idx ∈ Finset.range gs.length,
            (if j < gs.length && gs.length - 1 - j == idx then 1 else 0) * formulaSizeAt gs idx) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro idx _
        ring
      rw [hSumAdd]
      omega
    | or i j =>
      simp only [dagToFormulaList, List.getD_cons_zero, GenFormula.gateSize, slotAdd]
      rw [formulaSizeAt_getD gs i, formulaSizeAt_getD gs j, hSlotDist i, hSlotDist j]
      have hSumAdd :
          ∑ idx ∈ Finset.range gs.length,
            ((if i < gs.length && gs.length - 1 - i == idx then 1 else 0) +
             (if j < gs.length && gs.length - 1 - j == idx then 1 else 0)) * formulaSizeAt gs idx =
          (∑ idx ∈ Finset.range gs.length,
            (if i < gs.length && gs.length - 1 - i == idx then 1 else 0) * formulaSizeAt gs idx) +
          (∑ idx ∈ Finset.range gs.length,
            (if j < gs.length && gs.length - 1 - j == idx then 1 else 0) * formulaSizeAt gs idx) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro idx _
        ring
      rw [hSumAdd]
      omega
  have hRHS :
      ∑ idx ∈ Finset.range gs.length, demStep g gs.length dem idx * formulaSizeAt gs idx =
        (∑ idx ∈ Finset.range gs.length, dem idx * formulaSizeAt gs idx) +
        dem gs.length * ∑ idx ∈ Finset.range gs.length, slotAdd g gs.length idx * formulaSizeAt gs idx := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro idx _
    dsimp [demStep]
    ring
  rw [hRHS]
  have hMul := Nat.mul_le_mul_left (dem gs.length) hHead
  have hMulRing :
      dem gs.length * (1 + ∑ idx ∈ Finset.range gs.length, slotAdd g gs.length idx * formulaSizeAt gs idx) =
        dem gs.length + dem gs.length * ∑ idx ∈ Finset.range gs.length, slotAdd g gs.length idx * formulaSizeAt gs idx := by
    ring
  omega

private def shAbove {α : Type*} (C : List (GenGate α)) (k : ℕ) : ℕ :=
  ((Finset.range C.length).filter (fun s => k ≤ s ∧ 2 ≤ gateFanoutCount C s)).card

private lemma shAbove_le_shared {α : Type*} (C : List (GenGate α)) (k : ℕ) :
    shAbove C k ≤ GenDAG.sharedWireCount C := by
  unfold shAbove GenDAG.sharedWireCount
  refine Finset.card_le_card ?_
  intro s hs
  simp only [Finset.mem_filter] at hs ⊢
  exact ⟨hs.1, hs.2.2⟩

private lemma shAbove_anti {α : Type*} (C : List (GenGate α)) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    shAbove C k₂ ≤ shAbove C k₁ := by
  unfold shAbove
  refine Finset.card_le_card ?_
  intro s hs
  simp only [Finset.mem_filter] at hs ⊢
  exact ⟨hs.1, le_trans h hs.2.1, hs.2.2⟩

private lemma gateFanoutCount_top {α : Type*} :
    ∀ C : List (GenGate α), gateFanoutCount C (C.length - 1) = 0
  | [] => rfl
  | g :: gs => by
    simp only [List.length_cons, Nat.add_sub_cancel]
    rw [gateFanoutCount_cons, slotAdd_eq_zero_of_ge g (le_refl _),
      gateFanoutCount_eq_zero_of_ge gs (le_refl _)]

private lemma shAbove_step_shared {α : Type*} (C : List (GenGate α)) {u : ℕ}
    (hu : u < C.length) (hSh : 2 ≤ gateFanoutCount C u) :
    shAbove C (u + 1) + 1 ≤ shAbove C u := by
  unfold shAbove
  let A := (Finset.range C.length).filter (fun s => u + 1 ≤ s ∧ 2 ≤ gateFanoutCount C s)
  have huNotA : u ∉ A := by
    simp [A]
  have hSub :
      insert u A ⊆ (Finset.range C.length).filter (fun s => u ≤ s ∧ 2 ≤ gateFanoutCount C s) := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hsA
    · simp [hu, hSh]
    · simp only [A, Finset.mem_filter] at hsA
      simp only [Finset.mem_filter]
      exact ⟨hsA.1, by omega, hsA.2.2⟩
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_insert_of_notMem huNotA] at hCard
  exact hCard

private lemma suffix_demand_sum_bound {α : Type*} (C : List (GenGate α)) (F : ℕ) (hFpos : 1 ≤ F)
    (hF : ∀ idx < C.length, gateFanoutCount C idx ≤ F) :
    ∀ gs : List (GenGate α), gs <:+ C → ∀ dem : ℕ → ℕ,
      (∀ idx < gs.length,
        dem idx ≤ (gateFanoutCount C idx - gateFanoutCount gs idx +
          (if idx = C.length - 1 then 1 else 0)) * F ^ shAbove C (idx + 1)) →
      ∑ idx ∈ Finset.range gs.length, dem idx * formulaSizeAt gs idx ≤
        gs.length * F ^ GenDAG.sharedWireCount C
  | [], _, dem, _ => by simp
  | g :: gs, hSuf, dem, hInv => by
    have hSufGs : gs <:+ C := (List.suffix_cons g gs).trans hSuf
    have hLenLe : gs.length < C.length := by
      have := hSuf.length_le
      simp only [List.length_cons] at this
      omega
    have hStepS := sum_dem_step g gs dem
    -- Bound dem gs.length using hInv at idx = gs.length
    have hInvHead := hInv gs.length (by simp)
    have hSelfZero : gateFanoutCount (g :: gs) gs.length = 0 := by
      rw [gateFanoutCount_cons, slotAdd_eq_zero_of_ge g (le_refl _),
        gateFanoutCount_eq_zero_of_ge gs (le_refl _)]
    have hDemHead : dem gs.length ≤ F ^ shAbove C gs.length := by
      rw [hSelfZero, Nat.sub_zero] at hInvHead
      by_cases hTop : gs.length = C.length - 1
      · have hFanTop : gateFanoutCount C gs.length = 0 := by
          rw [hTop]; exact gateFanoutCount_top C
        rw [hFanTop] at hInvHead
        simp only [hTop, ↓reduceIte, zero_add, one_mul] at hInvHead
        rw [hTop]
        exact hInvHead.trans (Nat.pow_le_pow_right hFpos (shAbove_anti C (Nat.le_succ (C.length - 1))))
      · have hNotShTop : gateFanoutCount C gs.length ≤ F := hF gs.length hLenLe
        simp only [hTop, ↓reduceIte, add_zero] at hInvHead
        by_cases hBig : 2 ≤ gateFanoutCount C gs.length
        · have hShInc := shAbove_step_shared C hLenLe hBig
          calc
            dem gs.length ≤ gateFanoutCount C gs.length * F ^ shAbove C (gs.length + 1) := hInvHead
            _ ≤ F * F ^ shAbove C (gs.length + 1) := Nat.mul_le_mul_right _ hNotShTop
            _ = F ^ (shAbove C (gs.length + 1) + 1) := by rw [← Nat.pow_succ']
            _ ≤ F ^ shAbove C gs.length := Nat.pow_le_pow_right hFpos hShInc
        · have hLeOne : gateFanoutCount C gs.length ≤ 1 := by omega
          calc
            dem gs.length ≤ gateFanoutCount C gs.length * F ^ shAbove C (gs.length + 1) := hInvHead
            _ ≤ 1 * F ^ shAbove C (gs.length + 1) := Nat.mul_le_mul_right _ hLeOne
            _ = F ^ shAbove C (gs.length + 1) := by ring
            _ ≤ F ^ shAbove C gs.length := Nat.pow_le_pow_right hFpos (shAbove_anti C (by omega))
    -- Prove hInv for demStep on gs
    have hInvTail :
        ∀ idx < gs.length,
          demStep g gs.length dem idx ≤
            (gateFanoutCount C idx - gateFanoutCount gs idx +
              (if idx = C.length - 1 then 1 else 0)) * F ^ shAbove C (idx + 1) := by
      intro idx hIdx
      dsimp [demStep]
      have hOld := hInv idx (by simp; omega)
      have hIdx1 : idx + 1 ≤ gs.length := hIdx
      have hDemHeadCap : dem gs.length ≤ F ^ shAbove C (idx + 1) :=
        hDemHead.trans (Nat.pow_le_pow_right hFpos (shAbove_anti C hIdx1))
      have hSufGgs : gateFanoutCount (g :: gs) idx ≤ gateFanoutCount C idx :=
        gateFanoutCount_mono_suffix (g :: gs) C hSuf idx
      have hFanCons : gateFanoutCount (g :: gs) idx = slotAdd g gs.length idx + gateFanoutCount gs idx :=
        gateFanoutCount_cons g gs idx
      have hAdd :
          gateFanoutCount C idx - gateFanoutCount gs idx + (if idx = C.length - 1 then 1 else 0) =
            (gateFanoutCount C idx - gateFanoutCount (g :: gs) idx + (if idx = C.length - 1 then 1 else 0)) +
              slotAdd g gs.length idx := by
        omega
      calc
        dem idx + slotAdd g gs.length idx * dem gs.length
            ≤ (gateFanoutCount C idx - gateFanoutCount (g :: gs) idx +
                (if idx = C.length - 1 then 1 else 0)) * F ^ shAbove C (idx + 1) +
              slotAdd g gs.length idx * F ^ shAbove C (idx + 1) :=
                Nat.add_le_add hOld (Nat.mul_le_mul_left _ hDemHeadCap)
        _ = ((gateFanoutCount C idx - gateFanoutCount (g :: gs) idx +
                (if idx = C.length - 1 then 1 else 0)) + slotAdd g gs.length idx) * F ^ shAbove C (idx + 1) := by
              ring
        _ = (gateFanoutCount C idx - gateFanoutCount gs idx +
              (if idx = C.length - 1 then 1 else 0)) * F ^ shAbove C (idx + 1) := by
              rw [hAdd]
    have hIH := suffix_demand_sum_bound C F hFpos hF gs hSufGs (demStep g gs.length dem) hInvTail
    have hDemHeadTotal : dem gs.length ≤ F ^ GenDAG.sharedWireCount C :=
      hDemHead.trans (Nat.pow_le_pow_right hFpos (shAbove_le_shared C gs.length))
    calc
      ∑ idx ∈ Finset.range (g :: gs).length, dem idx * formulaSizeAt (g :: gs) idx
          ≤ dem gs.length + gs.length * F ^ GenDAG.sharedWireCount C := hStepS.trans (Nat.add_le_add_left hIH _)
      _ ≤ F ^ GenDAG.sharedWireCount C + gs.length * F ^ GenDAG.sharedWireCount C :=
            Nat.add_le_add_right hDemHeadTotal _
      _ = (g :: gs).length * F ^ GenDAG.sharedWireCount C := by simp; ring

/-- **Fanout-Sharing Tree-Unrolling Conservation (`B`-Shared DAGs):**
    If every wire in `C` has downstream fanout at most `F` (`1 ≤ F`), then unrolling `C` into a
    `GenFormula` tree increases gate size by at most `F ^ (GenDAG.sharedWireCount C)`. -/
theorem bounded_sharing_formula_gateSize_le {α : Type*} (C : List (GenGate α)) (F : ℕ)
    (hFpos : 1 ≤ F) (hF : ∀ idx < C.length, gateFanoutCount C idx ≤ F) :
    (rootFormula C).gateSize ≤ C.length * F ^ (GenDAG.sharedWireCount C) := by
  cases C with
  | nil => simp [rootFormula, dagToFormulaList, GenFormula.gateSize]
  | cons g gs =>
    have hCne : 0 < (g :: gs).length := by simp
    let dem0 : ℕ → ℕ := fun idx => if idx = (g :: gs).length - 1 then 1 else 0
    have hInv0 : ∀ idx < (g :: gs).length,
        dem0 idx ≤ (gateFanoutCount (g :: gs) idx - gateFanoutCount (g :: gs) idx +
          (if idx = (g :: gs).length - 1 then 1 else 0)) * F ^ shAbove (g :: gs) (idx + 1) := by
      intro idx _
      by_cases hTop : idx = (g :: gs).length - 1
      · simp only [dem0, hTop, ↓reduceIte, Nat.sub_self, zero_add, one_mul]
        exact Nat.one_le_pow _ _ hFpos
      · have hNeGs : idx ≠ gs.length := by
          simp only [List.length_cons, Nat.add_sub_cancel] at hTop
          exact hTop
        simp [dem0, hNeGs]
    have hSumBound :=
      suffix_demand_sum_bound (g :: gs) F hFpos hF (g :: gs) (List.suffix_rfl) dem0 hInv0
    have hMem : (g :: gs).length - 1 ∈ Finset.range (g :: gs).length :=
      Finset.mem_range.mpr (by omega)
    have hRootInSum :
        (rootFormula (g :: gs)).gateSize ≤
          ∑ idx ∈ Finset.range (g :: gs).length, dem0 idx * formulaSizeAt (g :: gs) idx := by
      have hTermEq :
          dem0 ((g :: gs).length - 1) * formulaSizeAt (g :: gs) ((g :: gs).length - 1) =
            (rootFormula (g :: gs)).gateSize := by
        simp [dem0, formulaSizeAt, rootFormula]
      rw [← hTermEq]
      exact Finset.single_le_sum
        (f := fun idx => dem0 idx * formulaSizeAt (g :: gs) idx)
        (fun _ _ => Nat.zero_le _) hMem
    exact hRootInSum.trans hSumBound

/-- **Zero-Sharing Conservation (`sharedWireCount C = 0`):**
    Any unshared `{AND, OR, NOT}` `GenDAG` unrolls into a `GenFormula` with ZERO size blowup
    (`(rootFormula C).gateSize ≤ C.length`). -/
theorem zero_sharing_formula_gateSize_le {α : Type*} (C : List (GenGate α))
    (hZero : GenDAG.sharedWireCount C = 0) :
    (rootFormula C).gateSize ≤ C.length := by
  have hFanOne : ∀ idx < C.length, gateFanoutCount C idx ≤ 1 := by
    intro idx hIdx
    by_contra hGe
    have hTwo : 2 ≤ gateFanoutCount C idx := by omega
    have hMem : idx ∈ (Finset.range C.length).filter (fun i => 2 ≤ gateFanoutCount C i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hIdx, hTwo⟩
    have hPos : 0 < GenDAG.sharedWireCount C := Finset.card_pos.mpr ⟨idx, hMem⟩
    omega
  simpa [hZero] using bounded_sharing_formula_gateSize_le C 1 (le_refl 1) hFanOne

/-- **Unconditional Tree-Unrolling Conservation:**
    Even with completely unrestricted wire fanout, `(rootFormula C).gateSize` is bounded by
    `C.length * (2 * C.length + 1) ^ (GenDAG.sharedWireCount C)`. -/
theorem unconditional_sharing_formula_gateSize_le {α : Type*} (C : List (GenGate α)) :
    (rootFormula C).gateSize ≤ C.length * (2 * C.length + 1) ^ (GenDAG.sharedWireCount C) :=
  bounded_sharing_formula_gateSize_le C (2 * C.length + 1) (by omega) fun idx _ =>
    (gateFanoutCount_le_two_mul_length C idx).trans (by omega)

end SharingUnrollingConservation

section ParetoConservationLaw

/-- **Tree-Duplication Lower Bound (`low_sharing_forces_large_dag`):**
    If `(Y, N)` requires formula gate size `> T_formula`, then ANY separating `GenDAG` `C`
    with `sharedWireCount C ≤ B` must satisfy `T_formula < C.length * (2 * C.length + 1) ^ B`;
    in particular, unshared DAGs (`sharedWireCount C = 0`) strictly satisfy `T_formula < C.length`. -/
theorem low_sharing_forces_large_dag {α : Type*}
    {T_formula B : ℕ} {Y N : Finset (α → Bool)}
    (hFormulaLB : ∀ F : GenFormula α, SeparatesFormula F Y N → T_formula < F.gateSize)
    (C : List (GenGate α)) (hSep : SeparatesPromise C Y N)
    (hLowSh : GenDAG.sharedWireCount C ≤ B) :
    T_formula < C.length * (2 * C.length + 1) ^ B := by
  have hF := hFormulaLB (rootFormula C) (separatesFormula_rootFormula hSep)
  have hUnr := unconditional_sharing_formula_gateSize_le C
  have hPow : (2 * C.length + 1) ^ GenDAG.sharedWireCount C ≤ (2 * C.length + 1) ^ B :=
    Nat.pow_le_pow_right (by omega) hLowSh
  exact hF.trans_le (hUnr.trans (Nat.mul_le_mul_left _ hPow))

/-- **Pareto Conservation of Complexity (`gate_or_entanglement_lower_bound`):**
    Combines formula tree-unrolling conservation with `weighted_block_ge_lower_bound`
    (`AntiShortcutBlockElimination.lean`): for every formula threshold `T_formula` and sharing cap `B`,
    ANY separator `C` of a `BlockInv t`-hard promise satisfies:
    1. Weighted potential bound `t * stepDelta ≤ W.alpha * C.length`, AND
    2. **Either** `B + 1 ≤ GenDAG.sharedWireCount C` (high shared-wire entanglement)
       **or** `T_formula < C.length * (2 * C.length + 1) ^ B` (tree-duplication size blowup;
       at `B = 0`, `T_formula < C.length` directly). -/
theorem gate_or_entanglement_lower_bound {α : Type*}
    (W : DAGPotentialWeights)
    (BlockInv : ℕ → Finset (α → Bool) → Finset (α → Bool) → Prop)
    (blockWidth stepDelta T_formula B t : ℕ)
    (hStep : ∀ r (C : List (GenGate α)) (Y N : Finset (α → Bool)),
      SeparatesPromise C Y N → BlockInv (r + 1) Y N →
      ∃ (S : Finset α) (_val : α → Bool) (Y' N' : Finset (α → Bool)) (C' : List (GenGate α)),
        S.card ≤ blockWidth ∧
        SeparatesPromise C' Y' N' ∧
        BlockInv r Y' N' ∧
        evalPotential W C' + stepDelta ≤ evalPotential W C)
    (C : List (GenGate α)) (Y N : Finset (α → Bool))
    (hSep : SeparatesPromise C Y N) (hInv : BlockInv t Y N)
    (hFormulaLB : ∀ F : GenFormula α, SeparatesFormula F Y N → T_formula < F.gateSize) :
    t * stepDelta ≤ W.alpha * C.length ∧
      (B + 1 ≤ GenDAG.sharedWireCount C ∨ T_formula < C.length * (2 * C.length + 1) ^ B) := by
  refine ⟨weighted_block_ge_lower_bound W BlockInv blockWidth stepDelta hStep t C Y N hSep hInv, ?_⟩
  by_cases hSh : B + 1 ≤ GenDAG.sharedWireCount C
  · exact Or.inl hSh
  · have hLe : GenDAG.sharedWireCount C ≤ B := by omega
    exact Or.inr (low_sharing_forces_large_dag hFormulaLB C hSep hLe)

end ParetoConservationLaw

end PVsNpLab
