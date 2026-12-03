import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import PVsNpLab.BlockGateElimination

/-!
# Anti-Shortcut Bit-Fixing Immunity & Weighted Potential Block Elimination (Paper IV)

Builds directly on `PVsNpLab.BlockGateElimination`, `PVsNpLab.SuperlinearDischarge`, and
`PVsNpLab.SuperlinearCutTrigger`:

## 1. Bit-Fixing Immunity & Anti-Shortcut Floors (`BitFixingImmunity`)
- `BitFixingImmune t Y N`: every partial restriction fixing at most `t` coordinates
  leaves both `Y` and `N` non-empty and compatible with the fixed coordinates.
- `bitFixingImmune_no_small_certificate`: rules out `≤ t`-coordinate decision-tree shortcuts.
- `bitFixingImmune_varsFinset_gt`: every separating `GenDAG` satisfies `t + 1 ≤ (varsFinset C).card`.
- `bitFixingImmune_dead_free_gate_floor`: every dead-gate-free separator satisfies
  `t ≤ dagBinCount C` and `2 * t + 1 ≤ C.length`, barring coordinate shortcuts like `1.75N`.

## 2. Explicit Secret-Shared Bit-Fixing-Immune Lifting (`SecretSharedBitFixing`)
- `secretShareLift`: lifts any disjoint nonempty promise pair `(Y₀, N₀)` across `t + 1` additive
  `ZMod 2` shares (`Fin (t + 1) × Fin B → Bool`).
- Proves `secretShareLift_disjoint`, `secretShareLift_bitFixingImmune` (exact `t`-bit-fixing
  immunity for arbitrary `t`), and `secretShareLift_card_le` (`≤ card * 2^{t * B}`).

## 3. Weighted Structural Potential Block Elimination (`WeightedPotentialElimination`)
- Defines `GenDAG.bipolarCount`, `GenDAG.sharedWireCount`, `DAGPotentialWeights`
  (`wBin + wBip + wSh ≤ alpha` and `wNot + wBip + wSh ≤ alpha`), and `evalPotential W C`.
- Proves `evalPotential_le_alpha_mul_length` (`evalPotential W C ≤ W.alpha * C.length`),
  the referee audit `weighted_potential_needs_aux_bonus`, `weighted_block_ge_lower_bound`,
  and `weighted_block_ge_discharges_linear_frontier`.
-/

namespace PVsNpLab

section BitFixingImmunity

/-- A promise pair `(Y, N)` is `t`-bit-fixing immune if EVERY restriction fixing at most `t`
    coordinates leaves at least one witness in `Y` and at least one witness in `N`. -/
def BitFixingImmune {α : Type*} (t : ℕ) (Y N : Finset (α → Bool)) : Prop :=
  ∀ S : Finset α, S.card ≤ t → ∀ val : α → Bool,
    (∃ y ∈ Y, ∀ a ∈ S, y a = val a) ∧ (∃ x ∈ N, ∀ a ∈ S, x a = val a)

theorem bitFixingImmune_mono {α : Type*} {t₁ t₂ : ℕ} {Y N : Finset (α → Bool)}
    (hLe : t₁ ≤ t₂) (hImm : BitFixingImmune t₂ Y N) : BitFixingImmune t₁ Y N :=
  fun S hS val => hImm S (hS.trans hLe) val

theorem bitFixingImmune_nonempty {α : Type*} {t : ℕ} {Y N : Finset (α → Bool)}
    (hImm : BitFixingImmune t Y N) : Y.Nonempty ∧ N.Nonempty := by
  rcases hImm ∅ (by simp) (fun _ => false) with ⟨⟨y, hy, _⟩, ⟨x, hx, _⟩⟩
  exact ⟨⟨y, hy⟩, ⟨x, hx⟩⟩

/-- No partial assignment supported on `S.card ≤ t` can separate `Y` from `N`. -/
theorem bitFixingImmune_no_small_certificate {α : Type*}
    {t : ℕ} {Y N : Finset (α → Bool)} (hImm : BitFixingImmune t Y N)
    (S : Finset α) (hS : S.card ≤ t) (val : α → Bool) :
    ∃ y ∈ Y, ∃ x ∈ N, ∀ a ∈ S, y a = val a ∧ x a = val a := by
  rcases hImm S hS val with ⟨⟨y, hy, hyEq⟩, ⟨x, hx, hxEq⟩⟩
  exact ⟨y, hy, x, hx, fun a ha => ⟨hyEq a ha, hxEq a ha⟩⟩

/-- Any unrestricted `{AND, OR, NOT}` `GenDAG` separating a `t`-bit-fixing-immune promise
    must reference at least `t + 1` distinct input variables in `GenDAG.varsFinset`. -/
theorem bitFixingImmune_varsFinset_gt {α : Type*} [DecidableEq α]
    {t : ℕ} {Y N : Finset (α → Bool)} (hImm : BitFixingImmune t Y N)
    (C : List (GenGate α)) (hSep : SeparatesPromise C Y N) :
    t + 1 ≤ (GenDAG.varsFinset C).card := by
  by_contra hNot
  have hLe : (GenDAG.varsFinset C).card ≤ t := by omega
  rcases bitFixingImmune_nonempty hImm with ⟨⟨y, hy⟩, _⟩
  rcases (hImm (GenDAG.varsFinset C) hLe y).2 with ⟨x, hx, hEqOn⟩
  have hEval := evalPrefix_eq_of_eqOn_varsFinset C x y hEqOn
  have hWire : GenDAG.wireFn C 0 x = GenDAG.wireFn C 0 y := by
    simp [GenDAG.wireFn, hEval]
  have hyT : GenDAG.wireFn C 0 y = true := hSep.1 y hy
  have hxF : GenDAG.wireFn C 0 x = false := hSep.2 x hx
  rw [hyT, hxF] at hWire
  exact Bool.noConfusion hWire

/-- Every dead-gate-free separator of a `t`-bit-fixing-immune promise has at least `t` binary
    gates and total DAG length `≥ 2 * t + 1`, eliminating small-subset shortcuts. -/
theorem bitFixingImmune_dead_free_gate_floor {α : Type*}
    {t : ℕ} {Y N : Finset (α → Bool)} (hImm : BitFixingImmune t Y N)
    (C : List (GenGate α)) (hSep : SeparatesPromise C Y N)
    (hNoDead : Finset.range (C.length - 1) ⊆ GenDAG.usedBottomIds C) :
    t + 1 ≤ GenDAG.dagVarCount C ∧
      t ≤ GenDAG.dagBinCount C ∧
      2 * t + 1 ≤ C.length := by
  classical
  have hVars := (bitFixingImmune_varsFinset_gt hImm C hSep).trans (varsFinset_card_le_dagVarCount C)
  have hRange : C.length - 1 ≤ (GenDAG.usedBottomIds C).card := by
    simpa [Finset.card_range] using Finset.card_le_card hNoDead
  have hFan := hRange.trans (usedBottomIds_card_le_fanin_sum C)
  have hSum := dag_fanin_sum_eq C
  have hDec := dag_length_decomp C
  refine ⟨hVars, by omega, by omega⟩

end BitFixingImmunity

section SecretSharedBitFixing

private def shareBoolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

private def shareZ2ToBool (z : ZMod 2) : Bool := decide (z = 1)

private lemma shareZ2ToBool_shareBoolToZ2 (b : Bool) :
    shareZ2ToBool (shareBoolToZ2 b) = b := by
  cases b <;> rfl

private lemma shareBoolToZ2_shareZ2ToBool (z : ZMod 2) :
    shareBoolToZ2 (shareZ2ToBool z) = z := by
  fin_cases z <;> rfl

/-- Decode `(t + 1)` additive `ZMod 2` shares per coordinate `j : Fin B` into `Fin B → Bool`. -/
def decodeShare (t B : ℕ) (ρ : Fin (t + 1) × Fin B → Bool) : Fin B → Bool :=
  fun j => shareZ2ToBool (∑ i : Fin (t + 1), shareBoolToZ2 (ρ (i, j)))

/-- Lift a finite promise subset `Y₀ ⊆ (Fin B → Bool)` into `(t + 1)`-share space. -/
noncomputable def secretShareLift (t B : ℕ) (Y₀ : Finset (Fin B → Bool)) :
    Finset (Fin (t + 1) × Fin B → Bool) := by
  classical
  exact Finset.univ.filter (fun ρ => decodeShare t B ρ ∈ Y₀)

theorem secretShareLift_disjoint {t B : ℕ} {Y₀ N₀ : Finset (Fin B → Bool)}
    (hDisj : Disjoint Y₀ N₀) :
    Disjoint (secretShareLift t B Y₀) (secretShareLift t B N₀) := by
  classical
  rw [Finset.disjoint_left]
  intro ρ hY hN
  simp only [secretShareLift, Finset.mem_filter, Finset.mem_univ, true_and] at hY hN
  exact Finset.disjoint_left.mp hDisj hY hN

private lemma exists_untouched_share {t B : ℕ}
    (S : Finset (Fin (t + 1) × Fin B)) (hS : S.card ≤ t) (j : Fin B) :
    ∃ i₀ : Fin (t + 1), (i₀, j) ∉ S := by
  by_contra hAll
  push Not at hAll
  let injFin : Fin (t + 1) → Fin (t + 1) × Fin B := fun i => (i, j)
  have hSub : Finset.univ.image injFin ⊆ S := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    exact hAll i
  have hInj : Function.Injective injFin := fun i₁ i₂ h => (Prod.ext_iff.mp h).1
  have hCard : t + 1 ≤ S.card := by
    calc
      t + 1 = (Finset.univ : Finset (Fin (t + 1))).card := by simp
      _ = (Finset.univ.image injFin).card := (Finset.card_image_of_injective _ hInj).symm
      _ ≤ S.card := Finset.card_le_card hSub
  omega

private lemma extend_share_witness {t B : ℕ}
    (S : Finset (Fin (t + 1) × Fin B)) (hS : S.card ≤ t) (val : Fin (t + 1) × Fin B → Bool)
    (y₀ : Fin B → Bool) :
    ∃ ρ : Fin (t + 1) × Fin B → Bool,
      decodeShare t B ρ = y₀ ∧ ∀ a ∈ S, ρ a = val a := by
  classical
  choose i₀ hi₀ using fun j : Fin B => exists_untouched_share S hS j
  let restSum : Fin B → ZMod 2 := fun j =>
    ∑ i ∈ Finset.univ.erase (i₀ j), shareBoolToZ2 (val (i, j))
  let ρ : Fin (t + 1) × Fin B → Bool := fun p =>
    if p.1 = i₀ p.2 then shareZ2ToBool (shareBoolToZ2 (y₀ p.2) - restSum p.2) else val p
  refine ⟨ρ, ?_, ?_⟩
  · ext j
    dsimp [decodeShare]
    have hSplit :
        (∑ i : Fin (t + 1), shareBoolToZ2 (ρ (i, j))) =
          shareBoolToZ2 (ρ (i₀ j, j)) +
            ∑ i ∈ Finset.univ.erase (i₀ j), shareBoolToZ2 (ρ (i, j)) := by
      have h := Finset.add_sum_erase Finset.univ (fun i => shareBoolToZ2 (ρ (i, j)))
        (Finset.mem_univ (i₀ j))
      exact h.symm
    have hRestEq :
        (∑ i ∈ Finset.univ.erase (i₀ j), shareBoolToZ2 (ρ (i, j))) = restSum j := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hNe : i ≠ i₀ j := (Finset.mem_erase.mp hi).1
      simp [ρ, hNe]
    have hHead : shareBoolToZ2 (ρ (i₀ j, j)) = shareBoolToZ2 (y₀ j) - restSum j := by
      dsimp [ρ]
      simp [shareBoolToZ2_shareZ2ToBool]
    rw [hSplit, hRestEq, hHead, sub_add_cancel, shareZ2ToBool_shareBoolToZ2]
  · intro p hp
    rcases p with ⟨i, j⟩
    have hNe : i ≠ i₀ j := by
      intro hEq
      subst hEq
      exact hi₀ j hp
    simp [ρ, hNe]

/-- **Explicit Constructive `t`-Bit-Fixing Immunity:**
    Lifting ANY nonempty promise pair `(Y₀, N₀)` via `(t + 1)` additive `ZMod 2` shares yields
    a `BitFixingImmune t` promise pair — completely immune to all `≤ t`-coordinate shortcuts. -/
theorem secretShareLift_bitFixingImmune {t B : ℕ} {Y₀ N₀ : Finset (Fin B → Bool)}
    (hY : Y₀.Nonempty) (hN : N₀.Nonempty) :
    BitFixingImmune t (secretShareLift t B Y₀) (secretShareLift t B N₀) := by
  classical
  intro S hS val
  rcases hY with ⟨y₀, hy₀⟩
  rcases hN with ⟨x₀, hx₀⟩
  rcases extend_share_witness S hS val y₀ with ⟨ρY, hDecY, hAgY⟩
  rcases extend_share_witness S hS val x₀ with ⟨ρN, hDecN, hAgN⟩
  refine ⟨⟨ρY, ?_, hAgY⟩, ⟨ρN, ?_, hAgN⟩⟩
  · simp only [secretShareLift, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hDecY]; exact hy₀
  · simp only [secretShareLift, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hDecN]; exact hx₀

/-- **Two-Sided Sparsity Preservation Under `t`-Share Lifting:**
    `|(secretShareLift t B Y₀)| ≤ Y₀.card * 2^{t * B}`, preserving `2^{o(N)}` sparsity whenever
    `Y₀.card ≤ 2^{o(N)}` and `t * B = o(N)`. -/
theorem secretShareLift_card_le (t B : ℕ) (Y₀ : Finset (Fin B → Bool)) :
    (secretShareLift t B Y₀).card ≤ Y₀.card * 2 ^ (t * B) := by
  classical
  let proj : (Fin (t + 1) × Fin B → Bool) → (Fin B → Bool) × (Fin t × Fin B → Bool) :=
    fun ρ => (decodeShare t B ρ, fun q => ρ (q.1.castSucc, q.2))
  have hInj : Set.InjOn proj (secretShareLift t B Y₀) := by
    intro ρ₁ _ ρ₂ _ hEq
    have hDec : decodeShare t B ρ₁ = decodeShare t B ρ₂ := (Prod.ext_iff.mp hEq).1
    have hInit : ∀ (i : Fin t) (j : Fin B), ρ₁ (i.castSucc, j) = ρ₂ (i.castSucc, j) := fun i j =>
      congrFun (Prod.ext_iff.mp hEq).2 (i, j)
    ext ⟨i, j⟩
    by_cases hLast : i = Fin.last t
    · subst hLast
      have hDj := congrFun hDec j
      dsimp [decodeShare] at hDj
      have hZ2 : (∑ k : Fin (t + 1), shareBoolToZ2 (ρ₁ (k, j))) =
                 (∑ k : Fin (t + 1), shareBoolToZ2 (ρ₂ (k, j))) := by
        simpa [shareBoolToZ2_shareZ2ToBool] using congrArg shareBoolToZ2 hDj
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hZ2
      have hPrefixSum :
          (∑ k : Fin t, shareBoolToZ2 (ρ₁ (k.castSucc, j))) =
          (∑ k : Fin t, shareBoolToZ2 (ρ₂ (k.castSucc, j))) := by
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [hInit k j]
      rw [hPrefixSum] at hZ2
      have hLastZ2 : shareBoolToZ2 (ρ₁ (Fin.last t, j)) =
          shareBoolToZ2 (ρ₂ (Fin.last t, j)) :=
        add_left_cancel hZ2
      simpa [shareZ2ToBool_shareBoolToZ2] using congrArg shareZ2ToBool hLastZ2
    · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hLast
      exact hInit k j
  have hSub : (secretShareLift t B Y₀).image proj ⊆
      Y₀ ×ˢ (Finset.univ : Finset (Fin t × Fin B → Bool)) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨ρ, hρ, rfl⟩
    simp only [secretShareLift, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    exact Finset.mem_product.mpr ⟨hρ, Finset.mem_univ _⟩
  calc
    (secretShareLift t B Y₀).card
        = ((secretShareLift t B Y₀).image proj).card := (Finset.card_image_of_injOn hInj).symm
    _ ≤ (Y₀ ×ˢ (Finset.univ : Finset (Fin t × Fin B → Bool))).card := Finset.card_le_card hSub
    _ = Y₀.card * 2 ^ (t * B) := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]

end SecretSharedBitFixing

section WeightedPotentialElimination

def gateHasPosUse {α : Type*} (C : List (GenGate α)) (idx : ℕ) : Bool :=
  let rec go : List (GenGate α) → Bool
    | [] => false
    | g :: gs =>
      let hit := match g with
        | .and i j => (i < gs.length && gs.length - 1 - i == idx) ||
                      (j < gs.length && gs.length - 1 - j == idx)
        | .or i j => (i < gs.length && gs.length - 1 - i == idx) ||
                     (j < gs.length && gs.length - 1 - j == idx)
        | _ => false
      hit || go gs
  go C

def gateHasNotUse {α : Type*} (C : List (GenGate α)) (idx : ℕ) : Bool :=
  let rec go : List (GenGate α) → Bool
    | [] => false
    | g :: gs =>
      let hit := match g with
        | .not i => i < gs.length && gs.length - 1 - i == idx
        | _ => false
      hit || go gs
  go C

def gateFanoutCount {α : Type*} (C : List (GenGate α)) (idx : ℕ) : ℕ :=
  let rec go : List (GenGate α) → ℕ
    | [] => 0
    | g :: gs =>
      let add := match g with
        | .not i => if i < gs.length && gs.length - 1 - i == idx then 1 else 0
        | .and i j =>
          (if i < gs.length && gs.length - 1 - i == idx then 1 else 0) +
          (if j < gs.length && gs.length - 1 - j == idx then 1 else 0)
        | .or i j =>
          (if i < gs.length && gs.length - 1 - i == idx then 1 else 0) +
          (if j < gs.length && gs.length - 1 - j == idx then 1 else 0)
        | _ => 0
      add + go gs
  go C

/-- Number of wire indices `< C.length` used both positively (`AND`/`OR`) and negatively (`NOT`). -/
def GenDAG.bipolarCount {α : Type*} (C : List (GenGate α)) : ℕ :=
  ((Finset.range C.length).filter (fun idx => gateHasPosUse C idx && gateHasNotUse C idx)).card

/-- Number of wire indices `< C.length` with downstream fanout `≥ 2`. -/
def GenDAG.sharedWireCount {α : Type*} (C : List (GenGate α)) : ℕ :=
  ((Finset.range C.length).filter (fun idx => 2 ≤ gateFanoutCount C idx)).card

theorem GenDAG.bipolarCount_le_length {α : Type*} (C : List (GenGate α)) :
    GenDAG.bipolarCount C ≤ C.length := by
  unfold GenDAG.bipolarCount
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem GenDAG.sharedWireCount_le_length {α : Type*} (C : List (GenGate α)) :
    GenDAG.sharedWireCount C ≤ C.length := by
  unfold GenDAG.sharedWireCount
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Scale-invariant weighted potential parameters normalized by `Phi(C) ≤ alpha * |C|`. -/
structure DAGPotentialWeights where
  wBin : ℕ
  wNot : ℕ
  wBip : ℕ
  wSh : ℕ
  alpha : ℕ
  hBinLe : wBin + wBip + wSh ≤ alpha
  hNotLe : wNot + wBip + wSh ≤ alpha

/-- Weighted structural potential combining binary, `NOT`, bipolar, and shared wires. -/
def evalPotential {α : Type*} (W : DAGPotentialWeights) (C : List (GenGate α)) : ℕ :=
  W.wBin * GenDAG.dagBinCount C +
    W.wNot * GenDAG.dagNotCount C +
    W.wBip * GenDAG.bipolarCount C +
    W.wSh * GenDAG.sharedWireCount C

/-- **Scale-Invariant Upper Bound (`Phi(C) ≤ alpha * |C|`):**
    Every normalized `DAGPotentialWeights` respects `evalPotential W C ≤ W.alpha * C.length`. -/
theorem evalPotential_le_alpha_mul_length {α : Type*} (W : DAGPotentialWeights)
    (C : List (GenGate α)) :
    evalPotential W C ≤ W.alpha * C.length := by
  have hDec := dag_length_decomp C
  have hBinNot : GenDAG.dagBinCount C + GenDAG.dagNotCount C ≤ C.length := by omega
  have hBip := GenDAG.bipolarCount_le_length C
  have hSh := GenDAG.sharedWireCount_le_length C
  have hMaxGate : max W.wBin W.wNot + W.wBip + W.wSh ≤ W.alpha := by
    have := W.hBinLe
    have := W.hNotLe
    omega
  have hGateTerm : W.wBin * GenDAG.dagBinCount C + W.wNot * GenDAG.dagNotCount C ≤
      max W.wBin W.wNot * C.length := by
    calc
      W.wBin * GenDAG.dagBinCount C + W.wNot * GenDAG.dagNotCount C
          ≤ max W.wBin W.wNot * GenDAG.dagBinCount C + max W.wBin W.wNot * GenDAG.dagNotCount C :=
            Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left _ _))
              (Nat.mul_le_mul_right _ (le_max_right _ _))
      _ = max W.wBin W.wNot * (GenDAG.dagBinCount C + GenDAG.dagNotCount C) := by ring
      _ ≤ max W.wBin W.wNot * C.length := Nat.mul_le_mul_left _ hBinNot
  have hBipTerm : W.wBip * GenDAG.bipolarCount C ≤ W.wBip * C.length :=
    Nat.mul_le_mul_left _ hBip
  have hShTerm : W.wSh * GenDAG.sharedWireCount C ≤ W.wSh * C.length :=
    Nat.mul_le_mul_left _ hSh
  calc
    evalPotential W C
        ≤ max W.wBin W.wNot * C.length + W.wBip * C.length + W.wSh * C.length := by
          unfold evalPotential; omega
    _ = (max W.wBin W.wNot + W.wBip + W.wSh) * C.length := by ring
    _ ≤ W.alpha * C.length := Nat.mul_le_mul_right _ hMaxGate

/-- **Track 2 Referee Audit Theorem:**
    Without auxiliary structural drops (`dBip = 0`, `dSh = 0`), NO valid normalized potential
    `W` can amplify raw binary + `NOT` gate drops beyond `W.alpha * (dBin + dNot)`. -/
theorem weighted_potential_needs_aux_bonus (W : DAGPotentialWeights) (dBin dNot : ℕ) :
    W.wBin * dBin + W.wNot * dNot ≤ W.alpha * (dBin + dNot) := by
  have h1 : W.wBin ≤ W.alpha := by have := W.hBinLe; omega
  have h2 : W.wNot ≤ W.alpha := by have := W.hNotLe; omega
  calc
    W.wBin * dBin + W.wNot * dNot
        ≤ W.alpha * dBin + W.alpha * dNot :=
          Nat.add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_right _ h2)
    _ = W.alpha * (dBin + dNot) := by ring

/-- **Weighted Structural Potential Block Elimination:**
    If each `≤ blockWidth`-bit block restriction drops `evalPotential W` by `stepDelta`, then
    ANY separator `C` at round `t` satisfies `t * stepDelta ≤ W.alpha * C.length`. -/
theorem weighted_block_ge_lower_bound {α : Type*}
    (W : DAGPotentialWeights)
    (BlockInv : ℕ → Finset (α → Bool) → Finset (α → Bool) → Prop)
    (blockWidth stepDelta : ℕ)
    (hStep : ∀ r (C : List (GenGate α)) (Y N : Finset (α → Bool)),
      SeparatesPromise C Y N → BlockInv (r + 1) Y N →
      ∃ (S : Finset α) (_val : α → Bool) (Y' N' : Finset (α → Bool)) (C' : List (GenGate α)),
        S.card ≤ blockWidth ∧
        SeparatesPromise C' Y' N' ∧
        BlockInv r Y' N' ∧
        evalPotential W C' + stepDelta ≤ evalPotential W C) :
    ∀ t (C : List (GenGate α)) (Y N : Finset (α → Bool)),
      SeparatesPromise C Y N → BlockInv t Y N →
      t * stepDelta ≤ W.alpha * C.length := by
  intro t C Y N hSep hInv
  have hPot := promise_block_gate_elimination_lower_bound (evalPotential W) BlockInv
    blockWidth stepDelta hStep t C Y N hSep hInv
  exact hPot.trans (evalPotential_le_alpha_mul_length W C)

/-- **Weighted Potential Discharges `block_ge_discharges_linear_frontier` (`SuperlinearTriggerCondition B`):**
    If `blockWidth * W.alpha * (C₀ + 1) < stepDelta` (e.g. `alpha = 1, C₀ = 5, k = 3, Δ_Φ > 18`,
    rate `> 6/bit`), then `SuperlinearTriggerCondition B` holds and `¬ InPPoly B.m (compressedKernelFamily B)`. -/
theorem weighted_block_ge_discharges_linear_frontier {α : ℕ → Type*}
    (B : DistinguisherBundle α)
    (W : DAGPotentialWeights)
    (N rounds : ℕ → ℕ) (C₀ blockWidth stepDelta : ℕ)
    (BlockInv : ∀ n, ℕ → Finset (α n → Bool) → Finset (α n → Bool) → Prop)
    (hHashLin : ∀ n ≥ B.N₀, B.s_hash n ≤ C₀ * N n)
    (hSubPolyM : ∀ c : ℕ, ∃ N_c : ℕ, ∀ n ≥ N_c, (B.m n) ^ c + c ≤ N n)
    (_hPosAlpha : 0 < W.alpha)
    (hRate : blockWidth * (W.alpha * (C₀ + 1)) < stepDelta)
    (hStepAll : ∀ n ≥ B.N₀, ∀ r (C : List (GenGate (α n)))
        (Y L_no : Finset (α n → Bool)),
      SeparatesPromise C Y L_no → BlockInv n (r + 1) Y L_no →
      ∃ (S : Finset (α n)) (_val : α n → Bool) (Y' N' : Finset (α n → Bool))
        (C' : List (GenGate (α n))),
        S.card ≤ blockWidth ∧
        SeparatesPromise C' Y' N' ∧
        BlockInv n r Y' N' ∧
        evalPotential W C' + stepDelta ≤ evalPotential W C)
    (hScale : ∀ M : ℕ, ∃ n ≥ max B.N₀ M,
      0 < N n ∧ N n ≤ rounds n * blockWidth ∧
      BlockInv n (rounds n) (B.Q.YES n) (B.Q.NO n)) :
    SuperlinearTriggerCondition B ∧ ¬ InPPoly B.m (compressedKernelFamily B) := by
  refine linear_hash_polylog_kernel_reduces_trigger B N C₀ hHashLin hSubPolyM ?_
  intro M
  rcases hScale M with ⟨n, hn, hPosN, hCov, hInv⟩
  refine ⟨n, hn, fun C hSep => ?_⟩
  have hn0 : n ≥ B.N₀ := le_trans (le_max_left _ _) hn
  have hGE : rounds n * stepDelta ≤ W.alpha * C.length :=
    weighted_block_ge_lower_bound W (BlockInv n) blockWidth stepDelta (hStepAll n hn0)
      (rounds n) C (B.Q.YES n) (B.Q.NO n) hSep hInv
  have hPosRounds : 0 < rounds n := by
    by_contra hZero
    have hr0 : rounds n = 0 := by omega
    rw [hr0, zero_mul] at hCov
    omega
  have hMul1 :
      W.alpha * ((C₀ + 1) * N n) ≤ rounds n * (blockWidth * (W.alpha * (C₀ + 1))) := by
    calc
      W.alpha * ((C₀ + 1) * N n)
          ≤ W.alpha * ((C₀ + 1) * (rounds n * blockWidth)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hCov)
      _ = rounds n * (blockWidth * (W.alpha * (C₀ + 1))) := by ring
  have hMul2 : rounds n * (blockWidth * (W.alpha * (C₀ + 1))) < rounds n * stepDelta :=
    Nat.mul_lt_mul_of_pos_left hRate hPosRounds
  have hStrictAlpha : W.alpha * ((C₀ + 1) * N n) < W.alpha * C.length :=
    (hMul1.trans_lt hMul2).trans_le hGE
  exact Nat.lt_of_mul_lt_mul_left hStrictAlpha

end WeightedPotentialElimination

end PVsNpLab
