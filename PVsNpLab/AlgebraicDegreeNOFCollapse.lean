import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import PVsNpLab.NOFSeparatorRigidity

/-!
Copyright (c) 2026 Prathik Naidu. All rights reserved.
Released under Apache 2.0 license.

# Algebraic Degree Collapse to Multiparty NOF Cylinder Intersections (Module #26)

Builds on `PVsNpLab.NOFSeparatorRigidity` (Module #25), `PVsNpLab.MonotoneLifting`
(`evalMultilinear`), and `PVsNpLab.SymmetryCircuitObstruction`
(`genFormula_anf_degree_le_two_pow_depth`):

1. **Multilinear `ZMod 2` Polynomials & Monomial Blind-Spot Lemma (`MultilinearNOFSpan`):**
   - `MultilinearPolyF2 n`: multilinear polynomial over `ZMod 2` with `eval` and `hasDegLe`.
   - `monomial_misses_nof_part`: every monomial `S : Finset (Fin n)` of degree `< k` misses at
     least one party's blind spot `P.parts i`, so its indicator `monomCyl S` is a
     `NOFCylinder (P.parts i)`.
   - `low_deg_poly_in_nof_span`: decomposes any degree `d < k` multilinear polynomial into a
     `ZMod 2` sum of `NOFCylinder` indicators and groups them into `k` party-independent Boolean
     functions `cylInd : Fin k → (Fin n → Bool) → Bool` whose XOR equals `p.eval`.
2. **Polynomial-vs-`xorAccum` BNS Discrepancy (`PolyXorAccumDiscrepancy`):**
   - `xorAccum_poly_approx_discrepancy`: proves
     `(corrReal (gipXorAccumFn blocks) p.eval) ^ (2 ^ k) ≤ (1 - 2 / (2 : ℝ) ^ k) ^ m`
     for every degree `d < k` multilinear polynomial `p`.
   - `circuit_degree_nof_rigidity`: unifies `nof_separator_plus_entanglement_bound` with
     `xorAccum_poly_approx_discrepancy` and `genFormula_anf_degree_le_two_pow_depth`, ruling out
     simultaneous small separator/entanglement and low algebraic degree `< k`.
-/

namespace PVsNpLab

section MultilinearNOFSpan

/-- Multilinear polynomial over `ZMod 2` on `n` Boolean variables, represented by coefficients
    on squarefree monomials `S : Finset (Fin n)`. -/
@[ext]
structure MultilinearPolyF2 (n : ℕ) where
  coeff : Finset (Fin n) → ZMod 2
  deriving DecidableEq

instance (n : ℕ) : Fintype (MultilinearPolyF2 n) :=
  Fintype.ofEquiv (Finset (Fin n) → ZMod 2)
    { toFun := MultilinearPolyF2.mk
      invFun := MultilinearPolyF2.coeff
      left_inv := fun _ => rfl
      right_inv := fun ⟨_⟩ => rfl }

/-- Boolean evaluation `decide (evalMultilinear p.coeff ρ = 1)` of a multilinear `ZMod 2` poly. -/
def MultilinearPolyF2.eval {n : ℕ} (p : MultilinearPolyF2 n) (ρ : Fin n → Bool) : Bool :=
  decide (evalMultilinear p.coeff ρ = 1)

/-- Degree bound `deg(p) ≤ d`: all monomials of cardinality `> d` have coefficient `0`. -/
def MultilinearPolyF2.hasDegLe {n : ℕ} (d : ℕ) (p : MultilinearPolyF2 n) : Prop :=
  ∀ S : Finset (Fin n), d < S.card → p.coeff S = 0

/-- Monomial cylinder set `{ρ | ∀ x ∈ S, ρ x = true}`. -/
noncomputable def monomCyl {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter (fun ρ => ∀ x ∈ S, ρ x = true)

lemma zmod2_eq_one_iff_ne_zero (z : ZMod 2) : z = 1 ↔ z ≠ 0 := by
  decide +revert

lemma boolToZ2_decide_eq_one (z : ZMod 2) :
    (boolToR (decide (z = 1)) : ZMod 2) = z := by
  decide +revert

lemma prod_boolToZ2_eq_ite_monomCyl {n : ℕ} (S : Finset (Fin n)) (ρ : Fin n → Bool) :
    (∏ x ∈ S, (boolToR (ρ x) : ZMod 2)) = if ρ ∈ monomCyl S then 1 else 0 := by
  classical
  by_cases hAll : ∀ x ∈ S, ρ x = true
  · have hMem : ρ ∈ monomCyl S := by simpa [monomCyl] using hAll
    simp only [hMem, ↓reduceIte]
    refine Finset.prod_eq_one fun x hx => ?_
    simp [boolToR, hAll x hx]
  · have hNotMem : ρ ∉ monomCyl S := by simpa [monomCyl] using hAll
    simp only [hNotMem, ↓reduceIte]
    push Not at hAll
    rcases hAll with ⟨x₀, hx₀, hx₀F⟩
    refine Finset.prod_eq_zero hx₀ ?_
    have hF : ρ x₀ = false := Bool.eq_false_iff.mpr hx₀F
    simp [boolToR, hF]

/-- **Monomial Blind-Spot Lemma (`monomial_misses_nof_part`):**
    Any multilinear monomial `S : Finset (Fin n)` of degree `< k` misses at least one party's
    blind spot `P.parts i`, and its indicator set `monomCyl S` is a `NOFCylinder (P.parts i)`. -/
theorem monomial_misses_nof_part {n k : ℕ} (P : NOFPartition n k)
    (S : Finset (Fin n)) (hDeg : S.card < k) :
    ∃ i : Fin k, Disjoint S (P.parts i) ∧ NOFCylinder (P.parts i) (monomCyl S) := by
  rcases exists_disjoint_part_of_card_lt P S hDeg with ⟨i, hDisj⟩
  refine ⟨i, hDisj, ?_⟩
  unfold monomCyl
  apply nofCylinder_of_disjoint_support (P.parts i) S hDisj
    (fun ρ => decide (∀ x ∈ S, ρ x = true)) _ true
  intro ρ₁ ρ₂ hAgree
  have hIff : (∀ x ∈ S, ρ₁ x = true) ↔ (∀ x ∈ S, ρ₂ x = true) := by
    constructor <;> intro h x hx
    · rw [← hAgree x hx]; exact h x hx
    · rw [hAgree x hx]; exact h x hx
  by_cases h1 : ∀ x ∈ S, ρ₁ x = true
  · have h2 : ∀ x ∈ S, ρ₂ x = true := hIff.mp h1
    rw [decide_eq_true h1, decide_eq_true h2]
  · have h2 : ¬ (∀ x ∈ S, ρ₂ x = true) := fun h => h1 (hIff.mpr h)
    rw [decide_eq_false h1, decide_eq_false h2]

private lemma listXor_zmod2 {ι : Type*} (f : ι → Bool) :
    ∀ xs : List ι,
      (boolToR (listXor f xs) : ZMod 2) = (xs.map (fun i => (boolToR (f i) : ZMod 2))).sum
  | [] => rfl
  | x :: xs => by
    dsimp [listXor, List.map]
    rw [← listXor_zmod2 f xs]
    cases f x <;> cases listXor f xs <;> decide

private lemma listXor_finRange_zmod2 {k : ℕ} (f : Fin k → Bool) :
    (boolToR (listXor f (List.finRange k)) : ZMod 2) = ∑ i : Fin k, (boolToR (f i) : ZMod 2) := by
  rw [listXor_zmod2, Fin.sum_univ_def]

/-- **Low-Degree Polynomial Decomposition into NOF Cylinders (`low_deg_poly_in_nof_span`):**
    Every degree `d < k` multilinear polynomial `p` over `ZMod 2` decomposes as a `ZMod 2` linear
    combination of `NOFCylinder` indicators `monomCyl S`, and collapses to the XOR of `k`
    party-independent Boolean functions `cylInd i` (each defining a `NOFCylinder (P.parts i)`). -/
theorem low_deg_poly_in_nof_span {n k d : ℕ} (hdk : d < k)
    (P : NOFPartition n k) (p : MultilinearPolyF2 n) (hp : p.hasDegLe d) :
    ∃ (partyOf : Finset (Fin n) → Fin k) (cylInd : Fin k → (Fin n → Bool) → Bool),
      (∀ S : Finset (Fin n), S.card ≤ d →
        Disjoint S (P.parts (partyOf S)) ∧ NOFCylinder (P.parts (partyOf S)) (monomCyl S)) ∧
      (∀ i : Fin k, ∀ ρ₁ ρ₂ : Fin n → Bool,
        (∀ x, x ∉ P.parts i → ρ₁ x = ρ₂ x) → cylInd i ρ₁ = cylInd i ρ₂) ∧
      (∀ i : Fin k, NOFCylinder (P.parts i) (Finset.univ.filter fun ρ => cylInd i ρ = true)) ∧
      (∀ ρ : Fin n → Bool,
        evalMultilinear p.coeff ρ =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d),
            p.coeff S * (if ρ ∈ monomCyl S then 1 else 0)) ∧
      (∀ ρ : Fin n → Bool, p.eval ρ = listXor (fun i => cylInd i ρ) (List.finRange k)) := by
  classical
  let lowMonoms : Finset (Finset (Fin n)) := Finset.univ.filter (fun S => S.card ≤ d)
  have hExParty : ∀ S : {S : Finset (Fin n) // S.card ≤ d},
      ∃ i : Fin k, Disjoint S.1 (P.parts i) ∧ NOFCylinder (P.parts i) (monomCyl S.1) := by
    intro ⟨S, hS⟩
    exact monomial_misses_nof_part P S (lt_of_le_of_lt hS hdk)
  choose partySub hPartySub using hExParty
  have hKPos : 0 < k := by omega
  let partyOf : Finset (Fin n) → Fin k := fun S =>
    if hS : S.card ≤ d then partySub ⟨S, hS⟩ else ⟨0, hKPos⟩
  let cylInd : Fin k → (Fin n → Bool) → Bool := fun i ρ =>
    decide ((∑ S ∈ lowMonoms.filter (fun S => partyOf S = i),
      p.coeff S * (if ρ ∈ monomCyl S then (1 : ZMod 2) else 0)) = 1)
  refine ⟨partyOf, cylInd, ?_, ?_, ?_, ?_, ?_⟩
  · intro S hS
    simpa [partyOf, hS] using hPartySub ⟨S, hS⟩
  · intro i ρ₁ ρ₂ hAgree
    dsimp [cylInd]
    have hSumEq :
        (∑ S ∈ lowMonoms.filter (fun S => partyOf S = i),
          p.coeff S * (if ρ₁ ∈ monomCyl S then (1 : ZMod 2) else 0)) =
        (∑ S ∈ lowMonoms.filter (fun S => partyOf S = i),
          p.coeff S * (if ρ₂ ∈ monomCyl S then (1 : ZMod 2) else 0)) := by
      refine Finset.sum_congr rfl fun S hS => ?_
      have hSMem := Finset.mem_filter.mp hS
      have hSDeg : S.card ≤ d := (Finset.mem_filter.mp hSMem.1).2
      have hParty : partyOf S = i := hSMem.2
      have hCylS : NOFCylinder (P.parts i) (monomCyl S) := by
        have hSpec := (hPartySub ⟨S, hSDeg⟩).2
        have hPEq : partySub ⟨S, hSDeg⟩ = i := by
          simpa [partyOf, hSDeg] using hParty
        exact hPEq ▸ hSpec
      have hIff := hCylS ρ₁ ρ₂ hAgree
      by_cases h1 : ρ₁ ∈ monomCyl S
      · have h2 : ρ₂ ∈ monomCyl S := hIff.mp h1
        simp [h1, h2]
      · have h2 : ρ₂ ∉ monomCyl S := fun h => h1 (hIff.mpr h)
        simp [h1, h2]
    rw [hSumEq]
  · intro i ρ₁ ρ₂ hAgree
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hEqInd : cylInd i ρ₁ = cylInd i ρ₂ := by
      dsimp [cylInd]
      have hSumEq :
          (∑ S ∈ lowMonoms.filter (fun S => partyOf S = i),
            p.coeff S * (if ρ₁ ∈ monomCyl S then (1 : ZMod 2) else 0)) =
          (∑ S ∈ lowMonoms.filter (fun S => partyOf S = i),
            p.coeff S * (if ρ₂ ∈ monomCyl S then (1 : ZMod 2) else 0)) := by
        refine Finset.sum_congr rfl fun S hS => ?_
        have hSMem := Finset.mem_filter.mp hS
        have hSDeg : S.card ≤ d := (Finset.mem_filter.mp hSMem.1).2
        have hParty : partyOf S = i := hSMem.2
        have hCylS : NOFCylinder (P.parts i) (monomCyl S) := by
          have hSpec := (hPartySub ⟨S, hSDeg⟩).2
          have hPEq : partySub ⟨S, hSDeg⟩ = i := by
            simpa [partyOf, hSDeg] using hParty
          exact hPEq ▸ hSpec
        have hIff := hCylS ρ₁ ρ₂ hAgree
        by_cases h1 : ρ₁ ∈ monomCyl S
        · have h2 : ρ₂ ∈ monomCyl S := hIff.mp h1
          simp [h1, h2]
        · have h2 : ρ₂ ∉ monomCyl S := fun h => h1 (hIff.mpr h)
          simp [h1, h2]
      rw [hSumEq]
    rw [hEqInd]
  · intro ρ
    dsimp [evalMultilinear]
    rw [← Finset.sum_filter_of_ne (p := fun S : Finset (Fin n) => S.card ≤ d)]
    · refine Finset.sum_congr rfl fun S _ => ?_
      rw [prod_boolToZ2_eq_ite_monomCyl]
    · intro S _ hNe
      by_contra hNot
      have hGt : d < S.card := Nat.lt_of_not_le hNot
      exact hNe (by simp [hp S hGt])
  · intro ρ
    have hEval : evalMultilinear p.coeff ρ =
        ∑ S ∈ lowMonoms, p.coeff S * (if ρ ∈ monomCyl S then (1 : ZMod 2) else 0) := by
      dsimp [evalMultilinear, lowMonoms]
      rw [← Finset.sum_filter_of_ne (p := fun S : Finset (Fin n) => S.card ≤ d)]
      · refine Finset.sum_congr rfl fun S _ => ?_
        rw [prod_boolToZ2_eq_ite_monomCyl]
      · intro S _ hNe
        by_contra hNot
        exact hNe (by simp [hp S (Nat.lt_of_not_le hNot)])
    have hPart : (∑ S ∈ lowMonoms, p.coeff S * (if ρ ∈ monomCyl S then (1 : ZMod 2) else 0)) =
        ∑ i : Fin k, ∑ S ∈ lowMonoms.filter (fun S => partyOf S = i),
          p.coeff S * (if ρ ∈ monomCyl S then (1 : ZMod 2) else 0) := by
      exact (Finset.sum_fiberwise_of_maps_to (s := lowMonoms) (t := Finset.univ)
        (g := partyOf) (fun _ _ => Finset.mem_univ _)
        (fun S => p.coeff S * (if ρ ∈ monomCyl S then (1 : ZMod 2) else 0))).symm
    have hZ2Eq : (boolToR (p.eval ρ) : ZMod 2) =
        (boolToR (listXor (fun i => cylInd i ρ) (List.finRange k)) : ZMod 2) := by
      rw [listXor_finRange_zmod2]
      dsimp [MultilinearPolyF2.eval]
      rw [boolToZ2_decide_eq_one, hEval, hPart]
      refine Finset.sum_congr rfl fun i _ => ?_
      symm
      exact boolToZ2_decide_eq_one _
    have hDec : ∀ a b : Bool, (boolToR a : ZMod 2) = (boolToR b : ZMod 2) → a = b := by
      intro a b h
      cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
    exact hDec _ _ hZ2Eq

end MultilinearNOFSpan

section PolyXorAccumDiscrepancy

/-- Normalized sign-correlation `E_ρ[(-1)^{f(ρ)} * (-1)^{g(ρ)}]` on `Fin n → Bool`. -/
noncomputable def corrReal {n : ℕ} (f g : (Fin n → Bool) → Bool) : ℝ :=
  ((2 ^ n : ℝ)⁻¹) * ∑ ρ : Fin n → Bool, signBool (f ρ) * signBool (g ρ)

lemma corrReal_eq_discReal_xor {n : ℕ} (f g : (Fin n → Bool) → Bool) :
    corrReal f g = discReal (fun ρ => xor (f ρ) (g ρ)) Finset.univ := by
  unfold corrReal discReal
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [signBool_xor]

private lemma cubeDeriv_xor_distrib {n k : ℕ} (P : NOFPartition n k)
    (pairs : Fin k → (Fin n → Bool) × (Fin n → Bool)) :
    ∀ (L : List (Fin k)) (f g : (Fin n → Bool) → Bool) (ρ : Fin n → Bool),
      cubeDeriv P pairs L (fun r => xor (f r) (g r)) ρ =
        xor (cubeDeriv P pairs L f ρ) (cubeDeriv P pairs L g ρ)
  | [], _, _, _ => rfl
  | i :: is, f, g, ρ => by
    dsimp only [cubeDeriv]
    have hFun :
        (fun ρ' => xor (xor (f (patchPart (P.parts i) (pairs i).1 ρ'))
                            (g (patchPart (P.parts i) (pairs i).1 ρ')))
                       (xor (f (patchPart (P.parts i) (pairs i).2 ρ'))
                            (g (patchPart (P.parts i) (pairs i).2 ρ')))) =
        (fun ρ' => xor (xor (f (patchPart (P.parts i) (pairs i).1 ρ'))
                            (f (patchPart (P.parts i) (pairs i).2 ρ')))
                       (xor (g (patchPart (P.parts i) (pairs i).1 ρ'))
                            (g (patchPart (P.parts i) (pairs i).2 ρ')))) := by
      ext ρ'
      cases f (patchPart (P.parts i) (pairs i).1 ρ') <;>
        cases g (patchPart (P.parts i) (pairs i).1 ρ') <;>
        cases f (patchPart (P.parts i) (pairs i).2 ρ') <;>
        cases g (patchPart (P.parts i) (pairs i).2 ρ') <;> rfl
    rw [hFun]
    exact cubeDeriv_xor_distrib P pairs is _ _ ρ

private lemma cubeDeriv_const_false {n k : ℕ} (P : NOFPartition n k)
    (pairs : Fin k → (Fin n → Bool) × (Fin n → Bool)) :
    ∀ (L : List (Fin k)) (ρ : Fin n → Bool),
      cubeDeriv P pairs L (fun _ => false) ρ = false
  | [], _ => rfl
  | i :: is, ρ => by
    dsimp only [cubeDeriv]
    have hF : (fun _ : Fin n → Bool => xor false false) = (fun _ => false) := rfl
    rw [hF]
    exact cubeDeriv_const_false P pairs is ρ

private lemma cubeDeriv_indep_part_eq_false {n k : ℕ} (P : NOFPartition n k)
    (pairs : Fin k → (Fin n → Bool) × (Fin n → Bool))
    (i : Fin k) (h : (Fin n → Bool) → Bool)
    (hIndep : ∀ ρ₁ ρ₂ : Fin n → Bool, (∀ x, x ∉ P.parts i → ρ₁ x = ρ₂ x) → h ρ₁ = h ρ₂) :
    ∀ (L : List (Fin k)), i ∈ L → ∀ ρ : Fin n → Bool, cubeDeriv P pairs L h ρ = false
  | [], hMem, _ => by simp at hMem
  | j :: js, hMem, ρ => by
    rw [List.mem_cons] at hMem
    rcases hMem with rfl | hJs
    · have hZero : (fun ρ' => xor (h (patchPart (P.parts i) (pairs i).1 ρ'))
                                  (h (patchPart (P.parts i) (pairs i).2 ρ'))) =
          (fun _ => false) := by
        ext ρ'
        have h1 : h (patchPart (P.parts i) (pairs i).1 ρ') = h ρ' :=
          hIndep _ _ (fun x hx => by simp [patchPart, hx])
        have h2 : h (patchPart (P.parts i) (pairs i).2 ρ') = h ρ' :=
          hIndep _ _ (fun x hx => by simp [patchPart, hx])
        rw [h1, h2]
        cases h ρ' <;> rfl
      dsimp only [cubeDeriv]
      rw [hZero]
      exact cubeDeriv_const_false P pairs js ρ
    · dsimp only [cubeDeriv]
      apply cubeDeriv_indep_part_eq_false P pairs i _ _ js hJs ρ
      intro ρ₁ ρ₂ hAgree
      have h1 : h (patchPart (P.parts j) (pairs j).1 ρ₁) =
          h (patchPart (P.parts j) (pairs j).1 ρ₂) := by
        apply hIndep
        intro x hx
        dsimp [patchPart]
        by_cases hxJ : x ∈ P.parts j
        · simp [hxJ]
        · simp [hxJ, hAgree x hx]
      have h2 : h (patchPart (P.parts j) (pairs j).2 ρ₁) =
          h (patchPart (P.parts j) (pairs j).2 ρ₂) := by
        apply hIndep
        intro x hx
        dsimp [patchPart]
        by_cases hxJ : x ∈ P.parts j
        · simp [hxJ]
        · simp [hxJ, hAgree x hx]
      rw [h1, h2]

private lemma cubeDeriv_listXor_eq_false {n k : ℕ} (P : NOFPartition n k)
    (pairs : Fin k → (Fin n → Bool) × (Fin n → Bool))
    (cylInd : Fin k → (Fin n → Bool) → Bool)
    (hIndep : ∀ i : Fin k, ∀ ρ₁ ρ₂ : Fin n → Bool,
      (∀ x, x ∉ P.parts i → ρ₁ x = ρ₂ x) → cylInd i ρ₁ = cylInd i ρ₂)
    (ρ : Fin n → Bool) :
    ∀ js : List (Fin k),
      (∀ j ∈ js, j ∈ List.finRange k) →
      cubeDeriv P pairs (List.finRange k) (fun r => listXor (fun j => cylInd j r) js) ρ = false
  | [], _ => cubeDeriv_const_false P pairs (List.finRange k) ρ
  | j :: js, hSub => by
    have hFun : (fun r => listXor (fun i => cylInd i r) (j :: js)) =
        (fun r => xor (cylInd j r) (listXor (fun i => cylInd i r) js)) := rfl
    rw [hFun, cubeDeriv_xor_distrib]
    have hjIn : j ∈ List.finRange k := hSub j (by simp)
    have h1 : cubeDeriv P pairs (List.finRange k) (cylInd j) ρ = false :=
      cubeDeriv_indep_part_eq_false P pairs j (cylInd j) (hIndep j) (List.finRange k) hjIn ρ
    have h2 : cubeDeriv P pairs (List.finRange k)
        (fun r => listXor (fun i => cylInd i r) js) ρ = false :=
      cubeDeriv_listXor_eq_false P pairs cylInd hIndep ρ js (fun x hx => hSub x (by simp [hx]))
    rw [h1, h2]
    rfl

/-- **Polynomial-vs-`xorAccum` BNS Discrepancy (`xorAccum_poly_approx_discrepancy`):**
    For `1 ≤ k`, `d < k`, `m` blockwise-disjoint `k`-tuples `blocks`, and ANY degree `≤ d`
    multilinear `ZMod 2` polynomial `p`:
    `(corrReal (gipXorAccumFn blocks) p.eval) ^ (2 ^ k) ≤ (1 - 2 / (2 : ℝ) ^ k) ^ m`. -/
theorem xorAccum_poly_approx_discrepancy {m k n d : ℕ} (hk : 1 ≤ k) (hdk : d < k)
    (P : NOFPartition n k) (blocks : Fin m → Fin k → Fin n)
    (hIn : ∀ j i, blocks j i ∈ P.parts i)
    (hInj : ∀ i : Fin k, Function.Injective (fun j => blocks j i))
    (p : MultilinearPolyF2 n) (hp : p.hasDegLe d) :
    (corrReal (gipXorAccumFn blocks) p.eval) ^ (2 ^ k) ≤ (1 - 2 / (2 : ℝ) ^ k) ^ m := by
  classical
  rw [corrReal_eq_discReal_xor]
  let cyl : Fin k → Finset (Fin n → Bool) := fun _ => Finset.univ
  have hCyl : ∀ i, NOFCylinder (P.parts i) (cyl i) := fun i => nofCylinder_univ (P.parts i)
  have hUniv : (Finset.univ : Finset (Fin n → Bool)) = interOn (List.finRange k) cyl := by
    ext ρ
    simp [interOn, cyl]
  have hLNe : List.finRange k ≠ [] := by
    intro hE
    have := congrArg List.length hE
    simp at this
    omega
  rw [hUniv]
  have hBNS := bns_cylinder_discrepancy_bound P (List.finRange k) hLNe (List.nodup_finRange k)
    (fun ρ => xor (gipXorAccumFn blocks ρ) (p.eval ρ)) cyl hCyl
  rw [List.length_finRange] at hBNS
  refine hBNS.trans_eq ?_
  rcases low_deg_poly_in_nof_span hdk P p hp with ⟨_, cylInd, _, hIndep, _, _, hPolyXor⟩
  have hCubeEq :
      cubeExp P (List.finRange k) (fun ρ => xor (gipXorAccumFn blocks ρ) (p.eval ρ)) =
      cubeExp P (List.finRange k) (gipXorAccumFn blocks) := by
    rw [cubeExp_eq_avg_cubeDeriv P (List.finRange k) (List.nodup_finRange k),
      cubeExp_eq_avg_cubeDeriv P (List.finRange k) (List.nodup_finRange k)]
    congr 1
    refine Finset.sum_congr rfl fun pairs _ => Finset.sum_congr rfl fun ρ _ => ?_
    rw [cubeDeriv_xor_distrib]
    have hFunP : p.eval = (fun r => listXor (fun i => cylInd i r) (List.finRange k)) :=
      funext hPolyXor
    have hZero : cubeDeriv P pairs (List.finRange k) p.eval ρ = false := by
      rw [hFunP]
      exact cubeDeriv_listXor_eq_false P pairs cylInd hIndep ρ (List.finRange k) (fun _ h => h)
    rw [hZero]
    cases cubeDeriv P pairs (List.finRange k) (gipXorAccumFn blocks) ρ <;> rfl
  rw [hCubeEq]
  exact cubeExp_gipXorAccum_eq hk P blocks hIn hInj

lemma one_sub_two_div_pow_lt_one {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (1 - 2 / (2 : ℝ) ^ k) ^ m < 1 := by
  have h2K : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    have : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
    exact_mod_cast this
  have hNonneg : 0 ≤ 1 - 2 / (2 : ℝ) ^ k := by
    have : 2 / (2 : ℝ) ^ k ≤ 1 := (div_le_one (by positivity)).mpr h2K
    linarith
  have hLt1 : 1 - 2 / (2 : ℝ) ^ k < 1 := by
    have : 0 < 2 / (2 : ℝ) ^ k := by positivity
    linarith
  exact pow_lt_one₀ hNonneg hLt1 (by omega)

lemma corrReal_self {n : ℕ} (f : (Fin n → Bool) → Bool) : corrReal f f = 1 := by
  unfold corrReal
  have hSq : ∀ ρ : Fin n → Bool, signBool (f ρ) * signBool (f ρ) = 1 := by
    intro ρ
    rw [← sq, signBool_sq]
  simp only [hSq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hNe : (2 ^ n : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hNe]

/-- **Circuit-Degree & NOF Separator Rigidity (`circuit_degree_nof_rigidity`):**
    Combines `nof_separator_plus_entanglement_bound` with `xorAccum_poly_approx_discrepancy` and
    `genFormula_anf_degree_le_two_pow_depth` to rule out simultaneous small separator/entanglement
    and algebraic degree `< k` (or formula unrolling depth with `2^depth < k`) for any `GenDAG`
    computing `gipXorAccumFn blocks`. -/
theorem circuit_degree_nof_rigidity {m k n s_min : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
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
    s_min + (B + 1) ≤ S.card + GenDAG.sharedWireCount D ∧
      (∀ d < k, ∀ p : MultilinearPolyF2 n, p.hasDegLe d →
        (corrReal (GenDAG.wireFn D 0) p.eval) ^ (2 ^ k) ≤ (1 - 2 / (2 : ℝ) ^ k) ^ m ∧
          p.eval ≠ GenDAG.wireFn D 0) ∧
      k ≤ 2 ^ (rootFormula D).depth := by
  have hJoint := nof_separator_plus_entanglement_bound hk P blocks hIn hInj D hComp S
    hSepCross hResCross hThreshold hFormulaLB hSep hSizeCap
  have hPoly : ∀ d < k, ∀ p : MultilinearPolyF2 n, p.hasDegLe d →
      (corrReal (GenDAG.wireFn D 0) p.eval) ^ (2 ^ k) ≤ (1 - 2 / (2 : ℝ) ^ k) ^ m ∧
        p.eval ≠ GenDAG.wireFn D 0 := by
    intro d hdk p hp
    have hCorr := xorAccum_poly_approx_discrepancy hk hdk P blocks hIn hInj p hp
    rw [← hComp] at hCorr
    refine ⟨hCorr, ?_⟩
    intro hEq
    rw [hEq, corrReal_self, one_pow] at hCorr
    exact (not_le_of_gt (one_sub_two_div_pow_lt_one hm hk)) hCorr
  refine ⟨hJoint, hPoly, ?_⟩
  by_contra hLowDepth
  have hLt : 2 ^ (rootFormula D).depth < k := Nat.lt_of_not_le hLowDepth
  rcases genFormula_anf_degree_le_two_pow_depth (rootFormula D) with ⟨coeff, hDeg, hEval⟩
  let p : MultilinearPolyF2 n := ⟨coeff⟩
  have hp : p.hasDegLe (2 ^ (rootFormula D).depth) := hDeg
  have hNe := (hPoly (2 ^ (rootFormula D).depth) hLt p hp).2
  apply hNe
  ext ρ
  dsimp [MultilinearPolyF2.eval, p]
  rw [hEval ρ, rootFormula_eval]
  cases GenDAG.wireFn D 0 ρ <;> decide

end PolyXorAccumDiscrepancy

end PVsNpLab
