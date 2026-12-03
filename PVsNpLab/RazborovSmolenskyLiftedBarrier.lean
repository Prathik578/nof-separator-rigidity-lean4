import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import PVsNpLab.AlgebraicDegreeNOFCollapse

/-!
Copyright (c) 2026 Prathik Naidu. All rights reserved.
Released under Apache 2.0 license.

# Razborov–Smolensky Lifted Probabilistic Polynomial Barrier (Module #27)

Builds on `PVsNpLab.AlgebraicDegreeNOFCollapse` (Module #26) and `PVsNpLab.NOFSeparatorRigidity`
(Module #25) to lift deterministic low-degree polynomial discrepancy bounds to probabilistic
polynomial distributions (`ProbPolyF2`):

1. **Probabilistic `ZMod 2` Polynomials (`ProbabilisticPolyApprox`):**
   - `ProbPolyF2 n d`: finite probability distribution over `MultilinearPolyF2 n` of degree `≤ d`.
   - `pointError`, `avgError`, `errReal`, `ProbApproximates`.
   - `prob_approx_error`: relates worst-case pointwise error `≤ ε` to average error `avgError D f ≤ ε`
     and expands `avgError D f = ∑ p ∈ D.support, D.weight p * errReal p.eval f`.
   - `avg_poly_discrepancy_from_prob_approx`: if `ProbApproximates D f ε` with `ε < 1 / 2`, then
     some polynomial `p ∈ D.support` achieves positive-weight correlation `1 - 2 * ε ≤ corrReal f p.eval`.
2. **Probabilistic Degree Lower Bounds on `xorAccum` (`XorAccumProbPolyLowerBound`):**
   - `xorAccum_prob_poly_lower_bound`: any `ProbPolyF2 n d` approximating `gipXorAccumFn blocks`
     over `m` disjoint `k`-party `AND_k` blocks with error `ε < 1 / 2` and
     `(1 - 2 / (2 : ℝ) ^ k) ^ m < (1 - 2 * ε) ^ (2 ^ k)` (equivalently
     `ε < 1 / 2 - ((1 - 2 / (2 : ℝ) ^ k) ^ m) ^ ((2 ^ k : ℝ)⁻¹) / 2`) must have degree `k ≤ d`.
   - `xorAccum_prob_poly_lower_bound_scaled`: over `m * 2 ^ k` blocks, error
     `ε < 1 / 2 - (1 - 2 / (2 : ℝ) ^ k) ^ m / 2` directly forces `k ≤ d`.
   - `secretShare_xorAccum_prob_poly_obstruction`: couples `xorAccum_prob_poly_lower_bound`
     with `secretShareLift_forehead_survives` to block both low-degree probabilistic approximations
     and `≤ t`-coordinate bit-fixing shortcuts.
-/

namespace PVsNpLab

section ProbabilisticPolyApprox

/-- Finite probability distribution over multilinear `ZMod 2` polynomials of degree `≤ d`. -/
structure ProbPolyF2 (n d : ℕ) where
  support : Finset (MultilinearPolyF2 n)
  weight : MultilinearPolyF2 n → ℝ
  hNonneg : ∀ p, 0 ≤ weight p
  hSumOne : ∑ p ∈ support, weight p = 1
  hDeg : ∀ p ∈ support, p.hasDegLe d

/-- Pointwise error probability `Pr_{p ~ D}[p(ρ) ≠ f(ρ)]` at input `ρ`. -/
noncomputable def pointError {n d : ℕ} (D : ProbPolyF2 n d)
    (f : (Fin n → Bool) → Bool) (ρ : Fin n → Bool) : ℝ :=
  ∑ p ∈ D.support, if p.eval ρ ≠ f ρ then D.weight p else 0

/-- Deterministic Boolean disagreement fraction `Pr_ρ[g(ρ) ≠ f(ρ)]`. -/
noncomputable def errReal {n : ℕ} (g f : (Fin n → Bool) → Bool) : ℝ :=
  ((2 ^ n : ℝ)⁻¹) * ∑ ρ : Fin n → Bool, if g ρ ≠ f ρ then (1 : ℝ) else 0

/-- Average error `E_ρ[Pr_{p ~ D}[p(ρ) ≠ f(ρ)]]` over uniform `ρ`. -/
noncomputable def avgError {n d : ℕ} (D : ProbPolyF2 n d)
    (f : (Fin n → Bool) → Bool) : ℝ :=
  ((2 ^ n : ℝ)⁻¹) * ∑ ρ : Fin n → Bool, pointError D f ρ

/-- Probabilistic polynomial `D` approximates `f` with pointwise error at most `ε`. -/
def ProbApproximates {n d : ℕ} (D : ProbPolyF2 n d)
    (f : (Fin n → Bool) → Bool) (ε : ℝ) : Prop :=
  ∀ ρ : Fin n → Bool, pointError D f ρ ≤ ε

/-- **Probabilistic Error Decomposition (`prob_approx_error`):**
    Pointwise approximation `ProbApproximates D f ε` implies `avgError D f ≤ ε`, and `avgError`
    equals the `D.weight`-weighted average of `errReal p.eval f`. -/
theorem prob_approx_error {n d : ℕ} (D : ProbPolyF2 n d)
    (f : (Fin n → Bool) → Bool) (ε : ℝ) (hApprox : ProbApproximates D f ε) :
    avgError D f ≤ ε ∧ avgError D f = ∑ p ∈ D.support, D.weight p * errReal p.eval f := by
  have hAvgLe : avgError D f ≤ ε := by
    unfold avgError
    have hSum : ∑ ρ : Fin n → Bool, pointError D f ρ ≤ ∑ _ρ : Fin n → Bool, ε :=
      Finset.sum_le_sum fun ρ _ => hApprox ρ
    have hCard : ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) = (2 ^ n : ℝ) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      push_cast
      rfl
    have hTwoN : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    calc
      ((2 ^ n : ℝ)⁻¹) * ∑ ρ : Fin n → Bool, pointError D f ρ
          ≤ ((2 ^ n : ℝ)⁻¹) * ∑ _ρ : Fin n → Bool, ε :=
            mul_le_mul_of_nonneg_left hSum (by positivity)
      _ = ((2 ^ n : ℝ)⁻¹) * ((2 ^ n : ℝ) * ε) := by
            rw [Finset.sum_const, nsmul_eq_mul, hCard]
      _ = ε := by field_simp [hTwoN.ne']
  have hSwap : avgError D f = ∑ p ∈ D.support, D.weight p * errReal p.eval f := by
    unfold avgError pointError errReal
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hTerm : ∀ ρ : Fin n → Bool,
        (if p.eval ρ ≠ f ρ then D.weight p else 0) =
          D.weight p * (if p.eval ρ ≠ f ρ then (1 : ℝ) else 0) := by
      intro ρ
      by_cases h : p.eval ρ ≠ f ρ <;> simp [h]
    simp_rw [hTerm, ← Finset.mul_sum]
    ring
  exact ⟨hAvgLe, hSwap⟩

lemma corrReal_eq_one_sub_two_mul_errReal {n : ℕ} (f g : (Fin n → Bool) → Bool) :
    corrReal f g = 1 - 2 * errReal g f := by
  unfold corrReal errReal
  have hPt : ∀ ρ : Fin n → Bool,
      signBool (f ρ) * signBool (g ρ) = 1 - 2 * (if g ρ ≠ f ρ then (1 : ℝ) else 0) := by
    intro ρ
    cases hf : f ρ <;> cases hg : g ρ <;> norm_num [signBool]
  simp_rw [hPt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [← Finset.mul_sum]
  push_cast
  have hNe : (2 ^ n : ℝ) ≠ 0 := by positivity
  field_simp [hNe]

/-- **Razborov–Smolensky Averaging (`avg_poly_discrepancy_from_prob_approx`):**
    If a degree-`≤ d` distribution `D` approximates `f` with error `ε < 1 / 2`, then there exists
    a deterministic polynomial `p ∈ D.support` (with `0 < D.weight p`) achieving
    `1 - 2 * ε ≤ corrReal f p.eval` (in particular, `0 < corrReal f p.eval`). -/
theorem avg_poly_discrepancy_from_prob_approx {n d : ℕ} (D : ProbPolyF2 n d)
    (f : (Fin n → Bool) → Bool) (ε : ℝ)
    (hApprox : ProbApproximates D f ε) (hEps : ε < 1 / 2) :
    ∃ p ∈ D.support, 0 < D.weight p ∧ p.hasDegLe d ∧
      1 - 2 * ε ≤ corrReal f p.eval ∧ 0 < corrReal f p.eval := by
  rcases prob_approx_error D f ε hApprox with ⟨hAvgLe, hAvgEq⟩
  have hAvgCorr : 1 - 2 * ε ≤ ∑ p ∈ D.support, D.weight p * corrReal f p.eval := by
    have hId : ∑ p ∈ D.support, D.weight p * corrReal f p.eval = 1 - 2 * avgError D f := by
      simp_rw [corrReal_eq_one_sub_two_mul_errReal, mul_sub, mul_one, Finset.sum_sub_distrib,
        D.hSumOne, ← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, ← Finset.mul_sum, ← hAvgEq]
    linarith
  have hExPos : ∃ p₀ ∈ D.support, 0 < D.weight p₀ := by
    by_contra hNone
    push Not at hNone
    have hZero : ∑ p ∈ D.support, D.weight p = 0 :=
      Finset.sum_eq_zero fun p hp => le_antisymm (hNone p hp) (D.hNonneg p)
    linarith [D.hSumOne]
  rcases hExPos with ⟨p₀, hp₀Mem, hp₀Pos⟩
  by_contra hAllSmall
  push Not at hAllSmall
  have hLt : ∀ p ∈ D.support,
      D.weight p * corrReal f p.eval ≤ D.weight p * (1 - 2 * ε) := by
    intro p hp
    by_cases hPos : 0 < D.weight p
    · have hC : corrReal f p.eval < 1 - 2 * ε := by
        by_contra hGe
        have hLe := hAllSmall p hp hPos (D.hDeg p hp) (not_lt.mp hGe)
        linarith
      exact mul_le_mul_of_nonneg_left hC.le (D.hNonneg p)
    · have hZero : D.weight p = 0 := le_antisymm (not_lt.mp hPos) (D.hNonneg p)
      simp [hZero]
  have hStrictP₀ : D.weight p₀ * corrReal f p₀.eval < D.weight p₀ * (1 - 2 * ε) := by
    have hC : corrReal f p₀.eval < 1 - 2 * ε := by
      by_contra hGe
      have hLe := hAllSmall p₀ hp₀Mem hp₀Pos (D.hDeg p₀ hp₀Mem) (not_lt.mp hGe)
      linarith
    exact mul_lt_mul_of_pos_left hC hp₀Pos
  have hSumLt : ∑ p ∈ D.support, D.weight p * corrReal f p.eval <
      ∑ p ∈ D.support, D.weight p * (1 - 2 * ε) :=
    Finset.sum_lt_sum hLt ⟨p₀, hp₀Mem, hStrictP₀⟩
  have hRhs : ∑ p ∈ D.support, D.weight p * (1 - 2 * ε) = 1 - 2 * ε := by
    rw [← Finset.sum_mul, D.hSumOne, one_mul]
  linarith

end ProbabilisticPolyApprox

section XorAccumProbPolyLowerBound

/-- **Probabilistic Polynomial Degree Lower Bound (`xorAccum_prob_poly_lower_bound`):**
    Any degree-`≤ d` distribution `D : ProbPolyF2 n d` approximating `gipXorAccumFn blocks`
    with error `ε < 1 / 2` beating the BNS threshold `(1 - 2 / 2^k)^m < (1 - 2*ε)^(2^k)`
    (equivalently `ε < 1 / 2 - ((1 - 2 / 2^k)^m)^((2^k)⁻¹) / 2`) must satisfy `k ≤ d`. -/
theorem xorAccum_prob_poly_lower_bound {m k n d : ℕ} (hk : 1 ≤ k)
    (P : NOFPartition n k) (blocks : Fin m → Fin k → Fin n)
    (hIn : ∀ j i, blocks j i ∈ P.parts i)
    (hInj : ∀ i : Fin k, Function.Injective (fun j => blocks j i))
    (D : ProbPolyF2 n d) {ε : ℝ}
    (hApprox : ProbApproximates D (gipXorAccumFn blocks) ε)
    (hEps : ε < 1 / 2)
    (hBeat : (1 - 2 / (2 : ℝ) ^ k) ^ m < (1 - 2 * ε) ^ (2 ^ k)) :
    k ≤ d := by
  by_contra hLt
  have hdk : d < k := Nat.lt_of_not_le hLt
  rcases avg_poly_discrepancy_from_prob_approx D (gipXorAccumFn blocks) ε hApprox hEps with
    ⟨p, _, _, hpDeg, hCorrGe, _⟩
  have hDisc := xorAccum_poly_approx_discrepancy hk hdk P blocks hIn hInj p hpDeg
  have hNonneg : 0 ≤ 1 - 2 * ε := by linarith
  have hPowGe : (1 - 2 * ε) ^ (2 ^ k) ≤ (corrReal (gipXorAccumFn blocks) p.eval) ^ (2 ^ k) :=
    pow_le_pow_left₀ hNonneg hCorrGe (2 ^ k)
  linarith

/-- Root-form equivalence: `ε < 1 / 2 - ((1 - 2 / 2^k)^m)^((2^k)⁻¹) / 2` implies
    `(1 - 2 / 2^k)^m < (1 - 2 * ε)^(2^k)`, hence `k ≤ d`. -/
theorem xorAccum_prob_poly_lower_bound_root {m k n d : ℕ} (hk : 1 ≤ k)
    (P : NOFPartition n k) (blocks : Fin m → Fin k → Fin n)
    (hIn : ∀ j i, blocks j i ∈ P.parts i)
    (hInj : ∀ i : Fin k, Function.Injective (fun j => blocks j i))
    (D : ProbPolyF2 n d) {ε : ℝ}
    (hApprox : ProbApproximates D (gipXorAccumFn blocks) ε)
    (hEps : ε < 1 / 2 - (((1 - 2 / (2 : ℝ) ^ k) ^ m) ^ ((2 ^ k : ℝ)⁻¹)) / 2) :
    k ≤ d := by
  have h2K : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    have : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
    exact_mod_cast this
  have hBaseNonneg : 0 ≤ 1 - 2 / (2 : ℝ) ^ k := by
    have : 2 / (2 : ℝ) ^ k ≤ 1 := (div_le_one (by positivity)).mpr h2K
    linarith
  have hRootNonneg : 0 ≤ ((1 - 2 / (2 : ℝ) ^ k) ^ m) ^ ((2 ^ k : ℝ)⁻¹) :=
    Real.rpow_nonneg (pow_nonneg hBaseNonneg m) _
  have hEpsHalf : ε < 1 / 2 := by linarith
  have hRootLt : ((1 - 2 / (2 : ℝ) ^ k) ^ m) ^ ((2 ^ k : ℝ)⁻¹) < 1 - 2 * ε := by linarith
  have hPowLt := pow_lt_pow_left₀ hRootLt hRootNonneg (by positivity : 2 ^ k ≠ 0)
  have hRpowId : (((1 - 2 / (2 : ℝ) ^ k) ^ m) ^ ((2 ^ k : ℝ)⁻¹)) ^ (2 ^ k) =
      (1 - 2 / (2 : ℝ) ^ k) ^ m := by
    rw [← Real.rpow_natCast (((1 - 2 / (2 : ℝ) ^ k) ^ m) ^ ((2 ^ k : ℝ)⁻¹)) (2 ^ k),
      ← Real.rpow_mul (pow_nonneg hBaseNonneg m)]
    push_cast
    have hNe : (2 ^ k : ℝ) ≠ 0 := by positivity
    rw [inv_mul_cancel₀ hNe, Real.rpow_one]
  rw [hRpowId] at hPowLt
  exact xorAccum_prob_poly_lower_bound hk P blocks hIn hInj D hApprox hEpsHalf hPowLt

/-- **Scaled `(m * 2 ^ k)`-Block Probabilistic Polynomial Lower Bound (`xorAccum_prob_poly_lower_bound_scaled`):**
    Over `m * 2 ^ k` disjoint `k`-party `AND_k` blocks, ANY degree-`≤ d` distribution
    approximating `xorAccum` with error `ε < 1 / 2 - (1 - 2 / (2 : ℝ) ^ k) ^ m / 2` must have
    degree `k ≤ d`. -/
theorem xorAccum_prob_poly_lower_bound_scaled {m k n d : ℕ} (hk : 1 ≤ k)
    (P : NOFPartition n k) (blocks : Fin (m * 2 ^ k) → Fin k → Fin n)
    (hIn : ∀ j i, blocks j i ∈ P.parts i)
    (hInj : ∀ i : Fin k, Function.Injective (fun j => blocks j i))
    (D : ProbPolyF2 n d) {ε : ℝ}
    (hApprox : ProbApproximates D (gipXorAccumFn blocks) ε)
    (hEps : ε < 1 / 2 - (1 - 2 / (2 : ℝ) ^ k) ^ m / 2) :
    k ≤ d := by
  have h2K : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    have : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
    exact_mod_cast this
  have hBaseNonneg : 0 ≤ 1 - 2 / (2 : ℝ) ^ k := by
    have : 2 / (2 : ℝ) ^ k ≤ 1 := (div_le_one (by positivity)).mpr h2K
    linarith
  have hPowNonneg : 0 ≤ (1 - 2 / (2 : ℝ) ^ k) ^ m := pow_nonneg hBaseNonneg m
  have hEpsHalf : ε < 1 / 2 := by linarith
  have hDeltaLt : (1 - 2 / (2 : ℝ) ^ k) ^ m < 1 - 2 * ε := by linarith
  have hPowLt := pow_lt_pow_left₀ hDeltaLt hPowNonneg (by positivity : 2 ^ k ≠ 0)
  rw [← pow_mul] at hPowLt
  exact xorAccum_prob_poly_lower_bound hk P blocks hIn hInj D hApprox hEpsHalf hPowLt

/-- **Joint Razborov–Smolensky & `secretShareLift` Obstruction:**
    Simultaneously rules out probabilistic degree-`< k` approximations to `xorAccum` AND
    `≤ t`-coordinate shortcuts on `secretShareLift`. -/
theorem secretShare_xorAccum_prob_poly_obstruction {m k n d t B : ℕ} (hk : 1 ≤ k)
    (P : NOFPartition n k) (blocks : Fin (m * 2 ^ k) → Fin k → Fin n)
    (hIn : ∀ j i, blocks j i ∈ P.parts i)
    (hInj : ∀ i : Fin k, Function.Injective (fun j => blocks j i))
    (D : ProbPolyF2 n d) {ε : ℝ}
    (hApprox : ProbApproximates D (gipXorAccumFn blocks) ε)
    (hEps : ε < 1 / 2 - (1 - 2 / (2 : ℝ) ^ k) ^ m / 2)
    (Y₀ N₀ : Finset (Fin B → Bool)) (hY : Y₀.Nonempty) (hN : N₀.Nonempty)
    (S : Finset (Fin (t + 1) × Fin B)) (hS : S.card ≤ t)
    (val : Fin (t + 1) × Fin B → Bool) :
    k ≤ d ∧
      ((∃ y ∈ secretShareLift t B Y₀, ∀ a ∈ S, y a = val a) ∧
       (∃ x ∈ secretShareLift t B N₀, ∀ a ∈ S, x a = val a)) :=
  ⟨xorAccum_prob_poly_lower_bound_scaled hk P blocks hIn hInj D hApprox hEps,
    secretShareLift_forehead_survives Y₀ N₀ hY hN S hS val⟩

end XorAccumProbPolyLowerBound

end PVsNpLab
