module

public import FormalChem.ChemicalEngineering.MixingVarianceCalibration

/-!
# Monotone inverse iteration for ideal mixing variance

The finite-Péclet stage-count discrepancy decreases strictly. The observed
ideal-model variance therefore determines a monotone fixed-point iteration:
a strict width-one interval can be tightened from both sides while preserving
the unique consistent Péclet number.

The scalar monotonicity is a finite-support analogue of the classical
ratio-of-Laplace-transforms rule (Yang and Tian, arXiv:1803.02513v1,
Theorem 1); their stated nonzero-denominator support hypothesis is not used here.
The proof here
uses the native closed variance formula and the strict hyperbolic sine
inequality. No historical priority claim is made.

## Physical Scope
- The positive Péclet number and closed-closed Danckwerts variance are the
  same idealized dimensionless quantities used by the preceding modules.
- The observation is exactly consistent with the model; this is not noisy
  estimation or a statistical confidence interval.
- Matching a second moment is not matching the entire residence-time density.
- The nested brackets preserve a consistent Péclet number; no rate or
  contraction constant is asserted.
- No extrapolation to open boundaries or nonideal tanks is asserted.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.MixingVarianceIteration

open Set Filter Real
open scoped Topology
open AxialDispersion (closedVariance closedVariance_eq closedVariance_mem_Ioo)
open MixingModelEquivalence (nEq exactStageCount)
open MixingVarianceCalibration (exactStageCount_additive_bounds peclet_of_variance_bounds
  peclet_of_variance_unique)

noncomputable section

/-- Exact additive difference between the real matching stage count and its
leading high-Péclet approximation. -/
def stageGap (p : ℝ) : ℝ := exactStageCount p - nEq p

private theorem variance_identity {p : ℝ} (hp : 0 < p) :
    p * p * closedVariance p = 2 * (p - 1 + exp (-p)) := by
  have h : p * p * closedVariance p = 2 * p - 2 * (1 - exp (-p)) := by
    rw [closedVariance_eq hp]
    field_simp
  linarith only [h]

private theorem variance_denominator_pos {p : ℝ} (hp : 0 < p) :
    0 < p - 1 + exp (-p) := by
  have hv := (closedVariance_mem_Ioo hp).1
  linarith [variance_identity hp, mul_pos (mul_pos hp hp) hv]

/-- Exact elementary expression for the finite-stage discrepancy. -/
theorem stageGap_eq {p : ℝ} (hp : 0 < p) :
    stageGap p = p * (1 - exp (-p)) / (2 * (p - 1 + exp (-p))) := by
  have hv := (closedVariance_mem_Ioo hp).1
  have hd := variance_denominator_pos hp
  have he := variance_identity hp
  unfold stageGap exactStageCount nEq
  field_simp [hv.ne', hd.ne']
  nlinarith only [he]

/-- Derivative in a form whose sign is controlled by the hyperbolic sine bound. -/
theorem stageGap_derivative {p : ℝ} (hp : 0 < p) :
    HasDerivAt stageGap
      ((p ^ 2 * exp (-p) - (1 - exp (-p)) ^ 2) /
        (2 * (p - 1 + exp (-p)) ^ 2)) p := by
  have hd := variance_denominator_pos hp
  have ha : HasDerivAt (fun x : ℝ => 1 - exp (-x)) (exp (-p)) p := by
    simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p).neg.exp
  have hD : HasDerivAt (fun x : ℝ => x - 1 + exp (-x)) (1 - exp (-p)) p := by
    simpa [sub_eq_add_neg] using ((hasDerivAt_id p).sub_const 1).fun_add (hasDerivAt_id p).neg.exp
  have h := ((hasDerivAt_id p).mul ha).div (hD.const_mul 2)
    (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hd.ne')
  apply (h.congr_deriv ?_).congr_of_eventuallyEq
  · filter_upwards [lt_mem_nhds hp] with x hx using stageGap_eq hx
  · dsimp
    field_simp
    ring

/-- The squared hyperbolic-sine inequality gives the strict sign. -/
private theorem stageGap_numerator_neg {p : ℝ} (hp : 0 < p) :
    p ^ 2 * exp (-p) - (1 - exp (-p)) ^ 2 < 0 := by
  have hs := self_lt_sinh_iff.mpr (half_pos hp)
  rw [sinh_eq] at hs
  have hE1 : exp (p / 2) * exp (-(p / 2)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have hE2 : exp (-(p / 2)) * exp (-(p / 2)) = exp (-p) := by
    rw [← exp_add]
    congr 1
    ring
  have hm := mul_lt_mul_of_pos_right hs (exp_pos (-(p / 2)))
  have he : (exp (p / 2) - exp (-(p / 2))) / 2 * exp (-(p / 2)) =
      (1 - exp (-p)) / 2 := by
    rw [show (exp (p / 2) - exp (-(p / 2))) / 2 * exp (-(p / 2)) =
      (exp (p / 2) * exp (-(p / 2)) -
        exp (-(p / 2)) * exp (-(p / 2))) / 2 by ring, hE1, hE2]
  rw [he] at hm
  have hlt : p * exp (-(p / 2)) < 1 - exp (-p) := by linarith
  have hpos : 0 < p * exp (-(p / 2)) := mul_pos hp (exp_pos _)
  have hsq : (p * exp (-(p / 2))) ^ 2 < (1 - exp (-p)) ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hlt)
      (show 0 < (1 - exp (-p)) + p * exp (-(p / 2)) by linarith)]
  rw [mul_pow, show exp (-(p / 2)) ^ 2 = exp (-p) by rw [pow_two, hE2]] at hsq
  exact sub_neg.mpr hsq

/-- The exact additive discrepancy decreases strictly throughout the physical regime. -/
theorem stageGap_strictAnti : StrictAntiOn stageGap (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _) (fun x hx =>
    (stageGap_derivative hx).continuousAt.continuousWithinAt)
  intro x hx
  have hp : 0 < x := interior_subset hx
  rw [(stageGap_derivative hp).deriv]
  exact div_neg_of_neg_of_pos (stageGap_numerator_neg hp)
    (mul_pos (by norm_num) (pow_pos (variance_denominator_pos hp) 2))

/-- One inverse update for an observed dimensionless variance. -/
def inverseStep (v p : ℝ) : ℝ := 2 / v - 2 * stageGap p

/-- Exact derivative of the inverse update, strictly positive for positive Péclet number. -/
theorem inverseStep_derivative (v : ℝ) {p : ℝ} (hp : 0 < p) :
    HasDerivAt (inverseStep v)
      (((1 - exp (-p)) ^ 2 - p ^ 2 * exp (-p)) / (p - 1 + exp (-p)) ^ 2) p ∧
    0 < ((1 - exp (-p)) ^ 2 - p ^ 2 * exp (-p)) / (p - 1 + exp (-p)) ^ 2 := by
  have hd := variance_denominator_pos hp
  constructor
  · unfold inverseStep
    apply ((hasDerivAt_const p (2 / v)).sub ((stageGap_derivative hp).const_mul 2)).congr_deriv
    field_simp
    ring
  · exact div_pos (sub_pos.mpr (sub_neg.mp (stageGap_numerator_neg hp))) (pow_pos hd 2)

/-- The inverse update preserves the order of positive starting guesses. -/
theorem inverseStep_strictMono (v : ℝ) : StrictMonoOn (inverseStep v) (Ioi 0) := by
  intro p hp q hq hpq
  unfold inverseStep
  linarith [stageGap_strictAnti hp hq hpq]

/-- Every positive starting guess maps into the same strict width-one bracket. -/
theorem inverseStep_mem_Ioo (v : ℝ) {p : ℝ} (hp : 0 < p) :
    inverseStep v p ∈ Ioo (2 / v - 2) (2 / v - 1) := by
  have h := exactStageCount_additive_bounds hp
  unfold inverseStep stageGap nEq
  constructor <;> linarith [h.1, h.2]

/-- Positive fixed points are exactly the Péclet numbers consistent with the
observed variance; no extra equilibria are introduced by iteration. -/
theorem inverseStep_fixed_iff {v p : ℝ} (hv : 0 < v) (hp : 0 < p) :
    inverseStep v p = p ↔ closedVariance p = v := by
  constructor
  · intro h
    have hV := (closedVariance_mem_Ioo hp).1
    unfold inverseStep stageGap exactStageCount nEq at h
    have he : 1 / v = 1 / closedVariance p := by
      simp only [div_eq_mul_inv, one_mul] at h ⊢
      linarith
    have hcross := (div_eq_div_iff hv.ne' hV.ne').mp he
    linarith
  · intro h
    unfold inverseStep stageGap exactStageCount nEq
    rw [h]
    ring

/-- Each positive consistent observation has at most one positive fixed point. -/
theorem inverseStep_fixed_unique {v p q : ℝ} (hv : 0 < v) (hp : 0 < p) (hq : 0 < q)
    (h : inverseStep v p = p) (h' : inverseStep v q = q) : p = q :=
  peclet_of_variance_unique hp hq ((inverseStep_fixed_iff hv hp).mp h)
    ((inverseStep_fixed_iff hv hq).mp h')

/-- Initialize the strict width-one bracket, then evaluate both endpoints with
the same inverse map at each step. -/
def inverseBracket (v : ℝ) : ℕ → ℝ × ℝ
  | 0 => (2 / v - 2, 2 / v - 1)
  | n + 1 =>
    (inverseStep v (inverseBracket v n).1, inverseStep v (inverseBracket v n).2)

private theorem lower_endpoint_pos {v : ℝ} (hv : 0 < v) (hv' : v < 1) :
    0 < 2 / v - 2 := by
  have h : (2 : ℝ) < 2 / v := (lt_div_iff₀ hv).mpr (by linarith)
  linarith

/-- Every finite bracket keeps a consistent Péclet number strictly inside. -/
theorem inverseBracket_contains {v p : ℝ} (hp : 0 < p) (hv : closedVariance p = v) :
    ∀ n : ℕ, 0 < (inverseBracket v n).1 ∧
      (inverseBracket v n).1 < p ∧ p < (inverseBracket v n).2 := by
  have hv0 : 0 < v := hv ▸ (closedVariance_mem_Ioo hp).1
  have hv1 : v < 1 := hv ▸ (closedVariance_mem_Ioo hp).2
  have hL := lower_endpoint_pos hv0 hv1
  have hfix := (inverseStep_fixed_iff hv0 hp).mpr hv
  have hb := peclet_of_variance_bounds hp hv
  intro n
  induction n with
  | zero => exact ⟨hL, hb.1, hb.2⟩
  | succ n ih =>
    change 0 < inverseStep v (inverseBracket v n).1 ∧
      inverseStep v (inverseBracket v n).1 < p ∧ p < inverseStep v (inverseBracket v n).2
    have hUpper : 0 < (inverseBracket v n).2 := hp.trans ih.2.2
    have hleft := inverseStep_strictMono v ih.1 hp ih.2.1
    have hright := inverseStep_strictMono v hp hUpper ih.2.2
    rw [hfix] at hleft hright
    exact ⟨hL.trans (inverseStep_mem_Ioo v ih.1).1, hleft, hright⟩

/-- Each endpoint moves strictly inward at every step. This is an exact
nested-bracket certificate, without an asserted contraction constant. -/
theorem inverseBracket_nested {v p : ℝ} (hp : 0 < p) (hv : closedVariance p = v) :
    ∀ n : ℕ, (inverseBracket v n).1 < (inverseBracket v (n + 1)).1 ∧
      (inverseBracket v (n + 1)).2 < (inverseBracket v n).2 := by
  have hv0 : 0 < v := hv ▸ (closedVariance_mem_Ioo hp).1
  have hv1 : v < 1 := hv ▸ (closedVariance_mem_Ioo hp).2
  have hL := lower_endpoint_pos hv0 hv1
  have hb := inverseBracket_contains hp hv
  intro n
  induction n with
  | zero =>
    change 2 / v - 2 < inverseStep v (2 / v - 2) ∧
      inverseStep v (2 / v - 1) < 2 / v - 1
    have hU : 0 < 2 / v - 1 := by linarith
    exact ⟨(inverseStep_mem_Ioo v hL).1, (inverseStep_mem_Ioo v hU).2⟩
  | succ n ih =>
    change inverseStep v (inverseBracket v n).1 <
      inverseStep v (inverseBracket v (n + 1)).1 ∧
      inverseStep v (inverseBracket v (n + 1)).2 < inverseStep v (inverseBracket v n).2
    exact ⟨inverseStep_strictMono v (hb n).1 (hb (n + 1)).1 ih.1,
      inverseStep_strictMono v (hp.trans (hb (n + 1)).2.2) (hp.trans (hb n).2.2) ih.2⟩

end

end FormalChem.ChemicalEngineering.MixingVarianceIteration
