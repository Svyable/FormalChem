module

public import FormalChem.ChemicalEngineering.MixingModelEquivalence

/-!
# Sharp additive calibration of ideal mixing-model variance

The real tanks-in-series count matching the closed-closed dispersion variance
differs from the leading high-Péclet count by strictly between one half and one
stage. Both constants are sharp. Equivalently, the measured normalized variance
gives a strict width-one bracket for its consistent positive Péclet number.
This is a consequence of the native variance formula; no new reactor model is
introduced.

Reference: H. S. Fogler, *Elements of Chemical Reaction Engineering*, 5th ed.
(2016), chapter 16 and companion web chapter 18, §18.4. The variance and
its derivative/monotonicity are reused from the native AxialDispersion module.
No historical priority claim is made.

## Physical Scope
- The closed-closed Danckwerts variance is normalized by the squared mean
  residence time; the Péclet number is positive.
- Exact real variance matching is not an integer stage realization or equality
  of residence-time densities.
- The inversion bracket assumes the observation equals the model variance;
  it is not a statistical confidence interval or a noise estimate.
- No extrapolation to open boundaries or nonideal tanks is asserted.
- The limiting constants describe the ideal model, not experimental error.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.MixingVarianceCalibration

open Set Filter Real
open scoped Topology
open AxialDispersion (closedVariance closedVariance_eq closedVariance_mem_Ioo
  closedVariance_derivative closedVariance_strictAnti closedVariance_at_zero)
open MixingModelEquivalence (nEq exactStageCount peclet_mul_closedVariance_atTop)

noncomputable section

private theorem exp_remainder_pos {p : ℝ} (hp : 0 < p) :
    0 < 1 - (p + 1) * exp (-p) := by
  rw [exp_neg, ← div_eq_mul_inv]
  exact sub_pos.mpr ((div_lt_one (exp_pos _)).mpr (add_one_lt_exp hp.ne'))

/-- Recover the numerator sign from the existing negative variance derivative,
without a second monotonicity proof for the reactor model. -/
private theorem variance_remainder_pos {p : ℝ} (hp : 0 < p) :
    0 < p - 2 + (p + 2) * exp (-p) := by
  obtain ⟨v, hv, hd⟩ := closedVariance_derivative hp
  have h := ((hasDerivAt_const p (2 : ℝ)).div (hasDerivAt_id p) hp.ne').sub
    ((((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p).neg.exp).const_mul 2).div
      ((hasDerivAt_id p).pow 2) (pow_ne_zero _ hp.ne'))
  have hd' : HasDerivAt closedVariance
      (-2 * (p - 2 + (p + 2) * exp (-p)) / p ^ 3) p := by
    apply (h.congr_deriv ?_).congr_of_eventuallyEq
    · filter_upwards [lt_mem_nhds hp] with x hx using closedVariance_eq hx
    · dsimp
      field_simp
      ring
  have hn : -2 * (p - 2 + (p + 2) * exp (-p)) / p ^ 3 < 0 := by
    rw [← hd'.deriv, hd.deriv]
    exact hv
  have hm := (div_lt_iff₀ (pow_pos hp 3)).mp hn
  linarith

/-- The exact finite-Péclet real stage count exceeds its leading approximation
by more than half a stage but less than one stage. -/
theorem exactStageCount_additive_bounds {p : ℝ} (hp : 0 < p) :
    p / 2 + 1 / 2 < exactStageCount p ∧ exactStageCount p < p / 2 + 1 := by
  have hv := (closedVariance_mem_Ioo hp).1
  have hl : 0 < 1 - (p / 2 + 1 / 2) * closedVariance p := by
    calc
      0 < (1 - (p + 1) * exp (-p)) / p ^ 2 :=
        div_pos (exp_remainder_pos hp) (pow_pos hp 2)
      _ = 1 - (p / 2 + 1 / 2) * closedVariance p := by
        rw [closedVariance_eq hp]
        field_simp
        ring
  have hu : 0 < (p / 2 + 1) * closedVariance p - 1 := by
    calc
      0 < (p - 2 + (p + 2) * exp (-p)) / p ^ 2 :=
        div_pos (variance_remainder_pos hp) (pow_pos hp 2)
      _ = (p / 2 + 1) * closedVariance p - 1 := by
        rw [closedVariance_eq hp]
        field_simp
        ring
  unfold exactStageCount
  exact ⟨(lt_div_iff₀ hv).mpr (sub_pos.mp hl), (div_lt_iff₀ hv).mpr (sub_pos.mp hu)⟩

/-- The additive discrepancy approaches one half at infinite Péclet number. -/
theorem exactStageCount_sub_nEq_atTop :
    Tendsto (fun p : ℝ => exactStageCount p - nEq p) atTop (𝓝 (1 / 2 : ℝ)) := by
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    Real.tendsto_exp_neg_atTop_nhds_zero).div peclet_mul_closedVariance_atTop
    (by norm_num : (2 : ℝ) ≠ 0)
  apply (show Tendsto _ _ (𝓝 (1 / 2 : ℝ)) by simpa using h).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  have hv := (closedVariance_mem_Ioo hp).1
  unfold exactStageCount nEq
  have hV : p * p * closedVariance p = 2 * p - 2 * (1 - exp (-p)) := by
    rw [closedVariance_eq hp]
    field_simp
  change (1 - exp (-p)) / (p * closedVariance p) = 1 / closedVariance p - p / 2
  field_simp [hp.ne', hv.ne']
  nlinarith only [hV]

/-- The additive discrepancy approaches one stage from the positive side of zero. -/
theorem exactStageCount_sub_nEq_at_zero :
    Tendsto (fun p : ℝ => exactStageCount p - nEq p) (𝓝[>] 0) (𝓝 1) := by
  have hid : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) :=
    continuous_id.continuousAt.continuousWithinAt
  have h := (closedVariance_at_zero.inv₀ one_ne_zero).sub (hid.div_const 2)
  simpa [exactStageCount, nEq, one_div] using h

/-- No larger uniform lower additive bound is possible. -/
theorem lower_additive_constant_le {c : ℝ}
    (h : ∀ p : ℝ, 0 < p → p / 2 + c ≤ exactStageCount p) : c ≤ 1 / 2 := by
  apply ge_of_tendsto exactStageCount_sub_nEq_atTop
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  unfold nEq
  linarith [h p hp]

/-- No smaller uniform upper additive bound is possible. -/
theorem upper_additive_constant_ge {c : ℝ}
    (h : ∀ p : ℝ, 0 < p → exactStageCount p ≤ p / 2 + c) : 1 ≤ c := by
  apply le_of_tendsto exactStageCount_sub_nEq_at_zero
  filter_upwards [self_mem_nhdsWithin] with p hp
  unfold nEq
  linarith [h p hp]

/-- An observation equal to the ideal normalized variance determines a strict
width-one bracket for the positive Péclet number. -/
theorem peclet_of_variance_bounds {p v : ℝ} (hp : 0 < p) (hv : closedVariance p = v) :
    2 / v - 2 < p ∧ p < 2 / v - 1 := by
  have h := exactStageCount_additive_bounds hp
  unfold exactStageCount at h
  rw [hv] at h
  simp only [div_eq_mul_inv, one_mul] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- Two consistent positive Péclet numbers cannot have the same normalized variance. -/
theorem peclet_of_variance_unique {p q v : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpv : closedVariance p = v) (hqv : closedVariance q = v) : p = q := by
  rcases lt_trichotomy p q with h | h | h
  · have ht := closedVariance_strictAnti hp hq h
    linarith
  · exact h
  · have ht := closedVariance_strictAnti hq hp h
    linarith

end

end FormalChem.ChemicalEngineering.MixingVarianceCalibration
