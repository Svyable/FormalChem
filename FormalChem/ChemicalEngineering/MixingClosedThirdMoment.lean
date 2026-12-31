module

public import FormalChem.ChemicalEngineering.MixingThirdMoment
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Closed third balance and exact three-moment model ambiguity

The native closed reactor balances determine the third central outlet moment.
Combined with the distinct open moment curves, this reveals a limitation:
although the two open labels are separated by three ideal moments, the closed
label can match each open label at some positive Péclet number and a different
nominal time scale.

These are consequences of the declared steady balance models; no arbitrary
transient PDE moment exchange, first-passage interpretation, empirical
identification, or unique crossing count is asserted.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.MixingClosedThirdMoment

open Set Real
open AxialDispersion (MomentBalance closedVariance closedVariance_eq closedVariance_mem_Ioo)
open MixingMomentModels (Matches cvSquared cvSquared_closed normalizedMean normalizedVariance
  normalizedMean_pos matches_iff)
open MixingThirdMoment (centralThird residentThird fluxThird residentNormalizedThird
  fluxNormalizedThird resident_shape flux_shape third_shape_separation)

noncomputable section

/-- The explicit polynomial plus exponential-polynomial profile on the reactor interval. -/
def closedProfile (p a b c d A B C x : ℝ) : ℝ :=
  a * x ^ 3 + b * x ^ 2 + c * x + d +
    (A * x ^ 2 + B * x + C) * exp (p * (x - 1))

private theorem polynomial_deriv (a b c d x : ℝ) :
    HasDerivAt (fun y : ℝ => a * y ^ 3 + b * y ^ 2 + c * y + d)
      (3 * a * x ^ 2 + 2 * b * x + c) x := by
  apply ((((((hasDerivAt_id x).pow 3).const_mul a).add
    (((hasDerivAt_id x).pow 2).const_mul b)).add
      ((hasDerivAt_id x).const_mul c)).add_const d).congr_deriv
  simp only [id_eq]
  ring

private theorem quadratic_deriv (a b c x : ℝ) :
    HasDerivAt (fun y : ℝ => a * y ^ 2 + b * y + c) (2 * a * x + b) x := by
  apply (((((hasDerivAt_id x).pow 2).const_mul a).add
      ((hasDerivAt_id x).const_mul b)).add_const c).congr_deriv
  simp only [id_eq]
  ring

private theorem closedProfile_deriv (p a b c d A B C x : ℝ) :
    HasDerivAt (closedProfile p a b c d A B C)
      (3 * a * x ^ 2 + 2 * b * x + c +
        (2 * A * x + B + p * (A * x ^ 2 + B * x + C)) * exp (p * (x - 1))) x := by
  apply ((polynomial_deriv a b c d x).add ((quadratic_deriv A B C x).mul
    (((hasDerivAt_id x).sub_const 1).const_mul p).exp)).congr_deriv
  dsimp
  ring

/-- Closed first concentration moment. -/
def firstConcentration (p : ℝ) : ℝ → ℝ := closedProfile p 0 0 1 p⁻¹ 0 0 (-p⁻¹)
/-- Closed first flux moment. -/
def firstFlux (p : ℝ) : ℝ → ℝ := closedProfile p 0 0 1 0 0 0 0

/-- Closed second concentration moment. -/
def secondConcentration (p : ℝ) : ℝ → ℝ :=
  closedProfile p 0 1 (4 * p⁻¹) ((4 + 2 * exp (-p)) * p⁻¹ ^ 2)
    0 (2 * p⁻¹) (-4 * p⁻¹ - 6 * p⁻¹ ^ 2)
/-- Closed second flux moment with the inlet integration constant. -/
def secondFlux (p : ℝ) : ℝ → ℝ :=
  closedProfile p 0 1 (2 * p⁻¹) (2 * p⁻¹ ^ 2 * exp (-p)) 0 0 (-2 * p⁻¹ ^ 2)

/-- Closed third concentration moment. -/
def thirdConcentration (p : ℝ) : ℝ → ℝ :=
  closedProfile p 1 (9 * p⁻¹) ((30 + 6 * exp (-p)) * p⁻¹ ^ 2)
    ((12 * p⁻¹ ^ 2 + 24 * p⁻¹ ^ 3) * exp (-p) + (30 + 6 * exp (-p)) * p⁻¹ ^ 3)
    (-3 * p⁻¹) (12 * p⁻¹ + 24 * p⁻¹ ^ 2)
    (-12 * p⁻¹ - 48 * p⁻¹ ^ 2 - (54 + 6 * exp (-p)) * p⁻¹ ^ 3)
/-- Closed third conservative flux moment. -/
def thirdFlux (p : ℝ) : ℝ → ℝ :=
  closedProfile p 1 (6 * p⁻¹) ((12 + 6 * exp (-p)) * p⁻¹ ^ 2)
    ((12 * p⁻¹ ^ 2 + 24 * p⁻¹ ^ 3) * exp (-p))
    0 (6 * p⁻¹ ^ 2) (-12 * p⁻¹ ^ 2 - 24 * p⁻¹ ^ 3)

/-- Explicit first native closed balance. -/
theorem first_solves {p : ℝ} (hp : 0 < p) :
    MomentBalance p (fun _ => 1) (firstConcentration p) (firstFlux p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x _
    apply (closedProfile_deriv _ _ _ _ _ _ _ _ x).hasDerivWithinAt.congr_deriv
    simp only [firstConcentration, firstFlux, closedProfile]
    field_simp [hp.ne']
    ring
  · intro x _
    apply (closedProfile_deriv _ _ _ _ _ _ _ _ x).hasDerivWithinAt.congr_deriv
    ring
  · simp [firstFlux, closedProfile]
  · simp [firstConcentration, firstFlux, closedProfile]

/-- Explicit second native closed balance with twice the first concentration as source. -/
theorem second_solves {p : ℝ} (hp : 0 < p) :
    MomentBalance p (fun x => 2 * firstConcentration p x)
      (secondConcentration p) (secondFlux p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x _
    apply (closedProfile_deriv _ _ _ _ _ _ _ _ x).hasDerivWithinAt.congr_deriv
    simp only [secondConcentration, secondFlux, closedProfile]
    field_simp [hp.ne']
    ring
  · intro x _
    apply (closedProfile_deriv _ _ _ _ _ _ _ _ x).hasDerivWithinAt.congr_deriv
    simp only [firstConcentration, closedProfile]
    field_simp [hp.ne']
    ring
  · simp [secondFlux, closedProfile]
  · simp [secondConcentration, secondFlux, closedProfile] <;> ring

/-- Explicit third native closed balance, including both boundary conditions. -/
theorem third_solves {p : ℝ} (hp : 0 < p) :
    MomentBalance p (fun x => 3 * secondConcentration p x)
      (thirdConcentration p) (thirdFlux p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x _
    apply (closedProfile_deriv _ _ _ _ _ _ _ _ x).hasDerivWithinAt.congr_deriv
    simp only [thirdConcentration, thirdFlux, closedProfile]
    field_simp [hp.ne']
    ring
  · intro x _
    apply (closedProfile_deriv _ _ _ _ _ _ _ _ x).hasDerivWithinAt.congr_deriv
    simp only [secondConcentration, closedProfile]
    field_simp [hp.ne']
    ring
  · simp [thirdFlux, closedProfile]; ring
  · simp [thirdConcentration, thirdFlux, closedProfile]; ring

private theorem const_on_interval {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc 0 1, HasDerivWithinAt f 0 (Icc 0 1) x) {x y : ℝ}
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) : f x = f y := by
  apply (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (fun t ht => (hf t ht).differentiableWithinAt) _ hx hy
  intro t ht
  simpa using (hf t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc_zero_one t ht)

/-- Native closed balance uniqueness on the reactor interval for equal sources.
Inlet flux and outlet concentration remove the two integration constants. -/
theorem closedBalance_unique {p : ℝ} {s t m j n k : ℝ → ℝ}
    (hm : MomentBalance p s m j) (hn : MomentBalance p t n k)
    (hs : EqOn s t (Icc 0 1)) :
    EqOn m n (Icc 0 1) ∧ EqOn j k (Icc 0 1) := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  have hj' (x : ℝ) (hx : x ∈ Icc 0 1) :
      HasDerivWithinAt (j - k) 0 (Icc 0 1) x := by
    apply ((hm.balance x hx).sub (hn.balance x hx)).congr_deriv
    rw [hs hx]
    ring
  have hj : EqOn j k (Icc 0 1) := by
    intro x hx
    simpa [hm.inlet, hn.inlet, sub_eq_zero] using const_on_interval hj' hx h0
  have hmn : m 1 = n 1 := hm.outlet.trans ((hj h1).trans hn.outlet.symm)
  let F (x : ℝ) := exp (-p * x) * (m x - n x)
  have hF (x : ℝ) (hx : x ∈ Icc 0 1) : HasDerivWithinAt F 0 (Icc 0 1) x := by
    apply (((hasDerivAt_id x).const_mul (-p)).exp.hasDerivWithinAt.mul
      ((hm.gradient x hx).sub (hn.gradient x hx))).congr_deriv
    dsimp [F]
    rw [hj hx]
    ring
  refine ⟨?_, hj⟩
  intro x hx
  have h := const_on_interval hF hx h1
  have hz : F 1 = 0 := by simp [F, hmn]
  exact sub_eq_zero.mp ((mul_eq_zero.mp (h.trans hz)).resolve_left (exp_ne_zero _))

/-- Explicit first three concentration and flux profiles are forced by the balances. -/
theorem closedHierarchy_unique {p : ℝ} (hp : 0 < p) {m j n k a b : ℝ → ℝ}
    (h₁ : MomentBalance p (fun _ => 1) m j)
    (h₂ : MomentBalance p (fun x => 2 * m x) n k)
    (h₃ : MomentBalance p (fun x => 3 * n x) a b) :
    EqOn m (firstConcentration p) (Icc 0 1) ∧ EqOn j (firstFlux p) (Icc 0 1) ∧
      EqOn n (secondConcentration p) (Icc 0 1) ∧ EqOn k (secondFlux p) (Icc 0 1) ∧
      EqOn a (thirdConcentration p) (Icc 0 1) ∧ EqOn b (thirdFlux p) (Icc 0 1) := by
  obtain ⟨hm, hj⟩ := closedBalance_unique h₁ (first_solves hp) (fun _ _ => rfl)
  obtain ⟨hn, hk⟩ := closedBalance_unique h₂ (second_solves hp)
    (fun _ hx => congrArg (2 * ·) (hm hx))
  obtain ⟨ha, hb⟩ := closedBalance_unique h₃ (third_solves hp)
    (fun _ hx => congrArg (3 * ·) (hn hx))
  exact ⟨hm, hj, hn, hk, ha, hb⟩

/-- Closed central third outlet moment, in nominal space-time units. -/
def closedThird (p : ℝ) : ℝ :=
  12 * (1 + exp (-p)) / p ^ 2 - 24 * (1 - exp (-p)) / p ^ 3

/-- Raw third outlet moment of any actual native closed hierarchy. -/
theorem closed_raw_third_from_balances {p : ℝ} (hp : 0 < p) {m j n k a b : ℝ → ℝ}
    (h₁ : MomentBalance p (fun _ => 1) m j)
    (h₂ : MomentBalance p (fun x => 2 * m x) n k)
    (h₃ : MomentBalance p (fun x => 3 * n x) a b) :
    a 1 = 1 + 6 / p + (6 + 18 * exp (-p)) / p ^ 2 + 24 * (exp (-p) - 1) / p ^ 3 := by
  obtain ⟨_, _, _, _, ha, _⟩ := closedHierarchy_unique hp h₁ h₂ h₃
  rw [ha (show (1 : ℝ) ∈ Icc 0 1 by norm_num)]
  simp only [thirdConcentration, closedProfile, one_pow, mul_one, sub_self, mul_zero, exp_zero,
    div_eq_mul_inv, ← inv_pow]
  ring

/-- Closed third central outlet moment derived without changing native assumptions. -/
theorem closed_central_third_from_balances {p : ℝ} (hp : 0 < p) {m j n k a b : ℝ → ℝ}
    (h₁ : MomentBalance p (fun _ => 1) m j)
    (h₂ : MomentBalance p (fun x => 2 * m x) n k)
    (h₃ : MomentBalance p (fun x => 3 * n x) a b) :
    centralThird (m 1) (n 1) (a 1) = closedThird p := by
  obtain ⟨hm, _, hn, _, ha, _⟩ := closedHierarchy_unique hp h₁ h₂ h₃
  have h1 : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  rw [hm h1, hn h1, ha h1]
  simp only [centralThird, firstConcentration, secondConcentration, thirdConcentration,
    closedProfile, one_pow, mul_one, sub_self, mul_zero, exp_zero, closedThird,
    div_eq_mul_inv, ← inv_pow]
  ring

/-- Positive shape parameters that solve the two open CV equations. -/
def residentShape (c : ℝ) : ℝ := (sqrt (1 + 4 * c) - 1) / 4
/-- Net-flux shape parameter for a prescribed CV squared. -/
def fluxShape (c : ℝ) : ℝ := (sqrt (1 + 3 * c) - 1) / 3

theorem residentShape_spec {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    0 < residentShape c ∧ residentShape c < 1 / 2 ∧
      2 * residentShape c + 4 * residentShape c ^ 2 = c := by
  have hsq := sq_sqrt (show 0 ≤ 1 + 4 * c by positivity)
  have hnon := sqrt_nonneg (1 + 4 * c)
  have hgt : 1 < sqrt (1 + 4 * c) := by
    by_contra! h
    nlinarith only [h, hsq, hc, hnon, mul_nonneg (sub_nonneg.mpr h) hnon]
  have hlt : sqrt (1 + 4 * c) < 3 := by
    by_contra! h
    nlinarith only [hsq, hc1, h, mul_nonneg (sub_nonneg.mpr h) hnon]
  unfold residentShape
  exact ⟨by linarith only [hgt], by linarith only [hlt], by nlinarith only [hsq]⟩

theorem fluxShape_spec {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    0 < fluxShape c ∧ fluxShape c < 1 ∧
      2 * fluxShape c + 3 * fluxShape c ^ 2 = c := by
  have hsq := sq_sqrt (show 0 ≤ 1 + 3 * c by positivity)
  have hnon := sqrt_nonneg (1 + 3 * c)
  have hgt : 1 < sqrt (1 + 3 * c) := by
    by_contra! h
    nlinarith only [h, hsq, hc, hnon, mul_nonneg (sub_nonneg.mpr h) hnon]
  have hlt : sqrt (1 + 3 * c) < 4 := by
    by_contra! h
    nlinarith only [hsq, hc1, h, mul_nonneg (sub_nonneg.mpr h) hnon]
  unfold fluxShape
  exact ⟨by linarith only [hgt], by linarith only [hlt], by nlinarith only [hsq]⟩

/-- Central third shape at prescribed CV squared for the resident convention. -/
def residentThirdAtCV (c : ℝ) : ℝ := 12 * residentShape c ^ 2 + 40 * residentShape c ^ 3
/-- Central third shape at prescribed CV squared for conservative net flux. -/
def fluxThirdAtCV (c : ℝ) : ℝ := 12 * fluxShape c ^ 2 + 32 * fluxShape c ^ 3

private theorem thirdAtCV_order {c : ℝ} (hc : c ∈ Ioo 0 1) :
    residentThirdAtCV c < fluxThirdAtCV c := by
  have hr := residentShape_spec hc.1 hc.2
  have hf := fluxShape_spec hc.1 hc.2
  exact third_shape_separation hr.1 hf.1 (hr.2.2.trans hf.2.2.symm)

private theorem exp_neg_one_bounds : 366 / 1000 < exp (-1) ∧ exp (-1) < (369 / 1000 : ℝ) := by
  have hlow : (2718 / 1000 : ℝ) < exp 1 := (by norm_num : (2718 / 1000 : ℝ) <
    2.7182818283).trans Real.exp_one_gt_d9
  have hhigh : exp 1 < (273 / 100 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
  rw [exp_neg, ← one_div]
  exact ⟨(lt_div_iff₀ (exp_pos _)).mpr (by linarith only [hhigh]),
    (div_lt_iff₀ (exp_pos _)).mpr (by linarith only [hlow])⟩

private theorem exp_neg_six_bound : exp (-6) < (41 / 10000 : ℝ) := by
  have he : (5 / 2 : ℝ) < exp 1 := (by norm_num : (5 / 2 : ℝ) < 2.7182818283).trans
    Real.exp_one_gt_d9
  have hpow : (5 / 2 : ℝ) ^ 6 < (exp 1) ^ 6 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have h6 : exp 6 = (exp 1) ^ 6 := by
    simp
  rw [exp_neg, ← one_div, h6]
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith only [hpow]

/-- At Pe=1 the closed central third lies below both open third shapes at equal CV. -/
theorem closed_third_low_peclet :
    closedThird 1 < residentThirdAtCV (closedVariance 1) ∧
      closedThird 1 < fluxThirdAtCV (closedVariance 1) := by
  have hcv := closedVariance_mem_Ioo (p := 1) one_pos
  have hr := residentShape_spec hcv.1 hcv.2
  have hcvEq : closedVariance 1 = 2 * exp (-1) := by
    rw [closedVariance_eq one_pos]
    norm_num
    ring
  have hthird : closedThird 1 = -12 + 36 * exp (-1) := by
    unfold closedThird
    norm_num
    ring
  have he := exp_neg_one_bounds
  have hrbig : (245 / 1000 : ℝ) < residentShape (closedVariance 1) := by
    by_contra! h
    have hs := pow_le_pow_left₀ hr.1.le h 2
    nlinarith only [hr.2.2, hcvEq, he.1, h, hs]
  have hrsq := pow_lt_pow_left₀ hrbig (by norm_num) (by norm_num : (2 : ℕ) ≠ 0)
  have hrcube := pow_lt_pow_left₀ hrbig (by norm_num) (by norm_num : (3 : ℕ) ≠ 0)
  have h : closedThird 1 < residentThirdAtCV (closedVariance 1) := by
    unfold residentThirdAtCV
    nlinarith only [hthird, he.2, hrsq, hrcube]
  exact ⟨h, h.trans (thirdAtCV_order hcv)⟩

/-- At Pe=6 the closed central third lies above both open third shapes at equal CV. -/
theorem closed_third_high_peclet :
    residentThirdAtCV (closedVariance 6) < closedThird 6 ∧
      fluxThirdAtCV (closedVariance 6) < closedThird 6 := by
  have hcv := closedVariance_mem_Ioo (p := 6) (by norm_num)
  have hf := fluxShape_spec hcv.1 hcv.2
  have hcvEq : closedVariance 6 = 5 / 18 + exp (-6) / 18 := by
    rw [closedVariance_eq (by norm_num : (0 : ℝ) < 6)]
    norm_num
    ring
  have hthird : closedThird 6 = 2 / 9 + 4 * exp (-6) / 9 := by
    unfold closedThird
    norm_num
    ring
  have he := exp_neg_six_bound
  have hfsmall : fluxShape (closedVariance 6) < (1182 / 10000 : ℝ) := by
    by_contra! h
    have hs := pow_le_pow_left₀ (by norm_num : 0 ≤ (1182 / 10000 : ℝ)) h 2
    nlinarith only [hf.2.2, hcvEq, he, h, hs]
  have hfsq := pow_lt_pow_left₀ hfsmall hf.1.le (by norm_num : (2 : ℕ) ≠ 0)
  have hfcube := pow_lt_pow_left₀ hfsmall hf.1.le (by norm_num : (3 : ℕ) ≠ 0)
  have h : fluxThirdAtCV (closedVariance 6) < closedThird 6 := by
    unfold fluxThirdAtCV
    nlinarith only [hthird, exp_pos (-6), hfsq, hfcube]
  exact ⟨(thirdAtCV_order hcv).trans h, h⟩

private theorem closedVariance_continuous : Continuous closedVariance := by
  unfold closedVariance
  fun_prop

private theorem closedThird_continuousOn : ContinuousOn closedThird (Icc 1 6) := by
  intro p hp
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp.1)
  apply ContinuousAt.continuousWithinAt
  have ha : ContinuousAt (fun x : ℝ => 12 * (1 + exp (-x))) p := by fun_prop
  have hb : ContinuousAt (fun x : ℝ => x ^ 2) p := by fun_prop
  have hc : ContinuousAt (fun x : ℝ => 24 * (1 - exp (-x))) p := by fun_prop
  have hd : ContinuousAt (fun x : ℝ => x ^ 3) p := by fun_prop
  exact (ha.div₀ hb (pow_ne_zero 2 hp0)).sub (hc.div₀ hd (pow_ne_zero 3 hp0))

private theorem residentThirdAtCV_continuous : Continuous residentThirdAtCV := by
  unfold residentThirdAtCV residentShape
  fun_prop

private theorem fluxThirdAtCV_continuous : Continuous fluxThirdAtCV := by
  unfold fluxThirdAtCV fluxShape
  fun_prop

/-- Each closed/open scale-free third-moment curve has a crossing. No uniqueness
or exact crossing count is claimed. -/
theorem closed_open_crossings :
    (∃ p ∈ Icc (1 : ℝ) 6, closedThird p = residentThirdAtCV (closedVariance p)) ∧
      (∃ p ∈ Icc (1 : ℝ) 6, closedThird p = fluxThirdAtCV (closedVariance p)) := by
  let R (p : ℝ) := closedThird p - residentThirdAtCV (closedVariance p)
  let F (p : ℝ) := closedThird p - fluxThirdAtCV (closedVariance p)
  have hR : ContinuousOn R (Icc 1 6) :=
    closedThird_continuousOn.sub (residentThirdAtCV_continuous.comp
      closedVariance_continuous).continuousOn
  have hF : ContinuousOn F (Icc 1 6) :=
    closedThird_continuousOn.sub (fluxThirdAtCV_continuous.comp
      closedVariance_continuous).continuousOn
  have hlow := closed_third_low_peclet
  have hhigh := closed_third_high_peclet
  have hR0 : (0 : ℝ) ∈ Icc (R 1) (R 6) :=
    ⟨sub_nonpos.mpr hlow.1.le, sub_nonneg.mpr hhigh.1.le⟩
  have hF0 : (0 : ℝ) ∈ Icc (F 1) (F 6) :=
    ⟨sub_nonpos.mpr hlow.2.le, sub_nonneg.mpr hhigh.2.le⟩
  obtain ⟨p, hp, he⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 6) hR hR0
  obtain ⟨q, hq, hf⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 6) hF hF0
  exact ⟨⟨p, hp, sub_eq_zero.mp he⟩, ⟨q, hq, sub_eq_zero.mp hf⟩⟩

/-- Every resident third shape at a closed-model CV is realized at unit physical mean. -/
theorem resident_at_cv_realization {c : ℝ} (hc : c ∈ Ioo 0 1) :
    ∃ q τ : ℝ, Matches .openResident 1 c (q, τ) ∧
      τ ^ 3 * residentThird q = residentThirdAtCV c := by
  have hr := residentShape_spec hc.1 hc.2
  let q : ℝ := 1 / residentShape c - 2
  have hq : 0 < q := sub_pos.mpr ((lt_div_iff₀ hr.1).mpr (by linarith only [hr.2.1]))
  have hshape : 1 / (q + 2) = residentShape c := by
    simp [q]
  have hs := resident_shape hq
  have hcv : cvSquared .openResident q = c := by
    rw [hs.1, hshape]
    exact hr.2.2
  let τ : ℝ := 1 / normalizedMean .openResident q
  have hfit : Matches .openResident 1 c (q, τ) :=
    (matches_iff .openResident one_pos hq).mpr ⟨by simpa using hcv, rfl⟩
  have hthird : residentNormalizedThird q = residentThirdAtCV c := by
    rw [hs.2, hshape, residentThirdAtCV]
  refine ⟨q, τ, hfit, ?_⟩
  rw [← hthird]
  simp only [τ, residentNormalizedThird, div_eq_mul_inv, one_mul]
  ring

/-- Every net-flux third shape at a closed-model CV is realized at unit physical mean. -/
theorem flux_at_cv_realization {c : ℝ} (hc : c ∈ Ioo 0 1) :
    ∃ q τ : ℝ, Matches .openFlux 1 c (q, τ) ∧
      τ ^ 3 * fluxThird q = fluxThirdAtCV c := by
  have hf := fluxShape_spec hc.1 hc.2
  let q : ℝ := 1 / fluxShape c - 1
  have hq : 0 < q := sub_pos.mpr ((lt_div_iff₀ hf.1).mpr (by linarith only [hf.2.1]))
  have hshape : 1 / (q + 1) = fluxShape c := by
    simp [q]
  have hs := flux_shape hq
  have hcv : cvSquared .openFlux q = c := by
    rw [hs.1, hshape]
    exact hf.2.2
  let τ : ℝ := 1 / normalizedMean .openFlux q
  have hfit : Matches .openFlux 1 c (q, τ) :=
    (matches_iff .openFlux one_pos hq).mpr ⟨by simpa using hcv, rfl⟩
  have hthird : fluxNormalizedThird q = fluxThirdAtCV c := by
    rw [hs.2, hshape, fluxThirdAtCV]
  refine ⟨q, τ, hfit, ?_⟩
  rw [← hthird]
  simp only [τ, fluxNormalizedThird, div_eq_mul_inv, one_mul]
  ring

/-- A closed and resident label fit the same unit mean, variance and central third
moment. The closed label has unit nominal time; the resident may have another. -/
theorem closed_resident_three_moment_collision :
    ∃ p q τ : ℝ, p ∈ Icc 1 6 ∧
      Matches .closed 1 (closedVariance p) (p, 1) ∧
      Matches .openResident 1 (closedVariance p) (q, τ) ∧
      closedThird p = τ ^ 3 * residentThird q := by
  obtain ⟨p, hp, he⟩ := closed_open_crossings.1
  have hp0 : 0 < p := zero_lt_one.trans_le hp.1
  obtain ⟨q, τ, hfit, hthird⟩ := resident_at_cv_realization (closedVariance_mem_Ioo hp0)
  exact ⟨p, q, τ, hp, ⟨hp0, one_pos, by simp [normalizedMean],
    by simp [normalizedVariance]⟩, hfit, he.trans hthird.symm⟩

/-- A closed and conservative net-flux label likewise fit the same three ideal
physical moments. The two crossing Péclet numbers need not coincide. -/
theorem closed_flux_three_moment_collision :
    ∃ p q τ : ℝ, p ∈ Icc 1 6 ∧
      Matches .closed 1 (closedVariance p) (p, 1) ∧
      Matches .openFlux 1 (closedVariance p) (q, τ) ∧
      closedThird p = τ ^ 3 * fluxThird q := by
  obtain ⟨p, hp, he⟩ := closed_open_crossings.2
  have hp0 : 0 < p := zero_lt_one.trans_le hp.1
  obtain ⟨q, τ, hfit, hthird⟩ := flux_at_cv_realization (closedVariance_mem_Ioo hp0)
  exact ⟨p, q, τ, hp, ⟨hp0, one_pos, by simp [normalizedMean],
    by simp [normalizedVariance]⟩, hfit, he.trans hthird.symm⟩

end

end FormalChem.ChemicalEngineering.MixingClosedThirdMoment
