module

public import FormalChem.ChemicalEngineering.MixingMomentScaleCalibration

/-!
# Third open–open conservative moment and scale-free discrimination

Extend the native steady half-line balance from order two to order three.
At equal variance divided by squared mean, the conservative net-flux label
has strictly greater central third moment divided by cubed mean than the
resident-concentration label. A third ideal moment therefore separates these
two open labels even without separately calibrated nominal time.

The observable remains the native steady balance, not a time-dependent
flux law, first-passage distribution, arbitrary PDE moment interchange,
or the closed-closed model. No claim about noisy empirical model selection.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.MixingThirdMoment

open Set Filter Real
open scoped Topology
open AxialDispersion (OpenMoment OpenMomentBalance openMomentOne openMomentTwo
  openMomentHierarchy_unique openMomentBalance_unique)
open MixingMomentModels (Matches normalizedMean normalizedVariance cvSquared
  cvSquared_resident cvSquared_flux normalizedMean_pos matches_iff)

noncomputable section

private theorem cubic_deriv (a b c d x : ℝ) :
    HasDerivAt (fun y : ℝ => a * y ^ 3 + b * y ^ 2 + c * y + d)
      (3 * a * x ^ 2 + 2 * b * x + c) x := by
  apply ((((((hasDerivAt_id x).pow 3).const_mul a).add
    (((hasDerivAt_id x).pow 2).const_mul b)).add
      ((hasDerivAt_id x).const_mul c)).add_const d).congr_deriv
  simp only [id_eq]
  ring

private theorem exp_cubic_tail {p : ℝ} (hp : 0 < p) (a b c d : ℝ) :
    Tendsto (fun x : ℝ => exp (-p * x) * (a * x ^ 3 + b * x ^ 2 + c * x + d))
      atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ => exp (-p * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hp))
  have h1 : Tendsto (fun x : ℝ => x * exp (-p * x)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 p hp
  have h2 : Tendsto (fun x : ℝ => x ^ 2 * exp (-p * x)) atTop (𝓝 0) := by
    simpa [Real.rpow_two] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 p hp
  have h3 : Tendsto (fun x : ℝ => x ^ 3 * exp (-p * x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((3 : ℕ) : ℝ) p hp
  have h : Tendsto (fun x : ℝ => a * (x ^ 3 * exp (-p * x)) +
      b * (x ^ 2 * exp (-p * x)) + c * (x * exp (-p * x)) + d * exp (-p * x)) atTop (𝓝 0) := by
    simpa using (((h3.const_mul a).add (h2.const_mul b)).add (h1.const_mul c)).add
      (h0.const_mul d)
  apply h.congr
  intro x
  ring

/-- Explicit concentration and conservative flux profiles of the third moment,
where the reciprocal Péclet number is the small parameter. -/
def openMomentThree (p : ℝ) : OpenMoment where
  mLeft x := exp (p * x) *
    ((-1) * x ^ 3 + (12 * p⁻¹) * x ^ 2 + (-60 * p⁻¹ ^ 2) * x + 120 * p⁻¹ ^ 3)
  mRight x := 1 * x ^ 3 + (12 * p⁻¹) * x ^ 2 + (60 * p⁻¹ ^ 2) * x + 120 * p⁻¹ ^ 3
  jLeft x := exp (p * x) *
    (0 * x ^ 3 + (3 * p⁻¹) * x ^ 2 + (-24 * p⁻¹ ^ 2) * x + 60 * p⁻¹ ^ 3)
  jRight x := 1 * x ^ 3 + (9 * p⁻¹) * x ^ 2 + (36 * p⁻¹ ^ 2) * x + 60 * p⁻¹ ^ 3

/-- The explicit third moment obeys the actual native third-source balance,
including both junction and infinite-half-line end conditions. -/
theorem openMomentThree_solves {p : ℝ} (hp : 0 < p) :
    OpenMomentBalance p 0 (fun x => 3 * (openMomentTwo p).mLeft x)
      (fun x => 3 * (openMomentTwo p).mRight x) (openMomentThree p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    apply (((hasDerivAt_id x).const_mul p).exp.mul
      (cubic_deriv (-1) (12 * p⁻¹) (-60 * p⁻¹ ^ 2) (120 * p⁻¹ ^ 3) x)
      ).hasDerivWithinAt.congr_deriv
    dsimp [openMomentThree]
    field_simp
    ring
  · intro x _
    apply (cubic_deriv 1 (12 * p⁻¹) (60 * p⁻¹ ^ 2) (120 * p⁻¹ ^ 3) x
      ).hasDerivWithinAt.congr_deriv
    dsimp [openMomentThree]
    field_simp
    ring
  · intro x _
    apply (((hasDerivAt_id x).const_mul p).exp.mul
      (cubic_deriv 0 (3 * p⁻¹) (-24 * p⁻¹ ^ 2) (60 * p⁻¹ ^ 3) x)
      ).hasDerivWithinAt.congr_deriv
    dsimp [openMomentTwo]
    field_simp
    ring
  · intro x _
    apply (cubic_deriv 1 (9 * p⁻¹) (36 * p⁻¹ ^ 2) (60 * p⁻¹ ^ 3) x
      ).hasDerivWithinAt.congr_deriv
    dsimp [openMomentTwo]
    simp only [div_eq_mul_inv, ← inv_pow]
    ring
  · simp [openMomentThree]
  · simp [openMomentThree]
  · apply ((exp_cubic_tail hp 0 (3 * p⁻¹) (24 * p⁻¹ ^ 2) (60 * p⁻¹ ^ 3)).comp
      (tendsto_neg_atBot_atTop : Tendsto (fun x : ℝ => -x) atBot atTop)).congr
    intro x
    dsimp [Function.comp_def, openMomentThree]
    rw [show -p * -x = p * x by ring]
    ring
  · exact exp_cubic_tail hp 1 (12 * p⁻¹) (60 * p⁻¹ ^ 2) (120 * p⁻¹ ^ 3)

/-- Fourth member of the native hierarchy is unique on its physical half-lines. -/
theorem openMomentThree_unique {p : ℝ} (hp : 0 < p) {u₀ u₁ u₂ u₃ : OpenMoment}
    (h₀ : OpenMomentBalance p 1 (fun _ => 0) (fun _ => 0) u₀)
    (h₁ : OpenMomentBalance p 0 u₀.mLeft u₀.mRight u₁)
    (h₂ : OpenMomentBalance p 0 (fun x => 2 * u₁.mLeft x) (fun x => 2 * u₁.mRight x) u₂)
    (h₃ : OpenMomentBalance p 0 (fun x => 3 * u₂.mLeft x) (fun x => 3 * u₂.mRight x) u₃) :
    EqOn u₃.mLeft (openMomentThree p).mLeft (Iic 0) ∧
      EqOn u₃.mRight (openMomentThree p).mRight (Ici 0) ∧
      EqOn u₃.jLeft (openMomentThree p).jLeft (Iic 0) ∧
      EqOn u₃.jRight (openMomentThree p).jRight (Ici 0) := by
  apply openMomentBalance_unique h₃ (openMomentThree_solves hp)
  · intro x hx
    obtain ⟨_, _, h, _, _, _⟩ := (openMomentHierarchy_unique hp h₀ h₁ h₂ x).1 hx
    exact congrArg (3 * ·) h
  · intro x hx
    obtain ⟨_, _, h, _, _, _⟩ := (openMomentHierarchy_unique hp h₀ h₁ h₂ x).2 hx
    exact congrArg (3 * ·) h

/-- Algebraic third central moment of a normalized hierarchy. -/
def centralThird (m1 m2 m3 : ℝ) : ℝ := m3 - 3 * m1 * m2 + 2 * m1 ^ 3

/-- Third central concentration moment at the outlet, in nominal units. -/
def residentThird (p : ℝ) : ℝ := 12 / p ^ 2 + 64 / p ^ 3

/-- Third central conservative net-flux moment at the outlet, in nominal units. -/
def fluxThird (p : ℝ) : ℝ := 12 / p ^ 2 + 44 / p ^ 3

/-- Raw third outlet moments follow from the actual hierarchy. -/
theorem open_raw_third_from_balances {p : ℝ} (hp : 0 < p) {u₀ u₁ u₂ u₃ : OpenMoment}
    (h₀ : OpenMomentBalance p 1 (fun _ => 0) (fun _ => 0) u₀)
    (h₁ : OpenMomentBalance p 0 u₀.mLeft u₀.mRight u₁)
    (h₂ : OpenMomentBalance p 0 (fun x => 2 * u₁.mLeft x) (fun x => 2 * u₁.mRight x) u₂)
    (h₃ : OpenMomentBalance p 0 (fun x => 3 * u₂.mLeft x) (fun x => 3 * u₂.mRight x) u₃) :
    u₃.mRight 1 = 1 + 12 / p + 60 / p ^ 2 + 120 / p ^ 3 ∧
      u₃.jRight 1 = 1 + 9 / p + 36 / p ^ 2 + 60 / p ^ 3 := by
  obtain ⟨_, hm, _, hj⟩ := openMomentThree_unique hp h₀ h₁ h₂ h₃
  rw [hm (show (1 : ℝ) ∈ Ici 0 by norm_num), hj (show (1 : ℝ) ∈ Ici 0 by norm_num)]
  simp only [openMomentThree, div_eq_mul_inv, ← inv_pow]
  constructor <;> ring

/-- Third central outlet moments, with the native zeroth-moment normalization. -/
theorem open_central_third_from_balances {p : ℝ} (hp : 0 < p) {u₀ u₁ u₂ u₃ : OpenMoment}
    (h₀ : OpenMomentBalance p 1 (fun _ => 0) (fun _ => 0) u₀)
    (h₁ : OpenMomentBalance p 0 u₀.mLeft u₀.mRight u₁)
    (h₂ : OpenMomentBalance p 0 (fun x => 2 * u₁.mLeft x) (fun x => 2 * u₁.mRight x) u₂)
    (h₃ : OpenMomentBalance p 0 (fun x => 3 * u₂.mLeft x) (fun x => 3 * u₂.mRight x) u₃) :
    centralThird (u₁.mRight 1) (u₂.mRight 1) (u₃.mRight 1) = residentThird p ∧
      centralThird (u₁.jRight 1) (u₂.jRight 1) (u₃.jRight 1) = fluxThird p := by
  obtain ⟨_, hm₁, hm₂, _, hj₁, hj₂⟩ :=
    (openMomentHierarchy_unique hp h₀ h₁ h₂ 1).2 (by norm_num)
  obtain ⟨hm₃, hj₃⟩ := open_raw_third_from_balances hp h₀ h₁ h₂ h₃
  rw [hm₁, hm₂, hm₃, hj₁, hj₂, hj₃]
  simp only [openMomentOne, openMomentTwo, centralThird, residentThird, fluxThird,
    div_eq_mul_inv, ← inv_pow]
  constructor <;> ring

/-- Scale-free central third moment, resident convention. -/
def residentNormalizedThird (p : ℝ) : ℝ :=
  residentThird p / (normalizedMean .openResident p) ^ 3

/-- Scale-free central third moment, conservative net-flux convention. -/
def fluxNormalizedThird (p : ℝ) : ℝ :=
  fluxThird p / (normalizedMean .openFlux p) ^ 3

/-- Both resident scale-free moment coordinates in the shape parameter r = 1/(p+2). -/
theorem resident_shape {p : ℝ} (hp : 0 < p) :
    let r : ℝ := 1 / (p + 2)
    cvSquared .openResident p = 2 * r + 4 * r ^ 2 ∧
      residentNormalizedThird p = 12 * r ^ 2 + 40 * r ^ 3 := by
  have _hd : 0 < p + 2 := by positivity
  dsimp
  constructor
  · rw [cvSquared_resident hp]
    field_simp
    ring
  · unfold residentNormalizedThird residentThird normalizedMean
    field_simp
    ring

/-- Both net-flux scale-free moment coordinates in the shape parameter f = 1/(p+1). -/
theorem flux_shape {p : ℝ} (hp : 0 < p) :
    let f : ℝ := 1 / (p + 1)
    cvSquared .openFlux p = 2 * f + 3 * f ^ 2 ∧
      fluxNormalizedThird p = 12 * f ^ 2 + 32 * f ^ 3 := by
  have _hd : 0 < p + 1 := by positivity
  dsimp
  constructor
  · rw [cvSquared_flux hp]
    field_simp
    ring
  · unfold fluxNormalizedThird fluxThird normalizedMean
    field_simp
    ring

/-- At equal second-moment shape, the cubic shape is strictly ordered.
This algebraic mechanism does not assume a distribution or a nominal scale. -/
theorem third_shape_separation {r f : ℝ} (hr : 0 < r) (hf : 0 < f)
    (he : 2 * r + 4 * r ^ 2 = 2 * f + 3 * f ^ 2) :
    12 * r ^ 2 + 40 * r ^ 3 < 12 * f ^ 2 + 32 * f ^ 3 := by
  have hrf : r < f := by
    by_contra! h
    have hsq := pow_le_pow_left₀ hf.le h 2
    have hrsq : 0 < r ^ 2 := pow_pos hr 2
    nlinarith only [he, h, hsq, hrsq]
  let k : ℝ := f / r
  have hk : 1 < k := by
    apply (lt_div_iff₀ hr).mpr
    simpa using hrf
  have hfk : f = k * r := (div_mul_cancel₀ _ hr.ne').symm
  have hrel : r * (4 - 3 * k ^ 2) = 2 * (k - 1) := by
    rw [hfk] at he
    have hz : r * (r * (4 - 3 * k ^ 2) - 2 * (k - 1)) = 0 := by
      nlinarith only [he]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hr.ne')
  have hden : 0 < 4 - 3 * k ^ 2 := by
    by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos hr.le h
    linarith only [hrel, hn, hk]
  have hpoly : 0 < 7 * k ^ 3 - 9 * k ^ 2 + 12 * k - 8 := by
    have _ht : 0 < k - 1 := sub_pos.mpr hk
    calc
      0 < 2 + 15 * (k - 1) + 12 * (k - 1) ^ 2 + 7 * (k - 1) ^ 3 := by positivity
      _ = 7 * k ^ 3 - 9 * k ^ 2 + 12 * k - 8 := by ring
  have hid : (4 - 3 * k ^ 2) * (12 * k ^ 2 - 12 + r * (32 * k ^ 3 - 40)) =
      4 * (k - 1) * (7 * k ^ 3 - 9 * k ^ 2 + 12 * k - 8) := by
    calc
      _ = (4 - 3 * k ^ 2) * (12 * k ^ 2 - 12) +
          (r * (4 - 3 * k ^ 2)) * (32 * k ^ 3 - 40) := by ring
      _ = _ := by rw [hrel]; ring
  have hnum : 0 < 12 * k ^ 2 - 12 + r * (32 * k ^ 3 - 40) := by
    by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos hden.le h
    rw [hid] at hn
    exact (not_lt_of_ge hn) (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hk)) hpoly)
  have hh := mul_pos (pow_pos hr 2) hnum
  rw [hfk]
  nlinarith only [hh]

/-- The two open ideal outlet conventions have different third coordinates
whenever their scale-free second coordinates agree. -/
theorem equal_cv_third_lt {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (he : cvSquared .openResident p = cvSquared .openFlux q) :
    residentNormalizedThird p < fluxNormalizedThird q := by
  have hr := resident_shape hp
  have hf := flux_shape hq
  rw [hr.1, hf.1] at he
  rw [hr.2, hf.2]
  exact third_shape_separation (by positivity) (by positivity) he

/-- With the first two physical moments matched, the resident physical central third
moment is strictly smaller than the net-flux one even at different nominal scales. -/
theorem physical_third_separation {m s2 p q τ σ : ℝ} (hm : 0 < m)
    (hr : Matches .openResident m s2 (p, τ)) (hf : Matches .openFlux m s2 (q, σ)) :
    τ ^ 3 * residentThird p < σ ^ 3 * fluxThird q := by
  have hcvR := ((matches_iff .openResident hm hr.1).mp hr).1
  have hcvF := ((matches_iff .openFlux hm hf.1).mp hf).1
  have h := equal_cv_third_lt hr.1 hf.1 (hcvR.trans hcvF.symm)
  have hμR := normalizedMean_pos .openResident hr.1
  have hμF := normalizedMean_pos .openFlux hf.1
  have heR : residentNormalizedThird p = τ ^ 3 * residentThird p / m ^ 3 := by
    unfold residentNormalizedThird
    rw [← hr.2.2.1, mul_pow]
    field_simp [hμR.ne', hr.2.1.ne']
  have heF : fluxNormalizedThird q = σ ^ 3 * fluxThird q / m ^ 3 := by
    unfold fluxNormalizedThird
    rw [← hf.2.2.1, mul_pow]
    field_simp [hμF.ne', hf.2.1.ne']
  rw [heR, heF] at h
  exact (div_lt_div_iff_of_pos_right (pow_pos hm 3)).mp h

/-- A rational pair with identical physical mean and variance, but strictly
separated physical third moments. Two moments are insufficient even exactly. -/
theorem rational_two_moment_collision :
    Matches .openResident 1 (28560 / 76729) (197 / 40, 197 / 277) ∧
      Matches .openFlux 1 (28560 / 76729) (235 / 42, 235 / 277) := by
  norm_num [Matches, normalizedMean, normalizedVariance, AxialDispersion.openVariance]

end

end FormalChem.ChemicalEngineering.MixingThirdMoment
