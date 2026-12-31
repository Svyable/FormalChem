module

public import FormalChem.ChemicalEngineering.MixingMomentModels
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Nominal-scale calibration for distinguishing open outlet moments

A calibrated interval for the positive nominal residence time makes the two
open steady-balance conventions distinguishable exactly when their attainable
physical variance intervals are disjoint. This is deterministic identifiability
within the declared ideal models, not a statistical confidence interval, a
first-passage law, or an assertion about a measured reactor.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.MixingMomentScaleCalibration

open Set
open MixingMomentModels (MomentModel Matches normalizedMean normalizedVariance)
open AxialDispersion (openVariance)

noncomputable section

/-- Physical resident variance after eliminating Péclet number using the mean. -/
def residentVarianceAtScale (m τ : ℝ) : ℝ := (m - τ) * (2 * m - τ)

/-- Physical conservative net-flux variance after eliminating Péclet number. -/
def fluxVarianceAtScale (m τ : ℝ) : ℝ := (m - τ) * (5 * m - 3 * τ)

/-- Compatibility with a closed calibration interval for the nominal time. -/
def scaleCompatible (k : MomentModel) (m s2 l u : ℝ) : Prop :=
  ∃ p τ : ℝ, τ ∈ Icc l u ∧ Matches k m s2 (p, τ)

theorem resident_variance_eq {m p τ : ℝ}
    (hm : τ * normalizedMean .openResident p = m) :
    τ ^ 2 * normalizedVariance .openResident p = residentVarianceAtScale m τ := by
  simp only [normalizedMean, mul_add, mul_one] at hm
  have he : τ * (2 / p) = m - τ := by linarith only [hm]
  calc
    τ ^ 2 * normalizedVariance .openResident p =
        τ * (τ * (2 / p)) + 2 * (τ * (2 / p)) ^ 2 := by
      simp only [normalizedVariance, openVariance, div_eq_mul_inv, ← inv_pow]
      ring
    _ = residentVarianceAtScale m τ := by
      rw [he, residentVarianceAtScale]
      ring

theorem flux_variance_eq {m p τ : ℝ}
    (hm : τ * normalizedMean .openFlux p = m) :
    τ ^ 2 * normalizedVariance .openFlux p = fluxVarianceAtScale m τ := by
  simp only [normalizedMean, mul_add, mul_one] at hm
  have he : τ * (1 / p) = m - τ := by linarith only [hm]
  calc
    τ ^ 2 * normalizedVariance .openFlux p =
        2 * τ * (τ * (1 / p)) + 5 * (τ * (1 / p)) ^ 2 := by
      simp only [normalizedVariance, div_eq_mul_inv, ← inv_pow]
      ring
    _ = fluxVarianceAtScale m τ := by
      rw [he, fluxVarianceAtScale]
      ring

/-- Every physical scale below the mean is realized by the resident model. -/
theorem resident_realization {m τ : ℝ} (hτ : 0 < τ) (hmt : τ < m) :
    Matches .openResident m (residentVarianceAtScale m τ) (2 * τ / (m - τ), τ) := by
  let p : ℝ := 2 * τ / (m - τ)
  have hd : 0 < m - τ := sub_pos.mpr hmt
  have hp : 0 < p := div_pos (by positivity) hd
  have hpd : p * (m - τ) = 2 * τ := div_mul_cancel₀ _ hd.ne'
  have he : τ * (2 / p) = m - τ := by
    rw [← mul_div_assoc]
    apply (div_eq_iff hp.ne').mpr
    linarith only [hpd]
  have hm : τ * normalizedMean .openResident p = m := by
    simp only [normalizedMean, mul_add, mul_one, he]
    ring
  exact ⟨hp, hτ, hm, resident_variance_eq hm⟩

/-- Every physical scale below the mean is realized by the net-flux model. -/
theorem flux_realization {m τ : ℝ} (hτ : 0 < τ) (hmt : τ < m) :
    Matches .openFlux m (fluxVarianceAtScale m τ) (τ / (m - τ), τ) := by
  let p : ℝ := τ / (m - τ)
  have hd : 0 < m - τ := sub_pos.mpr hmt
  have hp : 0 < p := div_pos hτ hd
  have hpd : p * (m - τ) = τ := div_mul_cancel₀ _ hd.ne'
  have he : τ * (1 / p) = m - τ := by
    rw [← mul_div_assoc]
    apply (div_eq_iff hp.ne').mpr
    simpa [mul_comm] using hpd.symm
  have hm : τ * normalizedMean .openFlux p = m := by
    simp only [normalizedMean, mul_add, mul_one, he]
    ring
  exact ⟨hp, hτ, hm, flux_variance_eq hm⟩

theorem resident_strictAnti (m : ℝ) : StrictAntiOn (residentVarianceAtScale m) (Ioo 0 m) := by
  intro x hx y hy hxy
  have hx' : x < m := hx.2
  have hy' : y < m := hy.2
  have hm : 0 < m := hy.1.trans hy'
  have h : 0 < (y - x) * (3 * m - x - y) :=
    mul_pos (sub_pos.mpr hxy) (by linarith only [hx', hy', hm])
  unfold residentVarianceAtScale
  nlinarith only [h]

theorem flux_strictAnti (m : ℝ) : StrictAntiOn (fluxVarianceAtScale m) (Ioo 0 m) := by
  intro x hx y hy hxy
  have hx' : x < m := hx.2
  have hy' : y < m := hy.2
  have hm : 0 < m := hy.1.trans hy'
  have h : 0 < (y - x) * (8 * m - 3 * x - 3 * y) :=
    mul_pos (sub_pos.mpr hxy) (by linarith only [hx', hy', hm])
  unfold fluxVarianceAtScale
  nlinarith only [h]

/-- At the same nominal scale the net-flux variance is strictly larger. -/
theorem resident_lt_flux {m τ : ℝ} (hτ : 0 < τ) (hmt : τ < m) :
    residentVarianceAtScale m τ < fluxVarianceAtScale m τ := by
  have hm : 0 < m := hτ.trans hmt
  have h : 0 < (m - τ) * (3 * m - 2 * τ) :=
    mul_pos (sub_pos.mpr hmt) (by linarith only [hm, hmt])
  unfold residentVarianceAtScale fluxVarianceAtScale
  nlinarith only [h]

private theorem scale_mem {m l u τ : ℝ} (hl : 0 < l) (hu : u < m)
    (hτ : τ ∈ Icc l u) : τ ∈ Ioo 0 m :=
  ⟨hl.trans_le hτ.1, hτ.2.trans_lt hu⟩

private theorem image_scale_eq {m l u : ℝ} (hl : 0 < l) (hlu : l ≤ u) (hu : u < m)
    {f : ℝ → ℝ} (ha : StrictAntiOn f (Ioo 0 m)) (hc : ContinuousOn f (Icc l u)) :
    f '' Icc l u = Icc (f u) (f l) := by
  apply Subset.antisymm
  · rintro s ⟨τ, hτ, rfl⟩
    have hl' := scale_mem hl hu (left_mem_Icc.mpr hlu)
    have hu' := scale_mem hl hu (right_mem_Icc.mpr hlu)
    have hτ' := scale_mem hl hu hτ
    exact ⟨ha.antitoneOn hτ' hu' hτ.2, ha.antitoneOn hl' hτ' hτ.1⟩
  · exact intermediate_value_Icc' hlu hc

/-- Exact closed feasible variance interval for the resident convention. -/
theorem resident_compatible_iff {m l u s2 : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (hu : u < m) :
    scaleCompatible .openResident m s2 l u ↔
      s2 ∈ Icc (residentVarianceAtScale m u) (residentVarianceAtScale m l) := by
  have hc : ContinuousOn (residentVarianceAtScale m) (Icc l u) := by
    unfold residentVarianceAtScale
    fun_prop
  have hi := image_scale_eq hl hlu hu (resident_strictAnti m) hc
  constructor
  · rintro ⟨p, τ, hτ, hfit⟩
    rw [← hi]
    exact ⟨τ, hτ, (resident_variance_eq hfit.2.2.1).symm.trans hfit.2.2.2⟩
  · intro hs
    rw [← hi] at hs
    obtain ⟨τ, hτ, rfl⟩ := hs
    have hτ' := scale_mem hl hu hτ
    exact ⟨_, τ, hτ, resident_realization hτ'.1 hτ'.2⟩

/-- Exact closed feasible variance interval for the conservative net-flux convention. -/
theorem flux_compatible_iff {m l u s2 : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (hu : u < m) :
    scaleCompatible .openFlux m s2 l u ↔
      s2 ∈ Icc (fluxVarianceAtScale m u) (fluxVarianceAtScale m l) := by
  have hc : ContinuousOn (fluxVarianceAtScale m) (Icc l u) := by
    unfold fluxVarianceAtScale
    fun_prop
  have hi := image_scale_eq hl hlu hu (flux_strictAnti m) hc
  constructor
  · rintro ⟨p, τ, hτ, hfit⟩
    rw [← hi]
    exact ⟨τ, hτ, (flux_variance_eq hfit.2.2.1).symm.trans hfit.2.2.2⟩
  · intro hs
    rw [← hi] at hs
    obtain ⟨τ, hτ, rfl⟩ := hs
    have hτ' := scale_mem hl hu hτ
    exact ⟨_, τ, hτ, flux_realization hτ'.1 hτ'.2⟩

/-- The two ideal model labels are globally distinguishable at this mean
exactly when the upper resident variance is below the lower net-flux variance. -/
theorem robust_separation_iff {m l u : ℝ} (hl : 0 < l) (hlu : l ≤ u) (hu : u < m) :
    (¬ ∃ s2 : ℝ, scaleCompatible .openResident m s2 l u ∧
      scaleCompatible .openFlux m s2 l u) ↔
      residentVarianceAtScale m l < fluxVarianceAtScale m u := by
  constructor
  · intro hn
    by_contra h
    have hlu' := scale_mem hl hu (left_mem_Icc.mpr hlu)
    have huu' := scale_mem hl hu (right_mem_Icc.mpr hlu)
    have hf := (flux_strictAnti m).antitoneOn hlu' huu' hlu
    have hrf := resident_lt_flux (hl.trans_le hlu) hu
    apply hn
    refine ⟨fluxVarianceAtScale m u, ?_, ?_⟩
    · exact (resident_compatible_iff hl hlu hu).mpr ⟨hrf.le, le_of_not_gt h⟩
    · exact (flux_compatible_iff hl hlu hu).mpr ⟨le_rfl, hf⟩
  · rintro h ⟨s2, hr, hf⟩
    have hr' := (resident_compatible_iff hl hlu hu).mp hr
    have hf' := (flux_compatible_iff hl hlu hu).mp hf
    exact (not_lt_of_ge (hf'.1.trans hr'.2)) h

/-- Contact is attained, not merely approached, by two different nominal scales. -/
theorem contact_witness {m l u : ℝ} (hl : 0 < l) (hlu : l ≤ u) (hu : u < m)
    (hcontact : residentVarianceAtScale m l = fluxVarianceAtScale m u) :
    Matches .openResident m (fluxVarianceAtScale m u) (2 * l / (m - l), l) ∧
      Matches .openFlux m (fluxVarianceAtScale m u) (u / (m - u), u) := by
  constructor
  · rw [← hcontact]
    exact resident_realization hl (hlu.trans_lt hu)
  · exact flux_realization (hl.trans_le hlu) hu

/-- A deterministic additive variance error, independent of the nominal-scale interval.
The reported value is not constrained to be positive; its physical realization is. -/
def noisyCompatible (k : MomentModel) (m reported l u ε : ℝ) : Prop :=
  ∃ s2 : ℝ, scaleCompatible k m s2 l u ∧ |reported - s2| ≤ ε

private theorem expanded_interval_iff {a b s ε : ℝ} (hab : a ≤ b) (hε : 0 ≤ ε) :
    (∃ x ∈ Icc a b, |s - x| ≤ ε) ↔ s ∈ Icc (a - ε) (b + ε) := by
  constructor
  · rintro ⟨x, hx, he⟩
    have he' := abs_le.mp he
    exact ⟨by linarith only [hx.1, he'.1], by linarith only [hx.2, he'.2]⟩
  · intro hs
    by_cases hsa : s < a
    · refine ⟨a, ⟨le_rfl, hab⟩, abs_le.mpr ⟨?_, ?_⟩⟩
      · linarith only [hs.1]
      · linarith only [hsa, hε]
    by_cases hbs : b < s
    · refine ⟨b, ⟨hab, le_rfl⟩, abs_le.mpr ⟨?_, ?_⟩⟩
      · linarith only [hbs, hε]
      · linarith only [hs.2]
    · exact ⟨s, ⟨le_of_not_gt hsa, le_of_not_gt hbs⟩, by simpa using hε⟩

/-- Additive deterministic error expands each resident interval endpoint by ε. -/
theorem resident_noisy_iff {m l u s ε : ℝ} (hl : 0 < l) (hlu : l ≤ u) (hu : u < m)
    (hε : 0 ≤ ε) :
    noisyCompatible .openResident m s l u ε ↔
      s ∈ Icc (residentVarianceAtScale m u - ε) (residentVarianceAtScale m l + ε) := by
  have ha := (resident_strictAnti m).antitoneOn
    (scale_mem hl hu (left_mem_Icc.mpr hlu)) (scale_mem hl hu (right_mem_Icc.mpr hlu)) hlu
  unfold noisyCompatible
  simp_rw [resident_compatible_iff hl hlu hu]
  exact expanded_interval_iff ha hε

/-- Additive deterministic error expands each net-flux interval endpoint by ε. -/
theorem flux_noisy_iff {m l u s ε : ℝ} (hl : 0 < l) (hlu : l ≤ u) (hu : u < m)
    (hε : 0 ≤ ε) :
    noisyCompatible .openFlux m s l u ε ↔
      s ∈ Icc (fluxVarianceAtScale m u - ε) (fluxVarianceAtScale m l + ε) := by
  have ha := (flux_strictAnti m).antitoneOn
    (scale_mem hl hu (left_mem_Icc.mpr hlu)) (scale_mem hl hu (right_mem_Icc.mpr hlu)) hlu
  unfold noisyCompatible
  simp_rw [flux_compatible_iff hl hlu hu]
  exact expanded_interval_iff ha hε

/-- The exact robust separation threshold with independent additive bounded error.
Equality fails separation because both expanded intervals are closed. -/
theorem noisy_separation_iff {m l u ε : ℝ} (hl : 0 < l) (hlu : l ≤ u) (hu : u < m)
    (hε : 0 ≤ ε) :
    (¬ ∃ s : ℝ, noisyCompatible .openResident m s l u ε ∧
      noisyCompatible .openFlux m s l u ε) ↔
      residentVarianceAtScale m l + 2 * ε < fluxVarianceAtScale m u := by
  constructor
  · intro hn
    by_contra h
    have hf := (flux_strictAnti m).antitoneOn
      (scale_mem hl hu (left_mem_Icc.mpr hlu)) (scale_mem hl hu (right_mem_Icc.mpr hlu)) hlu
    have hrf := resident_lt_flux (hl.trans_le hlu) hu
    have h' := le_of_not_gt h
    apply hn
    refine ⟨fluxVarianceAtScale m u - ε, ?_, ?_⟩
    · exact (resident_noisy_iff hl hlu hu hε).mpr
        ⟨by linarith only [hrf], by linarith only [h']⟩
    · exact (flux_noisy_iff hl hlu hu hε).mpr
        ⟨le_rfl, by linarith only [hf, hε]⟩
  · rintro h ⟨s, hr, hf⟩
    have hr' := (resident_noisy_iff hl hlu hu hε).mp hr
    have hf' := (flux_noisy_iff hl hlu hu hε).mp hf
    linarith only [h, hr'.2, hf'.1]

/-- Explicit separated rational calibration interval at unit mean. -/
theorem separation_control :
    residentVarianceAtScale 1 (2 / 13) < fluxVarianceAtScale 1 (6 / 13) := by
  norm_num [residentVarianceAtScale, fluxVarianceAtScale]

/-- Exact contact of the two conventions, with variance 264/169. -/
theorem contact_control :
    Matches .openResident 1 (264 / 169) (4 / 11, 2 / 13) ∧
      Matches .openFlux 1 (264 / 169) (7 / 6, 7 / 13) := by
  norm_num [Matches, normalizedMean, normalizedVariance, openVariance]

/-- A wider rational calibration interval admits overlapping variances. -/
theorem overlap_control :
    scaleCompatible .openResident 1 (220 / 169) (2 / 13) (8 / 13) ∧
      scaleCompatible .openFlux 1 (220 / 169) (2 / 13) (8 / 13) := by
  constructor
  · apply (resident_compatible_iff (by norm_num) (by norm_num) (by norm_num)).mpr
    norm_num [residentVarianceAtScale]
  · apply (flux_compatible_iff (by norm_num) (by norm_num) (by norm_num)).mpr
    norm_num [fluxVarianceAtScale]

end

end FormalChem.ChemicalEngineering.MixingMomentScaleCalibration
