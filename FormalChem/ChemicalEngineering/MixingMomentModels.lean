module

public import FormalChem.ChemicalEngineering.MixingVarianceIdentifiability
public import FormalChem.ChemicalEngineering.AxialDispersionOpenMoments

/-!
# Model-class identifiability from two ideal outlet moments

With an unknown positive nominal scale, the squared coefficient of variation
is the scale-free observable. Three different native boundary observables
have different attainable intervals but overlapping interiors. The two
moments identify the Péclet number and scale within each compatible label,
not necessarily the physical label itself.

## Physical Scope
- The labels are the closed-closed central concentration moment, open-open
  resident-concentration moment, and open-open conservative net-flux moment.
- The open moments are the native steady balance observables, not an asserted
  time-dependent net-flux residence-time density or first-passage law.
- The common nominal time scale is strictly positive and scales the mean
  linearly and central variance quadratically.
- The measured mean and central variance must be strictly positive.
- Identifiability is conditional on the declared ideal model class; it is not
  model selection from noise, empirical evidence, or a density equivalence.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.MixingMomentModels

open Set Real
open AxialDispersion (closedVariance openVariance closedVariance_mem_Ioo closedVariance_strictAnti
  MomentBalance closedVariance_from_balances OpenMoment OpenMomentBalance
  openVariance_from_balances openNetFlux_outlet_moments)
open MixingVarianceIdentifiability (peclet_exists_unique)
open MixingVarianceCalibration (peclet_of_variance_unique)

noncomputable section

/-- The three distinct native outlet-moment observables. -/
inductive MomentModel
  | closed
  | openResident
  | openFlux
  deriving DecidableEq, Fintype

/-- Mean at unit nominal scale. -/
def normalizedMean : MomentModel → ℝ → ℝ
  | .closed, _ => 1
  | .openResident, p => 1 + 2 / p
  | .openFlux, p => 1 + 1 / p

/-- Central variance at unit nominal scale, preserving the native observables. -/
def normalizedVariance : MomentModel → ℝ → ℝ
  | .closed, p => closedVariance p
  | .openResident, p => openVariance p
  | .openFlux, p => 2 / p + 5 / p ^ 2

/-- Squared coefficient of variation, invariant under positive time rescaling. -/
def cvSquared (k : MomentModel) (p : ℝ) : ℝ :=
  normalizedVariance k p / (normalizedMean k p) ^ 2

/-- Open upper endpoint of the attainable squared coefficient of variation. -/
def cvCeiling : MomentModel → ℝ
  | .closed => 1
  | .openResident => 2
  | .openFlux => 5

/-- The closed label agrees with the resident moments of the native balances. -/
theorem closed_moments_eq {p : ℝ} (hp : 0 < p) {m j n k : ℝ → ℝ}
    (h₁ : MomentBalance p (fun _ => 1) m j)
    (h₂ : MomentBalance p (fun x => 2 * m x) n k) :
    m 1 = normalizedMean .closed p ∧
      n 1 - (m 1) ^ 2 = normalizedVariance .closed p :=
  closedVariance_from_balances hp h₁ h₂

/-- Both open labels agree with the corresponding native steady balances. -/
theorem open_moments_eq {p : ℝ} (hp : 0 < p) {u₀ u₁ u₂ : OpenMoment}
    (h₀ : OpenMomentBalance p 1 (fun _ => 0) (fun _ => 0) u₀)
    (h₁ : OpenMomentBalance p 0 u₀.mLeft u₀.mRight u₁)
    (h₂ : OpenMomentBalance p 0 (fun x => 2 * u₁.mLeft x)
      (fun x => 2 * u₁.mRight x) u₂) :
    (u₁.mRight 1 = normalizedMean .openResident p ∧
      u₂.mRight 1 - (u₁.mRight 1) ^ 2 = normalizedVariance .openResident p) ∧
    (u₁.jRight 1 = normalizedMean .openFlux p ∧
      u₂.jRight 1 - (u₁.jRight 1) ^ 2 = normalizedVariance .openFlux p) :=
  ⟨(openVariance_from_balances hp h₀ h₁ h₂).2,
    (openNetFlux_outlet_moments hp h₀ h₁ h₂).2⟩

theorem normalizedMean_pos (k : MomentModel) {p : ℝ} (hp : 0 < p) :
    0 < normalizedMean k p := by
  cases k <;> simp only [normalizedMean] <;> positivity

@[simp] theorem cvSquared_closed (p : ℝ) : cvSquared .closed p = closedVariance p := by
  simp [cvSquared, normalizedMean, normalizedVariance]

private def openCV (a b p : ℝ) : ℝ := (2 * p + b) / (p + a) ^ 2

theorem cvSquared_resident {p : ℝ} (hp : 0 < p) :
    cvSquared .openResident p = (2 * p + 8) / (p + 2) ^ 2 := by
  unfold cvSquared normalizedMean normalizedVariance openVariance
  have h : p + 2 ≠ 0 := by positivity
  field_simp

theorem cvSquared_flux {p : ℝ} (hp : 0 < p) :
    cvSquared .openFlux p = (2 * p + 5) / (p + 1) ^ 2 := by
  unfold cvSquared normalizedMean normalizedVariance
  have h : p + 1 ≠ 0 := by positivity
  field_simp

private theorem openCV_mem_range {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : 0 < p) :
    openCV a b p ∈ Ioo 0 (b / a ^ 2) := by
  have hb : 0 < b := ha.trans_le hab
  unfold openCV
  refine ⟨by positivity, ?_⟩
  apply (div_lt_div_iff₀ (pow_pos (add_pos hp ha) 2) (pow_pos ha 2)).mpr
  have h : 0 < b * p ^ 2 + 2 * a * (b - a) * p :=
    add_pos_of_pos_of_nonneg (mul_pos hb (pow_pos hp 2))
      (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hab)) hp.le)
  nlinarith only [h]

private theorem openCV_strictAnti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    StrictAntiOn (openCV a b) (Ioi 0) := by
  intro p hp q hq hpq
  have hp' : 0 < p := hp
  have hq' : 0 < q := hq
  have hb := ha.trans_le hab
  unfold openCV
  apply (div_lt_div_iff₀ (pow_pos (add_pos hq' ha) 2) (pow_pos (add_pos hp' ha) 2)).mpr
  have he : (2 * p + b) * (q + a) ^ 2 - (2 * q + b) * (p + a) ^ 2 =
      (q - p) * (2 * p * q + b * (p + q) + 2 * a * (b - a)) := by ring
  have hpos : 0 < 2 * p * q + b * (p + q) + 2 * a * (b - a) :=
    add_pos_of_pos_of_nonneg (by positivity)
      (mul_nonneg (by positivity) (sub_nonneg.mpr hab))
  have h := mul_pos (sub_pos.mpr hpq) hpos
  linarith only [he, h]

private theorem openCV_root {a b c : ℝ} (ha : 0 < a) (hab : 2 * a ≤ b)
    (hc : 0 < c) (hcap : c < b / a ^ 2) :
    let p := (1 - a * c + sqrt (1 + (b - 2 * a) * c)) / c
    0 < p ∧ openCV a b p = c := by
  let s := sqrt (1 + (b - 2 * a) * c)
  have hd : 0 ≤ 1 + (b - 2 * a) * c :=
    add_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr hab) hc.le)
  have hs : 0 ≤ s := sqrt_nonneg _
  have hs2 : s ^ 2 = 1 + (b - 2 * a) * c := sq_sqrt hd
  have hcap' := (lt_div_iff₀ (pow_pos ha 2)).mp hcap
  have hdiff : 0 < s ^ 2 - (a * c - 1) ^ 2 := by
    calc
      0 < c * (b - c * a ^ 2) := mul_pos hc (sub_pos.mpr hcap')
      _ = _ := by rw [hs2]; ring
  have hn : 0 < 1 - a * c + s := by
    by_contra! hn
    have hle : s ≤ a * c - 1 := by linarith
    have hh := mul_le_mul hle hle hs (hs.trans hle)
    nlinarith only [hdiff, hh]
  let p := (1 - a * c + s) / c
  have hp : 0 < p := div_pos hn hc
  change 0 < p ∧ openCV a b p = c
  refine ⟨hp, ?_⟩
  unfold openCV
  apply (div_eq_iff (pow_ne_zero _ (add_pos hp ha).ne')).mpr
  have hpa : p + a = (1 + s) / c := by
    unfold p
    field_simp
    ring
  have hnum : 2 * p + b = (2 * (1 - a * c + s) + b * c) / c := by
    unfold p
    field_simp
  have hsq : 2 * (1 - a * c + s) + b * c = (1 + s) ^ 2 := by
    nlinarith only [hs2]
  rw [hpa, hnum, hsq]
  field_simp

/-- Exact positive inverse for the open resident label. -/
theorem resident_cv_root {c : ℝ} (hc : 0 < c) (hcap : c < 2) :
    let p := (1 - 2 * c + sqrt (1 + 4 * c)) / c
    0 < p ∧ cvSquared .openResident p = c := by
  have h := openCV_root (a := 2) (b := 8) (by norm_num) (by norm_num) hc (by norm_num; exact hcap)
  norm_num at h
  refine ⟨h.1, ?_⟩
  rw [cvSquared_resident h.1]
  exact h.2

/-- Exact positive inverse for the open conservative net-flux label. -/
theorem flux_cv_root {c : ℝ} (hc : 0 < c) (hcap : c < 5) :
    let p := (1 - c + sqrt (1 + 3 * c)) / c
    0 < p ∧ cvSquared .openFlux p = c := by
  have h := openCV_root (a := 1) (b := 5) (by norm_num) (by norm_num) hc (by norm_num; exact hcap)
  norm_num at h
  refine ⟨h.1, ?_⟩
  rw [cvSquared_flux h.1]
  exact h.2

/-- All three scale-free curves are strictly decreasing on the physical domain. -/
theorem cvSquared_strictAnti (k : MomentModel) : StrictAntiOn (cvSquared k) (Ioi 0) := by
  intro p hp q hq hpq
  cases k with
  | closed => simpa only [cvSquared_closed] using closedVariance_strictAnti hp hq hpq
  | openResident =>
    rw [cvSquared_resident hp, cvSquared_resident hq]
    exact openCV_strictAnti (a := 2) (b := 8) (by norm_num) (by norm_num) hp hq hpq
  | openFlux =>
    rw [cvSquared_flux hp, cvSquared_flux hq]
    exact openCV_strictAnti (a := 1) (b := 5) (by norm_num) (by norm_num) hp hq hpq

/-- The attainable scale-free interval is exact for each label. -/
theorem cvSquared_range (k : MomentModel) {p : ℝ} (hp : 0 < p) :
    cvSquared k p ∈ Ioo 0 (cvCeiling k) := by
  cases k with
  | closed => simpa [cvCeiling] using closedVariance_mem_Ioo hp
  | openResident =>
    rw [cvSquared_resident hp]
    have hr := openCV_mem_range (a := 2) (b := 8) (by norm_num) (by norm_num) hp
    norm_num [openCV] at hr
    simpa [cvCeiling] using hr
  | openFlux =>
    rw [cvSquared_flux hp]
    simpa [openCV, cvCeiling] using
      (openCV_mem_range (a := 1) (b := 5) (by norm_num) (by norm_num) hp)

/-- Every scale-free observation inside the label's range has a unique
positive Péclet number. The closed case uses the verified native inverse. -/
theorem cvSquared_exists_unique (k : MomentModel) {c : ℝ} :
    (∃! p : ℝ, 0 < p ∧ cvSquared k p = c) ↔ c ∈ Ioo 0 (cvCeiling k) := by
  constructor
  · rintro ⟨p, hp, -⟩
    rw [← hp.2]
    exact cvSquared_range k hp.1
  · intro hc
    have h : ∃ p : ℝ, 0 < p ∧ cvSquared k p = c := by
      cases k with
      | closed =>
        obtain ⟨p, hp, -⟩ := peclet_exists_unique hc.1 hc.2
        exact ⟨p, hp.1, (cvSquared_closed p).trans hp.2⟩
      | openResident =>
        exact ⟨_, resident_cv_root hc.1 hc.2⟩
      | openFlux =>
        exact ⟨_, flux_cv_root hc.1 hc.2⟩
    obtain ⟨p, hp⟩ := h
    refine ⟨p, hp, ?_⟩
    intro q hq
    rcases lt_trichotomy q p with hlt | he | hlt
    · have hh := cvSquared_strictAnti k hq.1 hp.1 hlt
      linarith [hp.2, hq.2]
    · exact he
    · have hh := cvSquared_strictAnti k hp.1 hq.1 hlt
      linarith [hp.2, hq.2]

/-- The inverse problem for the pair (Péclet number, nominal time scale). -/
def Matches (k : MomentModel) (m s2 : ℝ) (x : ℝ × ℝ) : Prop :=
  0 < x.1 ∧ 0 < x.2 ∧ x.2 * normalizedMean k x.1 = m ∧
    x.2 ^ 2 * normalizedVariance k x.1 = s2

/-- Scale elimination: after the scale-free constraint is met, the mean
determines the unique nominal scale. -/
theorem matches_iff (k : MomentModel) {m s2 p τ : ℝ} (hm : 0 < m) (hp : 0 < p) :
    Matches k m s2 (p, τ) ↔ cvSquared k p = s2 / m ^ 2 ∧ τ = m / normalizedMean k p := by
  have hμ := normalizedMean_pos k hp
  constructor
  · rintro ⟨-, hτ, hm', hv'⟩
    constructor
    · unfold cvSquared
      rw [← hv', ← hm']
      field_simp
    · exact (eq_div_iff hμ.ne').mpr hm'
  · rintro ⟨hc, rfl⟩
    unfold cvSquared at hc
    have he := (div_eq_div_iff (pow_ne_zero _ hμ.ne') (pow_ne_zero _ hm.ne')).mp hc
    refine ⟨hp, div_pos hm hμ, ?_, ?_⟩
    · exact div_mul_cancel₀ _ hμ.ne'
    · field_simp
      nlinarith only [he]

/-- A compatible label determines both positive model parameters uniquely. -/
theorem matches_exists_unique (k : MomentModel) {m s2 : ℝ} (hm : 0 < m) :
    (∃! x : ℝ × ℝ, Matches k m s2 x) ↔ s2 / m ^ 2 ∈ Ioo 0 (cvCeiling k) := by
  constructor
  · rintro ⟨⟨p, τ⟩, h, -⟩
    have hp : 0 < p := h.1
    have hc := ((matches_iff k hm hp).mp h).1
    rw [← hc]
    exact cvSquared_range k hp
  · intro hc
    obtain ⟨p, hp, hu⟩ := (cvSquared_exists_unique k).mpr hc
    let τ := m / normalizedMean k p
    have hfit : Matches k m s2 (p, τ) := (matches_iff k hm hp.1).mpr ⟨hp.2, rfl⟩
    refine ⟨(p, τ), hfit, ?_⟩
    rintro ⟨q, t⟩ hqt
    have hq : 0 < q := hqt.1
    have he := (matches_iff k hm hq).mp hqt
    have hqp : q = p := hu q ⟨hq, he.1⟩
    subst q
    exact Prod.ext rfl he.2

/-- Candidate labels, characterized by their exact attainable scale-free ranges. -/
def modelCandidates (c : ℝ) : Finset MomentModel := by
  classical
  exact Finset.univ.filter fun k => c ∈ Ioo 0 (cvCeiling k)

theorem mem_modelCandidates_iff (k : MomentModel) {m s2 : ℝ} (hm : 0 < m) :
    k ∈ modelCandidates (s2 / m ^ 2) ↔ ∃! x : ℝ × ℝ, Matches k m s2 x := by
  classical
  simpa [modelCandidates] using (matches_exists_unique k (s2 := s2) hm).symm

private theorem model_univ :
    (Finset.univ : Finset MomentModel) = {.closed, .openResident, .openFlux} := by
  classical
  ext k
  cases k <;> simp

/-- Exact count of compatible labels, including all threshold equalities.
Nonpositive scale-free observations fit none of the positive models. -/
theorem modelCandidates_card (c : ℝ) :
    (modelCandidates c).card =
      if c ≤ 0 then 0 else if c < 1 then 3 else if c < 2 then 2 else if c < 5 then 1 else 0 := by
  classical
  by_cases h0 : c ≤ 0
  · simp [modelCandidates, model_univ, cvCeiling, h0, not_lt.mpr h0]
  by_cases h1 : c < 1
  · have h2 : c < 2 := by linarith
    have h5 : c < 5 := by linarith
    have hs : modelCandidates c = {.closed, .openResident, .openFlux} := by
      ext k
      cases k <;> simp_all [modelCandidates, cvCeiling]
    simp [hs, h0, h1]
  by_cases h2 : c < 2
  · have h5 : c < 5 := by linarith
    have hs : modelCandidates c = {.openResident, .openFlux} := by
      ext k
      cases k <;> simp_all [modelCandidates, cvCeiling]
    simp [hs, h0, h1, h2]
  by_cases h5 : c < 5
  · have hs : modelCandidates c = {.openFlux} := by
      ext k
      cases k <;> simp_all [modelCandidates, cvCeiling]
    simp [hs, h0, h1, h2, h5]
  · have hs : modelCandidates c = ∅ := by
      ext k
      cases k <;> simp_all [modelCandidates, cvCeiling]
    simp [hs, h0, h1, h2, h5]

/-- A single strictly positive observation admits all three labels, although
the pair of parameters is unique conditional on each label. -/
theorem three_label_witness (k : MomentModel) :
    ∃! x : ℝ × ℝ, Matches k 1 (1 / 2) x := by
  apply (matches_exists_unique k (m := 1) (s2 := 1 / 2) one_pos).mpr
  cases k <;> norm_num [cvCeiling]

/-- With known nominal scale, the closed mean differs from either open mean. -/
theorem known_scale_closed_separation {p q : ℝ} (hq : 0 < q) :
    normalizedMean .closed p < normalizedMean .openResident q ∧
      normalizedMean .closed p < normalizedMean .openFlux q := by
  simp only [normalizedMean]
  constructor <;> linarith [show 0 < 2 / q by positivity,
    show 0 < 1 / q by positivity]

/-- At equal open normalized means, the conservative net-flux variance is
strictly larger than the resident-concentration variance. Mean alone need
not distinguish these two models when their Péclet numbers differ. -/
theorem known_scale_open_separation {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hm : normalizedMean .openResident p = normalizedMean .openFlux q) :
    normalizedVariance .openFlux q - normalizedVariance .openResident p =
      (normalizedMean .openResident p - 1) + 3 * (normalizedMean .openResident p - 1) ^ 2 ∧
    normalizedVariance .openResident p < normalizedVariance .openFlux q := by
  have hResident : normalizedVariance .openResident p =
      (normalizedMean .openResident p - 1) + 2 * (normalizedMean .openResident p - 1) ^ 2 := by
    unfold normalizedVariance normalizedMean openVariance
    field_simp
    ring
  have hFlux : normalizedVariance .openFlux q =
      2 * (normalizedMean .openFlux q - 1) + 5 * (normalizedMean .openFlux q - 1) ^ 2 := by
    unfold normalizedVariance normalizedMean
    field_simp
    ring
  rw [← hm] at hFlux
  have hpos : 0 < normalizedMean .openResident p - 1 := by
    unfold normalizedMean
    linarith [show 0 < 2 / p by positivity]
  constructor
  · rw [hFlux, hResident]
    ring
  · rw [hFlux, hResident]
    nlinarith only [hpos, sq_nonneg (normalizedMean .openResident p - 1)]

end

end FormalChem.ChemicalEngineering.MixingMomentModels
