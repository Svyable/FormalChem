module

public import FormalChem.Foundations.UncertainPointSlopeModels
public import FormalChem.NuclearAndRadiochemistry.IsochronDating

/-!
# Worst-case isochron age error with uncertainty in both isotope ratios

A suite of closed samples shares one initial daughter ratio and one age `t ≥ 0`. For each sample the
present parent ratio is known to lie in `[l i, u i]`, and the present daughter ratio is read with
error at most `e i`. The estimator may be any function of the readings. An age error is the error in
the age itself: the logarithm in `t = log (1 + m) / rate` is not linearized.

* `mem_ageErrorOf_iff`, `isLeast_ageErrorOf`: the age problem is the slope problem of
  `UncertainPointSlopeRecovery` for the target `log (1 + m)`, scaled by `1 / rate`.
* `isLeast_ageError`: exact least age error of any finite suite, without an upper age limit.
* `ageError_nonempty_iff`: without an age limit, a finite age error is guaranteed exactly when two
  samples have disjoint parent-ratio ranges.
* `isLeast_ageError_two`: the explicit value for two samples.
* `three_samples_suffice_age`: some three samples of a suite do as well as all of them.
* `middle_sample_lowers_ageError`: two samples need not, since a middle sample can lower the error.
* `isLeast_ageDesignError_ends`, `isLeast_ageDesignError_ends_capped`: with parent-ratio error
  `a + r * x` and constant daughter error, the samples with least and greatest parent ratio are
  best, without and with an upper age limit.
* `isLeast_sharedCalibrationError`: a parent-ratio calibration error shared by all samples leaves an
  age error that no number of samples removes.
* `relativeDaughterError_eq_empty`: a relative daughter-ratio error together with an unlimited
  initial ratio guarantees nothing.
* `ageError_known_initial`: a known range for the initial ratio acts as one more sample with no
  parent.

## Provenance
The isochron equation and `Sample` are those of `IsochronDating`. Least-squares isochron fitting
with errors in both ratios is due to McIntyre, Brooks, Compston and Turek (1966) and York (1966,
1969). This file does not model those statistical errors; it treats deterministic error bounds. The
results here are translations of `UncertainPointSlopeRecovery` and `UncertainPointSlopeModels`.

## Physical Scope
- Closed samples with one decay channel, a common age and a common initial daughter ratio.
- All ratios use one stable reference isotope and are dimensionless; `rate` is in inverse time.
- Error bounds are conditional on the measured parent ratios; no distribution is assumed.
- The decay constant is exact. Its uncertainty is not included.
- Positive parent-ratio ranges give samples with positive inventories.
-/

@[expose] public section

namespace FormalChem.NuclearAndRadiochemistry.IsochronAgeError

open Set FormalChem.Foundations.IntervalReadingRecovery
  FormalChem.Foundations.UncertainPointSlopeRecovery IsochronDating

noncomputable section

variable {ι : Type*} {rate : ℝ} {J A K : Set ℝ} {Obs : (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Prop}

/-- A closed sample with initial daughter ratio `b` whose parent ratio at time `t` is `p`. -/
def ofRatios (rate b p t : ℝ) : Sample rate where
  parent := fun v => p * Real.exp (rate * (t - v))
  daughter := fun v => b + p * Real.exp (rate * t) - p * Real.exp (rate * (t - v))
  reference := 1
  reference_pos := zero_lt_one
  parent_law := fun v _ => by
    have := (((hasDerivAt_id v).const_sub t).const_mul rate).exp.const_mul p
    exact (this.congr_deriv (by simp only [id]; ring)).hasDerivWithinAt
  daughter_law := fun v _ => by
    have := ((((hasDerivAt_id v).const_sub t).const_mul rate).exp.const_mul p).const_sub
      (b + p * Real.exp (rate * t))
    exact (this.congr_deriv (by simp only [id]; ring)).hasDerivWithinAt

theorem parentRatio_ofRatios (rate b p t : ℝ) : (ofRatios rate b p t).parentRatio t = p := by
  simp [ofRatios, Sample.parentRatio]

theorem daughterRatio_ofRatios (rate b p t : ℝ) : (ofRatios rate b p t).daughterRatio 0 = b := by
  simp [ofRatios, Sample.daughterRatio]

/-- With positive initial and present ratios, both inventories are positive at all ages. -/
theorem ofRatios_pos {rate b p t v : ℝ} (hr : 0 < rate) (hb : 0 < b) (hp : 0 < p) (hv : 0 ≤ v) :
    0 < (ofRatios rate b p t).parent v ∧ 0 < (ofRatios rate b p t).daughter v := by
  refine ⟨mul_pos hp (Real.exp_pos _), ?_⟩
  have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (show rate * (t - v) ≤ rate * t by linarith [mul_nonneg hr.le hv])) hp.le
  simp only [ofRatios]
  linarith

/-- The state is a common initial daughter ratio in `J` and a common age in `A`. The record `z` is
possible if some suite of closed samples with that state has present parent and daughter ratios that
the measurement model `Obs` allows for `z`. -/
def SuiteReading (rate : ℝ) (J A : Set ℝ) (Obs : (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Prop)
    (θ : ℝ × ℝ) (z : ι → ℝ) : Prop :=
  θ.1 ∈ J ∧ θ.2 ∈ A ∧ ∃ s : ι → Sample rate, (∀ i, (s i).daughterRatio 0 = θ.1) ∧
    Obs (fun i => (s i).parentRatio θ.2) (fun i => (s i).daughterRatio θ.2) z

/-- The errors guaranteed for the age by an arbitrary function of the readings. -/
def ageErrorOf (rate : ℝ) (J A : Set ℝ) (Obs : (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Prop) : Set ℝ :=
  recoveryError (SuiteReading rate J A Obs) Prod.snd

/-- The same measurement model applied to points on a line with intercept and slope `θ`. -/
def LineReading (J K : Set ℝ) (Obs : (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Prop) (θ : ℝ × ℝ)
    (z : ι → ℝ) : Prop :=
  θ.1 ∈ J ∧ θ.2 ∈ K ∧ ∃ p : ι → ℝ, Obs p (fun i => θ.1 + θ.2 * p i) z

/-- The slopes `K` that correspond to the ages `A`. -/
structure IsAgeRange (rate : ℝ) (A K : Set ℝ) : Prop where
  /-- Ages are nonnegative. -/
  nonneg : ∀ t ∈ A, 0 ≤ t
  /-- Slopes are nonnegative. -/
  slope_nonneg : ∀ m ∈ K, 0 ≤ m
  /-- The isochron slope of an age in `A` lies in `K`, and conversely. -/
  mem_iff : ∀ t, t ∈ A ↔ Real.exp (rate * t) - 1 ∈ K

/-- No age limit corresponds to no slope limit. -/
theorem isAgeRange_Ici (hr : 0 < rate) : IsAgeRange rate (Ici 0) (Ici 0) :=
  ⟨fun _ h => h, fun _ h => h, fun _ => (slope_nonneg_iff hr).symm⟩

/-- An age limit `T` corresponds to the slope limit `exp (rate * T) - 1`. -/
theorem isAgeRange_Icc (hr : 0 < rate) (T : ℝ) :
    IsAgeRange rate (Icc 0 T) (Icc 0 (Real.exp (rate * T) - 1)) := by
  refine ⟨fun _ h => h.1, fun _ h => h.1, fun t => ?_⟩
  rw [mem_Icc, mem_Icc, slope_nonneg_iff hr, sub_le_sub_iff_right, Real.exp_le_exp,
    mul_le_mul_iff_right₀ hr]

/-- **The age problem is the line problem for `log (1 + m)`, scaled by `1 / rate`.** This holds for
every measurement model of the two ratios. -/
theorem mem_ageErrorOf_iff (hr : 0 < rate) (hA : IsAgeRange rate A K) {B : ℝ} :
    B / rate ∈ ageErrorOf rate J A Obs ↔
      B ∈ recoveryError (LineReading J K Obs) fun θ => Real.log (1 + θ.2) := by
  rw [ageErrorOf, show B / rate = 1 / rate * B by ring]
  refine mem_recoveryError_reparam (a := 0) (by positivity)
    (fun θ => (θ.1, Real.exp (rate * θ.2) - 1)) ?_ ?_ ?_
  · rintro θ z ⟨hb, ht, s, hs, hz⟩
    refine ⟨hb, (hA.mem_iff _).1 ht, fun i => (s i).parentRatio θ.2, ?_⟩
    have : (fun i => (s i).daughterRatio θ.2) =
        fun i => θ.1 + (Real.exp (rate * θ.2) - 1) * (s i).parentRatio θ.2 :=
      funext ((suite_isochron_iff s (hA.nonneg _ ht) θ.1).1 hs)
    rwa [this] at hz
  · rintro ⟨b, m⟩ z ⟨hb, hm, p, hz⟩
    have hm₀ : 0 < 1 + m := by linarith [hA.slope_nonneg m hm]
    have hslope := (age_from_slope_iff hr hm₀).2 (rfl : Real.log (1 + m) / rate = _)
    have ht : Real.log (1 + m) / rate ∈ A := by
      rw [hA.mem_iff, hslope]; exact hm
    refine ⟨(b, Real.log (1 + m) / rate), by simp only [hslope], hb, ht,
      fun i => ofRatios rate b (p i) (Real.log (1 + m) / rate),
      fun i => daughterRatio_ofRatios _ _ _ _, ?_⟩
    have h := (suite_isochron_iff (fun i => ofRatios rate b (p i) (Real.log (1 + m) / rate))
      (hA.nonneg _ ht) b).1 fun i => daughterRatio_ofRatios _ _ _ _
    simp only [parentRatio_ofRatios, hslope] at h
    simp only [parentRatio_ofRatios, h]
    exact hz
  · intro θ
    simp only [add_sub_cancel, Real.log_exp]
    field_simp
    ring

/-- `IsLeast` form of `mem_ageErrorOf_iff`. -/
theorem isLeast_ageErrorOf (hr : 0 < rate) (hA : IsAgeRange rate A K) {B : ℝ}
    (h : IsLeast (recoveryError (LineReading J K Obs) fun θ => Real.log (1 + θ.2)) B) :
    IsLeast (ageErrorOf rate J A Obs) (B / rate) := by
  refine ⟨(mem_ageErrorOf_iff hr hA).2 h.1, fun C hC => ?_⟩
  rw [div_le_iff₀ hr]
  exact h.2 ((mem_ageErrorOf_iff hr hA).1 (by rwa [mul_div_cancel_right₀ _ hr.ne']))

/-! ### Independent bounds for the two ratios of each sample -/

/-- Each parent ratio lies in `[l i, u i]`; each daughter ratio is read with error at most
`e i`. -/
def BoxModel (l u e : ι → ℝ) (p d z : ι → ℝ) : Prop :=
  ∀ i, p i ∈ Icc (l i) (u i) ∧ |z i - d i| ≤ e i

variable {l u e : ι → ℝ}

/-- The errors guaranteed for the age, with any positive initial ratio and ages in `A`. -/
def ageError (rate : ℝ) (A : Set ℝ) (l u e : ι → ℝ) : Set ℝ :=
  ageErrorOf rate (Ioi 0) A (BoxModel l u e)

theorem lineReading_boxModel : LineReading J K (BoxModel l u e) = Reading l u e J K := by
  funext θ z
  refine propext (and_congr_right' (and_congr_right' ?_))
  constructor
  · rintro ⟨p, hp⟩ i
    exact ⟨p i, hp i⟩
  · intro h
    choose p hp using h
    exact ⟨p, hp⟩

theorem mem_ageError_iff (hr : 0 < rate) (hA : IsAgeRange rate A K) {B : ℝ} :
    B / rate ∈ ageError rate A l u e ↔ B ∈ logError l u e (Ioi 0) K := by
  rw [ageError, mem_ageErrorOf_iff hr hA, lineReading_boxModel, logError]

theorem isLeast_ageError_of (hr : 0 < rate) (hA : IsAgeRange rate A K) {v : ℝ}
    (h : IsLeast (logError l u e (Ioi 0) K) (Real.log (1 + v) / 2)) :
    IsLeast (ageError rate A l u e) (Real.log (1 + v) / (2 * rate)) := by
  rw [← div_div]
  refine isLeast_ageErrorOf hr hA ?_
  rwa [lineReading_boxModel]

/-- **When an age guarantee exists without an age limit.** Some finite age error is guaranteed
exactly when two samples have disjoint parent-ratio ranges. The initial ratio needs no limit. -/
theorem ageError_nonempty_iff [Finite ι] (hr : 0 < rate) (h : IsDesign l u e) :
    (ageError rate (Ici 0) l u e).Nonempty ↔ ∃ i j, u j < l i := by
  rw [← logError_nonempty_iff h isFree_Ioi]
  constructor
  · rintro ⟨B, hB⟩
    exact ⟨B * rate, (mem_ageError_iff hr (isAgeRange_Ici hr)).1
      (by rwa [mul_div_cancel_right₀ _ hr.ne'])⟩
  · rintro ⟨B, hB⟩
    exact ⟨B / rate, (mem_ageError_iff hr (isAgeRange_Ici hr)).2 hB⟩

/-- **Exact least age error of a finite suite, with no age limit.** It is
`log (1 + v) / (2 * rate)`, where `v` is the least `pairValue` of two separated pairs. -/
theorem isLeast_ageError [Finite ι] (hr : 0 < rate) (h : IsDesign l u e)
    (hsep : ∃ i j, u j < l i) :
    ∃ p ∈ pairPoints l u e, ∃ q ∈ pairPoints l u e,
      (∀ p' ∈ pairPoints l u e, ∀ q' ∈ pairPoints l u e, pairValue p q ≤ pairValue p' q') ∧
      IsLeast (ageError rate (Ici 0) l u e) (Real.log (1 + pairValue p q) / (2 * rate)) := by
  obtain ⟨i, j, hij⟩ := hsep
  obtain ⟨p, hp, q, hq, hmin, hB⟩ := isLeast_logError h isFree_Ioi isCap_Ici ⟨0, le_rfl⟩
    ⟨_, .inl ⟨i, j, hij, rfl⟩⟩
  simp only [union_empty] at hp hq hmin
  exact ⟨p, hp, q, hq, hmin, isLeast_ageError_of hr (isAgeRange_Ici hr) hB⟩

/-- **Exact least age error of two samples, with no age limit.** Sample `1` has the larger parent
ratio. The error is set by the larger of the total width of the two parent-ratio ranges and twice
the total daughter-ratio error, relative to the gap between the ranges. -/
theorem isLeast_ageError_two (hr : 0 < rate) {l u e : Fin 2 → ℝ} (h : IsDesign l u e)
    (hsep : u 0 < l 1) :
    IsLeast (ageError rate (Ici 0) l u e)
      (Real.log (1 + max (u 1 - l 1 + (u 0 - l 0)) (2 * (e 1 + e 0)) / (l 1 - u 0)) /
        (2 * rate)) := by
  have hG := sub_pos.2 hsep
  rw [← max_div_div_right hG.le]
  refine isLeast_ageError_of hr (isAgeRange_Ici hr) (isLeast_logError_of_forall_le h isFree_Ioi
    (w := pairPoint l u e 1 0) ⟨1, 0, hsep, rfl⟩ ?_)
  rintro _ ⟨i, j, hij, rfl⟩
  have h₀ := h.le 0
  have h₁ := h.le 1
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hij ⊢
  · linarith
  · linarith
  · exact ⟨le_rfl, le_rfl⟩
  · linarith

/-- **Three samples suffice for the age**, with or without an age limit. -/
theorem three_samples_suffice_age [Finite ι] [Nonempty ι] (hr : 0 < rate) (h : IsDesign l u e)
    {C : Set (ℝ × ℝ)} (hA : IsAgeRange rate A K) (hC : IsCap K C) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : B ∈ ageError rate A l u e) :
    ∃ f : Fin 3 → ι, B ∈ ageError rate A (l ∘ f) (u ∘ f) (e ∘ f) := by
  have h₁ : 0 ≤ Real.exp (2 * (B * rate)) - 1 := by
    linarith [Real.add_one_le_exp (2 * (B * rate)), mul_nonneg hB₀ hr.le]
  have h₂ : Real.log (1 + (Real.exp (2 * (B * rate)) - 1)) / 2 = B * rate := by
    rw [add_sub_cancel, Real.log_exp]; ring
  have h₃ : B = B * rate / rate := (mul_div_cancel_right₀ _ hr.ne').symm
  rw [h₃, mem_ageError_iff hr hA, ← h₂] at hB
  obtain ⟨f, hf⟩ := three_samples_suffice h isFree_Ioi hC h₁ hB
  exact ⟨f, by rw [h₃, mem_ageError_iff hr hA, ← h₂]; exact hf⟩

/-- **A middle sample can lower the age error of the two extremes.** Parent ratios `10 ± 1`,
`20 ± 1`, `30 ± 8` with daughter errors `1`, `5`, `1`. The two extremes alone leave a factor `29/11`
in `exp (rate * t)`, the first two samples a factor `5/2`, and all three a factor `2`. For the slope
this cannot happen: there two samples always suffice. -/
theorem middle_sample_lowers_ageError (hr : 0 < rate) :
    IsLeast (ageError rate (Ici 0) ![9, 22] ![11, 38] ![1, 1])
        (Real.log (29 / 11) / (2 * rate)) ∧
      IsLeast (ageError rate (Ici 0) ![9, 19] ![11, 21] ![1, 5])
        (Real.log (5 / 2) / (2 * rate)) ∧
      IsLeast (ageError rate (Ici 0) ![9, 19, 22] ![11, 21, 38] ![1, 5, 1])
        (Real.log 2 / (2 * rate)) := by
  refine ⟨?_, ?_, ?_⟩
  · convert isLeast_ageError_two hr (l := ![9, 22]) (u := ![11, 38]) (e := ![1, 1])
      ⟨by simp [Fin.forall_fin_two]; norm_num, by simp [Fin.forall_fin_two]⟩
      (by simp; norm_num) using 3
    norm_num
  · convert isLeast_ageError_two hr (l := ![9, 19]) (u := ![11, 21]) (e := ![1, 5])
      ⟨by simp [Fin.forall_fin_two]; norm_num, by simp [Fin.forall_fin_two]⟩
      (by simp; norm_num) using 3
    norm_num
  · have hd : IsDesign (![9, 19, 22] : Fin 3 → ℝ) ![11, 21, 38] ![1, 5, 1] :=
      ⟨by intro i; fin_cases i <;> norm_num, by intro i; fin_cases i <;> norm_num⟩
    have hP : pairPoints (![9, 19, 22] : Fin 3 → ℝ) ![11, 21, 38] ![1, 5, 1] =
        {(1 / 2, 3 / 2), (18 / 11, 4 / 11), (18, 12)} := by
      ext w
      constructor
      · rintro ⟨i, j, hij, rfl⟩
        fin_cases i <;> fin_cases j <;> first | (norm_num at hij; done) | norm_num [pairPoint]
      · rintro (rfl | rfl | rfl)
        · exact ⟨1, 0, by norm_num, by norm_num [pairPoint]⟩
        · exact ⟨2, 0, by norm_num, by norm_num [pairPoint]⟩
        · exact ⟨2, 1, by norm_num, by norm_num [pairPoint]⟩
    obtain ⟨p, hp, q, hq, hmin, hB⟩ := isLeast_ageError hr hd ⟨1, 0, by norm_num⟩
    rw [hP] at hp hq hmin
    have h₁ : pairValue p q ≤ 1 := by
      have := hmin (18 / 11, 4 / 11) (by simp) (1 / 2, 3 / 2) (by simp)
      norm_num [pairValue] at this ⊢
      exact this
    have h₂ : 1 ≤ pairValue p q := by
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> norm_num [pairValue]
    rwa [le_antisymm h₁ h₂, one_add_one_eq_two] at hB

/-! ### Choosing the samples -/

section Ends

variable {p q a r ε : ℝ}

/-- **The least and greatest parent ratios are best.** If parent ratios in `[p, q]` have error at
most `a + r * x` and daughter ratios have a common error `ε`, this is the least age error over all
finite suites and all estimators, with no age limit. -/
theorem isLeast_ageDesignError_ends (hr : 0 < rate) (hp : 0 ≤ p) (hpq : p ≤ q) (ha : 0 ≤ a)
    (hr' : 0 ≤ r) (hε : 0 ≤ ε) (hsep : 0 < q - p - (a + r * p + (a + r * q))) :
    IsLeast {B | ∃ (n : ℕ) (x : Fin n → ℝ), (∀ i, x i ∈ Icc p q) ∧
        B ∈ ageError rate (Ici 0) (lowEnd a r x) (highEnd a r x) fun _ => ε}
      (Real.log (1 + max (endPoint a r ε p q).1 (endPoint a r ε p q).2) / (2 * rate)) := by
  have H := isLeast_logDesignError_ends (J := Ioi 0) isFree_Ioi hp hpq ha hr' hε hsep
  rw [← div_div]
  constructor
  · obtain ⟨n, x, hx, hB⟩ := H.1
    exact ⟨n, x, hx, (mem_ageError_iff hr (isAgeRange_Ici hr)).2 hB⟩
  · rintro B ⟨n, x, hx, hB⟩
    rw [div_le_iff₀ hr]
    refine H.2 ⟨n, x, hx, (mem_ageError_iff hr (isAgeRange_Ici hr)).1 ?_⟩
    rwa [mul_div_cancel_right₀ _ hr.ne']

/-- **The same two samples are best below an age limit `T`**, and this is the least age error. -/
theorem isLeast_ageDesignError_ends_capped {T : ℝ} (hr : 0 < rate) (hp : 0 ≤ p) (hpq : p ≤ q)
    (ha : 0 ≤ a) (hr' : 0 ≤ r) (hε : 0 ≤ ε) (hsep : 0 < q - p - (a + r * p + (a + r * q)))
    (hT : (endPoint a r ε p q).2 ≤ Real.exp (rate * T) - 1) :
    IsLeast {B | ∃ (n : ℕ) (x : Fin n → ℝ), (∀ i, x i ∈ Icc p q) ∧
        B ∈ ageError rate (Icc 0 T) (lowEnd a r x) (highEnd a r x) fun _ => ε}
      (Real.log (1 + cappedValue (Real.exp (rate * T) - 1) (endPoint a r ε p q)) /
        (2 * rate)) := by
  have H := isLeast_logDesignError_ends_capped (J := Ioi 0) isFree_Ioi hp hpq ha hr' hε hsep hT
  rw [← div_div]
  constructor
  · obtain ⟨n, x, hx, hB⟩ := H.1
    exact ⟨n, x, hx, (mem_ageError_iff hr (isAgeRange_Icc hr T)).2 hB⟩
  · rintro B ⟨n, x, hx, hB⟩
    rw [div_le_iff₀ hr]
    refine H.2 ⟨n, x, hx, (mem_ageError_iff hr (isAgeRange_Icc hr T)).1 ?_⟩
    rwa [mul_div_cancel_right₀ _ hr.ne']

end Ends

/-! ### Shared calibration error, relative daughter error, known initial ratio -/

/-- The true parent ratios are `(1 + s) * x i` with one unknown calibration error `|s| ≤ δ`;
daughter ratios are read with error at most `ε`. -/
def SharedCalibrationModel (x : ι → ℝ) (δ ε : ℝ) (p d z : ι → ℝ) : Prop :=
  ∃ s ∈ Icc (-δ) δ, ∀ i, p i = (1 + s) * x i ∧ |z i - d i| ≤ ε

/-- **A shared calibration error of the parent ratio is not removed by more samples.** For any suite
in `[p, q]` with samples at both ends, this is the exact least age error, with no age limit. -/
theorem isLeast_sharedCalibrationError {x : ι → ℝ} {p q δ ε : ℝ} (hr : 0 < rate) (hpq : p < q)
    (hδ : 0 ≤ δ) (hδ₁ : δ < 1) (hε : 0 ≤ ε) (hx : ∀ i, x i ∈ Icc p q) (h₁ : p ∈ range x)
    (h₂ : q ∈ range x) :
    IsLeast (ageErrorOf rate (Ioi 0) (Ici 0) (SharedCalibrationModel x δ ε))
      (Real.log (1 + max (4 * ε / (q - p)) (2 * δ) / (1 - δ)) / (2 * rate)) := by
  rw [← div_div]
  refine isLeast_ageErrorOf hr (isAgeRange_Ici hr) ?_
  have : LineReading (Ioi 0) (Ici 0) (SharedCalibrationModel x δ ε) =
      SharedScaleReading x δ ε (Ioi 0) (Ici 0) := by
    funext θ z
    refine propext (and_congr_right' (and_congr_right' ?_))
    constructor
    · rintro ⟨p, s, hs, h⟩
      exact ⟨s, hs, fun i => by rw [← (h i).1]; exact (h i).2⟩
    · rintro ⟨s, hs, h⟩
      exact ⟨fun i => (1 + s) * x i, s, hs, fun i => ⟨rfl, h i⟩⟩
  rw [this]
  exact isLeast_sharedScaleError isFree_Ioi hpq hδ hδ₁ hε hx h₁ h₂

/-- Exact parent ratios `x i`; daughter ratios are read with relative error at most `r`. -/
def RelativeDaughterModel (x : ι → ℝ) (r : ℝ) (p d z : ι → ℝ) : Prop :=
  ∀ i, p i = x i ∧ |z i - d i| ≤ r * d i

/-- **A relative daughter-ratio error needs a limit on the initial ratio.** Without one, no finite
suite guarantees any finite age error, even with exact parent ratios. -/
theorem relativeDaughterError_eq_empty [Finite ι] {x : ι → ℝ} {r : ℝ} (hr : 0 < rate)
    (hx : ∀ i, 0 ≤ x i) (hr' : 0 < r) :
    ageErrorOf rate (Ioi 0) (Ici 0) (RelativeDaughterModel x r) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun B hB => ?_
  rw [show B = B * rate / rate from (mul_div_cancel_right₀ _ hr.ne').symm,
    mem_ageErrorOf_iff hr (isAgeRange_Ici hr)] at hB
  have hline : ∀ θ z, RelativeReading x r (Ioi 0) (Ici 0) θ z →
      LineReading (Ioi 0) (Ici 0) (RelativeDaughterModel x r) θ z :=
    fun θ z ⟨hb, hm, h⟩ => ⟨hb, hm, x, fun i => ⟨rfl, h i⟩⟩
  have := recoveryError_mono hline hB
  rw [relativeReading_eq_empty hx hr' (τ := fun m => Real.log (1 + m))] at this
  · exact this
  · refine not_bddAbove_iff.2 fun y => ⟨_, ⟨Real.exp (|y| + 1) - 1, ?_, rfl⟩, ?_⟩
    · simp only [mem_Ici]; linarith [Real.add_one_le_exp (|y| + 1), abs_nonneg y]
    · simp only [add_sub_cancel, Real.log_exp]; linarith [le_abs_self y]

/-- **A known range for the initial ratio is one more sample.** Limiting the initial ratio to
`[b₀, b₁]`, `0 < b₀`, has exactly the effect of a sample without parent whose daughter ratio is read
with error `(b₁ - b₀) / 2`. -/
theorem ageError_known_initial {b₀ b₁ : ℝ} (hr : 0 < rate) (hb : 0 < b₀)
    (hA : IsAgeRange rate A K) :
    ageErrorOf rate (Icc b₀ b₁) A (BoxModel l u e) =
      ageError rate A (fun o : Option ι => o.elim 0 l) (fun o => o.elim 0 u)
        fun o => o.elim ((b₁ - b₀) / 2) e := by
  ext B
  rw [show B = B * rate / rate from (mul_div_cancel_right₀ _ hr.ne').symm,
    mem_ageErrorOf_iff hr hA, mem_ageError_iff hr hA, lineReading_boxModel, logError,
    recoveryError_known_intercept (J := Ioi 0) (fun b hb' => hb.trans_le hb'.1)
      fun m => Real.log (1 + m)]

end

end FormalChem.NuclearAndRadiochemistry.IsochronAgeError
