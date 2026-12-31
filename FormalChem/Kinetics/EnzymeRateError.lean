module

public import FormalChem.Foundations.SaturatingRateRecovery
public import FormalChem.Kinetics.EnzymeInhibition

/-!
# Worst-case errors of the maximum enzyme rate and the Michaelis constant

Initial rates of an uninhibited enzyme are read at finitely many substrate concentrations. The
estimator may be any function of the readings. The Michaelis constant is known to be at most `C`.

Relative reading error `r`: the reading is within `r` times the true rate.
* `isLeast_logVmaxError`: the exact least error of the logarithm of the maximum rate over all finite
  sets of concentrations in `[p, q]`. The two concentrations `p` and `q` attain it.
* `isLeast_michaelisConstantError`: the same for the Michaelis constant.
* `vmaxError_eq_empty`, `logVmaxError_eq_empty`, `michaelisConstantError_eq_empty`: without a cap on
  the Michaelis constant nothing is guaranteed.
* `middle_reading_lowers_error`: if one reading is more accurate than the others, a middle
  concentration can lower the error below that of the two ends.

Absolute reading error `δ`: the reading is within `δ` of the true rate.
* `isLeast_vmaxError_absolute`: the exact least error of the maximum rate itself. The best partner
  of `q` is `max p (bestLow C q)`, which can lie strictly between `p` and `q`.
* `isLeast_michaelisConstantError_absolute`: the readings say nothing about the Michaelis constant.

## Provenance
The rate law and its parameters are those of `EnzymeInhibition` and `QSSA`. The results are
translations of `SaturatingRateRecovery`; see there for the classical linearizations.

## Physical Scope
- Quasi-steady-state initial rates without inhibitor; `C` and concentrations share one unit.
- The rate law is exact; substrate concentrations are exact; only the rates are uncertain.
- Relative error describes readings with proportional error, absolute error a fixed detection noise.
  Both are deterministic bounds; no distribution is assumed.
-/

@[expose] public section

namespace FormalChem.Kinetics.EnzymeRateError

open Set FormalChem.Foundations IntervalReadingRecovery ConfusableSettings SaturatingRateRecovery
  EnzymeInhibition
open FormalChem.Biochemistry.QSSA (MMParams)

noncomputable section

variable {ι : Type*} {r δ C p q : ℝ} {K : Set ℝ}

/-- The enzyme `P`, with Michaelis constant in `K`, can give the readings `z` at the substrate
concentrations `x`, when reading `i` is within `e i` of the true rate `v`; `e i` may depend on
`v`. -/
def AssayReading (e : ι → ℝ → ℝ) (K : Set ℝ) (x : ι → ℝ) (P : MMParams) (z : ι → ℝ) : Prop :=
  P.K_M ∈ K ∧ ∀ i, |z i - rate P (x i) 0 0| ≤ e i (rate P (x i) 0 0)

/-- The errors for the target `τ` guaranteed by some finite set of concentrations in `S`, when all
readings have the same error law `e`. -/
def assayDesignError (e : ℝ → ℝ) (K S : Set ℝ) (τ : MMParams → ℝ) : Set ℝ :=
  {B | ∃ (n : ℕ) (x : Fin n → ℝ), (∀ i, x i ∈ S) ∧
    B ∈ recoveryError (AssayReading (fun _ => e) K x) τ}

theorem vmax_pos (P : MMParams) : 0 < vmax P := mul_pos P.hk2 P.he0

/-- The uninhibited rate is the saturating rate law. -/
theorem rate_eq_velocity (P : MMParams) {s : ℝ} (hs : 0 ≤ s) :
    rate P s 0 0 = SaturatingRateRecovery.velocity (vmax P, P.K_M) s := by
  rw [rate_eq P hs le_rfl le_rfl, SaturatingRateRecovery.velocity]
  simp only [add_zero, mul_one]

/-- Every positive maximum rate and Michaelis constant belong to some enzyme. -/
theorem exists_params {V M : ℝ} (hV : 0 < V) (hM : 0 < M) :
    ∃ P : MMParams, vmax P = V ∧ P.K_M = M :=
  ⟨⟨M⁻¹, 0, 1, V, 1, inv_pos.2 hM, le_rfl, one_pos, hV, one_pos⟩, by simp [vmax],
    by simp [MMParams.K_M]⟩

/-- **Enzymes and rate-law states have the same guaranteed errors.** The functions `lo` and `hi` are
the ends of the readings allowed by the error law `e`. -/
theorem assayError_eq {e lo hi : ℝ → ℝ} {x : ι → ℝ} (hlo : ∀ v, lo v = v - e v)
    (hhi : ∀ v, hi v = v + e v) (hx : ∀ i, 0 ≤ x i) (τ : ℝ × ℝ → ℝ) :
    recoveryError (AssayReading (fun _ => e) K x) (fun P => τ (vmax P, P.K_M)) =
      recoveryError (BandReading (fun θ s => lo (SaturatingRateRecovery.velocity θ s))
        (fun θ s => hi (SaturatingRateRecovery.velocity θ s)) (rateStates K) x) τ := by
  refine recoveryError_pullback (fun P : MMParams => (vmax P, P.K_M)) (fun P z => ?_) ?_ τ
  · refine and_congr ⟨fun h => ⟨vmax_pos P, P.K_M_pos, h⟩, fun h => h.2.2⟩
      (forall_congr' fun i => ?_)
    simp only [hlo, hhi, rate_eq_velocity P (hx i), abs_sub_le_iff]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  · rintro ⟨V, M⟩ z ⟨⟨hV, hM, -⟩, -⟩
    obtain ⟨P, h₁, h₂⟩ := exists_params hV hM
    exact ⟨P, by rw [h₁, h₂]⟩

/-- `assayError_eq` for all finite sets of concentrations in an interval. -/
theorem assayDesignError_eq {e lo hi : ℝ → ℝ} (hlo : ∀ v, lo v = v - e v)
    (hhi : ∀ v, hi v = v + e v) (hp : 0 ≤ p) (τ : ℝ × ℝ → ℝ) :
    assayDesignError e K (Icc p q) (fun P => τ (vmax P, P.K_M)) =
      designError (fun θ s => lo (SaturatingRateRecovery.velocity θ s))
        (fun θ s => hi (SaturatingRateRecovery.velocity θ s)) (rateStates K) (Icc p q) τ := by
  ext B
  refine exists_congr fun n => exists_congr fun x => and_congr_right fun hx => ?_
  rw [assayError_eq hlo hhi fun i => hp.trans (hx i).1]

/-! ### Relative reading error -/

theorem relative_low (r v : ℝ) : (1 - r) * v = v - r * v := by ring

theorem relative_high (r v : ℝ) : (1 + r) * v = v + r * v := by ring

/-- **Exact least error of the maximum rate, on the logarithmic scale**, over all finite sets of
substrate concentrations in `[p, q]` and all estimators, for readings with relative error `r` and a
Michaelis constant of at most `C`. With `R = (1 + r) / (1 - r)` the guaranteed factor is the smaller
of `R * (C + q) / q` and `((R ^ 2 - 1) * (C + q) + (q - p)) / (R * (q - p))`. -/
theorem isLeast_logVmaxError (hr : 0 ≤ r) (hr' : r < 1) (hC : 0 < C) (hp : 0 < p) (hpq : p < q) :
    IsLeast (assayDesignError (fun v => r * v) (Iic C) (Icc p q) fun P => Real.log (vmax P))
      (Real.log (min ((1 + r) / (1 - r) * (C + q) / q)
        (((((1 + r) / (1 - r)) ^ 2 - 1) * (C + q) + (q - p)) /
          ((1 + r) / (1 - r) * (q - p)))) / 2) := by
  have h := isLeast_logScaleError (α := 1 - r) (β := 1 + r) (by linarith) (by linarith) hC hp hpq
  rw [scaleFactor_eq_min ((one_le_div (by linarith)).2 (by linarith)) hC hp hpq] at h
  rw [assayDesignError_eq (relative_low r) (relative_high r) hp.le fun θ => Real.log θ.1]
  exact h

/-- The two extreme concentrations attain `isLeast_logVmaxError`. -/
theorem isLeast_logVmaxError_ends (hr : 0 ≤ r) (hr' : r < 1) (hC : 0 < C) (hp : 0 < p)
    (hpq : p < q) :
    IsLeast (recoveryError (AssayReading (fun _ v => r * v) (Iic C) ![p, q])
        fun P => Real.log (vmax P))
      (Real.log (min ((1 + r) / (1 - r) * (C + q) / q)
        (((((1 + r) / (1 - r)) ^ 2 - 1) * (C + q) + (q - p)) /
          ((1 + r) / (1 - r) * (q - p)))) / 2) := by
  have h := isLeast_logScaleError_two (α := 1 - r) (β := 1 + r) (by linarith) (by linarith) hC hp
    hpq
  rw [scaleFactor_eq_min ((one_le_div (by linarith)).2 (by linarith)) hC hp hpq] at h
  rw [assayError_eq (relative_low r) (relative_high r)
    (by simp [Fin.forall_fin_two, hp.le, (hp.trans hpq).le]) fun θ => Real.log θ.1]
  exact h

/-- **Exact least error of the Michaelis constant** over all finite sets of substrate concentrations
in `[p, q]` and all estimators, for readings with relative error `r`. The value `C / 2` is what is
known without any reading. -/
theorem isLeast_michaelisConstantError (hr : 0 ≤ r) (hr' : r < 1) (hC : 0 < C) (hp : 0 < p)
    (hpq : p < q) :
    IsLeast (assayDesignError (fun v => r * v) (Iic C) (Icc p q) MMParams.K_M)
      (min C ((((1 + r) / (1 - r)) ^ 2 - 1) * (C + p) * (C + q) /
        ((((1 + r) / (1 - r)) ^ 2 - 1) * (C + q) + (q - p))) / 2) := by
  have h := isLeast_halfPointError (α := 1 - r) (β := 1 + r) (by linarith) (by linarith) hC hp hpq
  rw [halfPointGap_eq_min ((one_le_div (by linarith)).2 (by linarith)) hC hp hpq] at h
  have h' := assayDesignError_eq (K := Iic C) (q := q) (relative_low r) (relative_high r) hp.le
    Prod.snd
  exact h'.symm ▸ h

/-- Without a cap on the Michaelis constant no target that grows along proportional changes of both
constants has a guaranteed error. -/
theorem assayError_eq_empty [Finite ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i) (hr : 0 < r) (hr' : r < 1)
    {τ : ℝ × ℝ → ℝ} (hτ : ∀ M, 0 < M → ∀ D, ∃ c, 1 ≤ c ∧ D < τ (c, c * M) - τ (1, M)) :
    recoveryError (AssayReading (fun _ v => r * v) univ x) (fun P => τ (vmax P, P.K_M)) = ∅ := by
  rw [assayError_eq (relative_low r) (relative_high r) fun i => (hx i).le]
  exact relativeRateError_eq_empty hx (by linarith) (by linarith) hτ

/-- **Without a cap on the Michaelis constant, no guarantee for the logarithm of the maximum
rate.** -/
theorem logVmaxError_eq_empty [Finite ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i) (hr : 0 < r)
    (hr' : r < 1) :
    recoveryError (AssayReading (fun _ v => r * v) univ x) (fun P => Real.log (vmax P)) = ∅ := by
  refine assayError_eq_empty hx hr hr' (τ := fun θ => Real.log θ.1) fun M _ D =>
    ⟨Real.exp (|D| + 1), ?_, ?_⟩
  · exact Real.one_le_exp (by positivity)
  · simp only [Real.log_exp, Real.log_one]
    linarith [le_abs_self D]

/-- **Without a cap on the Michaelis constant, no guarantee for the maximum rate.** -/
theorem vmaxError_eq_empty [Finite ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i) (hr : 0 < r) (hr' : r < 1) :
    recoveryError (AssayReading (fun _ v => r * v) univ x) vmax = ∅ := by
  refine assayError_eq_empty hx hr hr' (τ := Prod.fst) fun M _ D => ⟨|D| + 2, ?_, ?_⟩
  · linarith [abs_nonneg D]
  · simp only
    linarith [le_abs_self D]

/-- **Without a cap on the Michaelis constant, no guarantee for the Michaelis constant.** -/
theorem michaelisConstantError_eq_empty [Finite ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i) (hr : 0 < r)
    (hr' : r < 1) :
    recoveryError (AssayReading (fun _ v => r * v) univ x) MMParams.K_M = ∅ := by
  refine assayError_eq_empty hx hr hr' (τ := Prod.snd) fun M hM D =>
    ⟨1 + (|D| + 1) / M, ?_, ?_⟩
  · have : 0 ≤ (|D| + 1) / M := by positivity
    linarith
  · have : (|D| + 1) / M * M = |D| + 1 := div_mul_cancel₀ _ hM.ne'
    simp only
    linarith [le_abs_self D]

/-- **A better middle reading can beat the two ends.** Concentrations `1` and `3` with relative
error `1 / 3` and a Michaelis constant of at most `1` leave the least error `log (8 / 3) / 2`; an
exact reading at the concentration `2` guarantees `log (3 / 2) / 2`. With equal relative errors this
cannot happen, by `isLeast_logVmaxError`. -/
theorem middle_reading_lowers_error :
    IsLeast (recoveryError (AssayReading (fun _ v => 1 / 3 * v) (Iic 1) ![1, 3])
        fun P => Real.log (vmax P)) (Real.log (8 / 3) / 2) ∧
      Real.log (3 / 2) / 2 ∈ recoveryError
        (AssayReading (fun i v => (![1 / 3, 0, 1 / 3] : Fin 3 → ℝ) i * v) (Iic 1) ![1, 2, 3])
        fun P => Real.log (vmax P) := by
  constructor
  · convert isLeast_logVmaxError_ends (r := 1 / 3) (C := 1) (p := 1) (q := 3) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 3
    norm_num [min_def]
  · rw [mem_recoveryError_iff]
    rintro P P' z ⟨-, hz⟩ ⟨hC, hz'⟩
    have hC' : P'.K_M ≤ 1 := hC
    have h₁ := hz 1
    have h₂ := hz' 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul, abs_nonpos_iff,
      sub_eq_zero] at h₁ h₂
    rw [h₁, rate_eq_velocity P (by norm_num), rate_eq_velocity P' (by norm_num),
      SaturatingRateRecovery.velocity, SaturatingRateRecovery.velocity] at h₂
    have hK := P.K_M_pos
    have hK' := P'.K_M_pos
    have hV := vmax_pos P
    have hV' := vmax_pos P'
    rw [div_eq_div_iff (by linarith) (by linarith)] at h₂
    have h₃ : vmax P' ≤ 3 / 2 * vmax P := by
      have h₄ := mul_nonneg hV'.le hK.le
      have h₅ := mul_nonneg hV.le (sub_nonneg.2 hC')
      linarith
    have h₄ := Real.log_le_log hV' h₃
    rw [Real.log_mul (by norm_num) hV.ne'] at h₄
    linarith

/-! ### Absolute reading error -/

/-- **Exact least error of the maximum rate for absolute reading error `δ`**, over all finite sets
of substrate concentrations in `[p, q]` and all estimators. -/
theorem isLeast_vmaxError_absolute (hC : 0 < C) (hp : 0 < p) (hpq : p < q) (hδ : 0 ≤ δ) :
    IsLeast (assayDesignError (fun _ => δ) (Iic C) (Icc p q) vmax)
      (δ * scaleRadius C q (max p (bestLow C q))) := by
  have h := assayDesignError_eq (K := Iic C) (q := q) (e := fun _ => δ) (lo := fun v => v - δ)
    (hi := fun v => v + δ) (fun _ => rfl) (fun _ => rfl) hp.le Prod.fst
  exact h.symm ▸ isLeast_scaleDesignError hC hp hpq hδ

/-- The least error of the maximum rate for two given concentrations. -/
theorem isLeast_vmaxError_absolute_two (hC : 0 < C) (hp : 0 < p) (hpq : p < q) (hδ : 0 ≤ δ) :
    IsLeast (recoveryError (AssayReading (fun _ _ => δ) (Iic C) ![p, q]) vmax)
      (δ * scaleRadius C q p) := by
  have h := assayError_eq (K := Iic C) (x := ![p, q]) (e := fun _ => δ) (lo := fun v => v - δ)
    (hi := fun v => v + δ) (fun _ => rfl) (fun _ => rfl)
    (by simp [Fin.forall_fin_two, hp.le, (hp.trans hpq).le]) Prod.fst
  exact h.symm ▸ isLeast_scaleError_two hC hp hpq hδ

/-- **Absolute reading error says nothing about the Michaelis constant.** For every choice of
concentrations the least error is `C / 2`, the same as without readings. -/
theorem isLeast_michaelisConstantError_absolute {x : ι → ℝ} (hC : 0 < C) (hx : ∀ i, 0 < x i)
    (hδ : 0 < δ) :
    IsLeast (recoveryError (AssayReading (fun _ _ => δ) (Iic C) x) MMParams.K_M) (C / 2) := by
  have h := assayError_eq (K := Iic C) (e := fun _ => δ) (lo := fun v => v - δ)
    (hi := fun v => v + δ) (fun _ => rfl) (fun _ => rfl) (fun i => (hx i).le) Prod.snd
  exact h.symm ▸ isLeast_halfPointError_absolute hC hx hδ

end

end FormalChem.Kinetics.EnzymeRateError
