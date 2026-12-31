module

public import FormalChem.AnalyticalChemistry.StandardAdditionAndInternalStandard
public import FormalChem.Foundations.WorstCaseRecovery
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Worst-case error of standard addition

A sample holds an unknown amount `c` of analyte in a matrix with unknown factor `α`. Portions are
spiked with nominal amounts `x i` in `[0, q]` and read. The true spike is within `e` times the
nominal one, and the reading is within `r` times the blank-free signal. The estimator may be any
function of the readings, and any finite number of spikes, repeats included, is allowed.

* `isLeast_logAmountError`: if `c ≤ C`, the exact least worst-case error of `log c` is
  `log (amountFactor r e q C) / 2`. With `R = (1 + r) / (1 - r)` the factor is
  `(R ^ 2 * (C + (1 + e) * q) - C) / ((1 - e) * q)`.
* `isLeast_amountError`: the exact least worst-case error of `c` itself is
  `(C - C / amountFactor r e q C) / 2`.
* `isLeast_logAmountError_ends`, `isLeast_amountError_ends`: the unspiked sample and the largest
  spike attain both. Under equal relative errors no intermediate spike lowers the guaranteed error.
* `amountError_eq_empty`, `logAmountError_eq_empty`: without a cap on `c`, inexact readings
  guarantee nothing, for any finite set of spikes of any size.
* `isLeast_logAmountError_exact_readings`: without a cap, exact readings and inexact spikes still
  leave the finite logarithmic error `log ((1 + e) / (1 - e)) / 2`.

## Provenance
The signal law is `additionSignal`. For the variance of the estimate, optimality of a two-point
design at zero and a largest spike, when the measurement error does not decrease with the signal,
was derived by Gössler, Hofer and Goessler (2026, preprint, arXiv:2606.07406); see also the earlier
design studies they cite. The statements here concern the worst case over bounded errors instead.
The reduction to pairs of states is `mem_recoveryError_iff`. For exact spikes the comparison of two
samples is the classical linearization `s / v = K / V + s / V` of the saturating rate law, with the
amount in the place of `K`; the spike error is the added ingredient.

## Physical Scope
- Linear working range on a common final-volume basis; spike and native analyte respond equally.
- The matrix factor is unknown, positive and common to all portions; the blank `b` is known. With an
  unknown blank the amount is not determined: `(c, b)` and `(c + d, b - α * k * d)` give the same
  signals. The bias from an ignored blank is `amount_bias`.
- `c`, `C`, `q` and the spikes share one unit; `r` and `e` are dimensionless and below one.
- Relative errors describe readings and pipetting with proportional error. They are deterministic
  bounds; no distribution is assumed, and averaging repeats is not modelled.
- Dropping the cap `C` removes every guarantee as soon as `r > 0`.
-/

@[expose] public section

namespace FormalChem.AnalyticalChemistry.StandardAdditionError

open Set FormalChem.Foundations.WorstCaseRecovery StandardAdditionAndInternalStandard

noncomputable section

variable {ι : Type*} {k b r e q C : ℝ} {K : Set ℝ} {τ : ℝ → ℝ}

/-- The state `θ`, with matrix factor `θ.1` and native amount `θ.2` in `K`, can give the readings
`z` at the nominal spikes `x`: some true spike `a` lies within `e * x i` of `x i`, and the reading
lies within `r` times the blank-free signal of the signal. -/
def SpikeReading (k b r e : ℝ) (K : Set ℝ) (x : ι → ℝ) (θ : ℝ × ℝ) (z : ι → ℝ) : Prop :=
  0 < θ.1 ∧ 0 < θ.2 ∧ θ.2 ∈ K ∧ ∀ i, ∃ a, |a - x i| ≤ e * x i ∧
    |z i - additionSignal θ.1 k b θ.2 a| ≤ r * additionSignal θ.1 k 0 θ.2 a

/-- The errors for the target `τ c` guaranteed by some finite set of nominal spikes in `[0, q]`. -/
def spikeDesignError (k b r e q : ℝ) (K : Set ℝ) (τ : ℝ → ℝ) : Set ℝ :=
  {B | ∃ (n : ℕ) (x : Fin n → ℝ), (∀ i, x i ∈ Icc 0 q) ∧
    B ∈ recoveryError (SpikeReading k b r e K x) fun θ => τ θ.2}

/-- The largest ratio of two amounts, the larger one being `C`, that the unspiked sample and the
spike `q` cannot tell apart. -/
def amountFactor (r e q C : ℝ) : ℝ :=
  (((1 + r) / (1 - r)) ^ 2 * (C + (1 + e) * q) - C) / ((1 - e) * q)

theorem one_le_ratio_sq (hr : 0 ≤ r) (hr' : r < 1) : 1 ≤ ((1 + r) / (1 - r)) ^ 2 :=
  one_le_pow₀ ((one_le_div (by linarith)).2 (by linarith))

theorem one_le_amountFactor (hr : 0 ≤ r) (hr' : r < 1) (he : 0 ≤ e) (he' : e < 1) (hq : 0 < q)
    (hC : 0 < C) : 1 ≤ amountFactor r e q C := by
  have hD : 0 < (1 - e) * q := mul_pos (by linarith) hq
  have hG : 0 ≤ e * q := mul_nonneg he hq.le
  rw [amountFactor, one_le_div hD]
  have := mul_le_mul_of_nonneg_right (one_le_ratio_sq hr hr')
    (show 0 ≤ C + (1 + e) * q by nlinarith)
  linarith

/-- A reading lies between the least and the largest reading that the state allows. -/
theorem reading_mem_band {α c s y : ℝ} (hk : 0 < k) (hr : 0 ≤ r) (hr' : r < 1) (hα : 0 < α)
    (h : ∃ a, |a - s| ≤ e * s ∧ |y - additionSignal α k b c a| ≤ r * additionSignal α k 0 c a) :
    (1 - r) * (α * k * (c + (1 - e) * s)) ≤ y - b ∧
      y - b ≤ (1 + r) * (α * k * (c + (1 + e) * s)) := by
  obtain ⟨a, ha, hy⟩ := h
  rw [additionSignal, additionSignal, add_zero, abs_le] at hy
  rw [abs_le] at ha
  have hm : 0 < α * k := mul_pos hα hk
  have h₁ : (1 - r) * (α * k * (c + (1 - e) * s)) ≤ (1 - r) * (α * k * (c + a)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hm.le) (by linarith)
  have h₂ : (1 + r) * (α * k * (c + a)) ≤ (1 + r) * (α * k * (c + (1 + e) * s)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hm.le) (by linarith)
  constructor <;> linarith

/-- Two states that share their readings of the unspiked sample and of the spike `q` have amounts
bound by one inequality, free of the matrix factors. -/
theorem amount_le_of_shared (hk : 0 < k) (hr : 0 ≤ r) (hr' : r < 1) {θ θ' : ℝ × ℝ}
    {z : Fin 2 → ℝ} (h : SpikeReading k b r e K ![0, q] θ z)
    (h' : SpikeReading k b r e K ![0, q] θ' z) (hq : 0 < θ'.2 + (1 + e) * q) :
    (1 - e) * q * θ'.2 ≤
      θ.2 * (((1 + r) / (1 - r)) ^ 2 * (θ'.2 + (1 + e) * q) - θ'.2) := by
  obtain ⟨hα, _, -, hz⟩ := h
  obtain ⟨hα', hc', -, hz'⟩ := h'
  have h₀ := (reading_mem_band hk hr hr' hα (hz 0)).2
  have h₀' := (reading_mem_band hk hr hr' hα' (hz' 0)).1
  have h₁ := (reading_mem_band hk hr hr' hα (hz 1)).1
  have h₁' := (reading_mem_band hk hr hr' hα' (hz' 1)).2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at h₀ h₀' h₁ h₁'
  have hm : 0 < θ.1 * k := mul_pos hα hk
  have k₁ := mul_le_mul_of_nonneg_left (h₁.trans h₁') (mul_nonneg (sub_nonneg.2 hr'.le) hc'.le)
  have k₂ := mul_le_mul_of_nonneg_left (h₀'.trans h₀)
    (mul_nonneg (by linarith : 0 ≤ 1 + r) hq.le)
  have k₃ : θ.1 * k * ((1 - r) ^ 2 * (θ'.2 * (θ.2 + (1 - e) * q))) ≤
      θ.1 * k * ((1 + r) ^ 2 * (θ.2 * (θ'.2 + (1 + e) * q))) := by linarith
  have k₄ := le_of_mul_le_mul_left k₃ hm
  have k₅ : θ'.2 * (θ.2 + (1 - e) * q) ≤
      ((1 + r) / (1 - r)) ^ 2 * (θ.2 * (θ'.2 + (1 + e) * q)) := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos (sub_pos.2 hr') 2)]
    linarith
  linarith

/-- **The extreme pair.** The amounts `C` and `C / amountFactor r e q C`, with suitable matrix
factors, share a record at every set of spikes in `[0, q]`. -/
theorem exists_shared_record (hk : 0 < k) (hr : 0 ≤ r) (hr' : r < 1) (he : 0 ≤ e) (he' : e < 1)
    (hq : 0 < q) (hC : 0 < C) (hCK : C ∈ K) (hcK : C / amountFactor r e q C ∈ K) {x : ι → ℝ}
    (hx : ∀ i, x i ∈ Icc 0 q) :
    ∃ α z, SpikeReading k b r e K x (α, C / amountFactor r e q C) z ∧
      SpikeReading k b r e K x (1, C) z := by
  have hW := one_pos.trans_le (one_le_amountFactor hr hr' he he' hq hC)
  have hWD : amountFactor r e q C * ((1 - e) * q) =
      ((1 + r) / (1 - r)) ^ 2 * (C + (1 + e) * q) - C :=
    div_mul_cancel₀ _ (mul_pos (sub_pos.2 he') hq).ne'
  have hR : 0 < (1 + r) / (1 - r) := div_pos (by linarith) (by linarith)
  have hRr : (1 - r) * ((1 + r) / (1 - r)) = 1 + r := by
    have : 1 - r ≠ 0 := by linarith
    field_simp
  generalize amountFactor r e q C = W at *
  generalize (1 + r) / (1 - r) = R at *
  have hG : 0 ≤ (1 + e) * q := by positivity
  obtain ⟨A, hA⟩ : ∃ A, A = C / R := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = R * (C + (1 + e) * q) := ⟨_, rfl⟩
  have hA₀ : 0 < A := hA ▸ div_pos hC hR
  have hE₀ : 0 < E := hE ▸ mul_pos hR (by linarith)
  have hRA : R * A = C := by rw [hA]; field_simp
  have h₁ : W / R * (C / W) = A := by rw [hA]; field_simp
  have h₂ : W / R * ((1 - e) * q) = E - A := by
    rw [div_mul_eq_mul_div, hWD, hE, hA, sub_div, pow_two, mul_assoc,
      mul_div_cancel_left₀ _ hR.ne']
  have h₃ : (1 + r) * A = (1 - r) * C := by rw [← hRr, mul_assoc, hRA]
  have h₄ : (1 - r) * E = (1 + r) * (C + (1 + e) * q) := by rw [hE, ← mul_assoc, hRr]
  refine ⟨W / R, fun i => b + k * ((1 - x i / q) * ((1 + r) * A) + x i / q * ((1 - r) * E)),
    ⟨div_pos hW hR, div_pos hC hW, hcK, fun i => ⟨(1 - e) * x i, ?_, ?_⟩⟩,
    ⟨one_pos, hC, hCK, fun i => ⟨(1 + e) * x i, ?_, ?_⟩⟩⟩
  · rw [show (1 - e) * x i - x i = -(e * x i) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg he (hx i).1)]
  · have ht₀ : 0 ≤ x i / q := div_nonneg (hx i).1 hq.le
    have ht₁ : 0 ≤ 1 - x i / q := sub_nonneg.2 ((div_le_one hq).2 (hx i).2)
    have hxt : x i = x i / q * q := (div_mul_cancel₀ _ hq.ne').symm
    have hS : W / R * k * (C / W + (1 - e) * x i) =
        k * ((1 - x i / q) * A + x i / q * E) := by
      calc W / R * k * (C / W + (1 - e) * x i)
          = W / R * k * (C / W + (1 - e) * (x i / q * q)) := by rw [← hxt]
        _ = k * (W / R * (C / W) + x i / q * (W / R * ((1 - e) * q))) := by ring
        _ = k * ((1 - x i / q) * A + x i / q * E) := by rw [h₁, h₂]; ring
    simp only [additionSignal, hS]
    generalize x i / q = t at *
    have p₁ : 0 ≤ k * r * ((1 - t) * A) := by positivity
    have p₂ : 0 ≤ k * r * (t * E) := by positivity
    rw [abs_le]
    constructor <;> linarith
  · rw [show (1 + e) * x i - x i = e * x i by ring, abs_of_nonneg (mul_nonneg he (hx i).1)]
  · have ht₀ : 0 ≤ x i / q := div_nonneg (hx i).1 hq.le
    have ht₁ : 0 ≤ 1 - x i / q := sub_nonneg.2 ((div_le_one hq).2 (hx i).2)
    have hxt : x i = x i / q * q := (div_mul_cancel₀ _ hq.ne').symm
    have hS : 1 * k * (C + (1 + e) * x i) = k * (C + x i / q * ((1 + e) * q)) := by
      calc 1 * k * (C + (1 + e) * x i) = 1 * k * (C + (1 + e) * (x i / q * q)) := by rw [← hxt]
        _ = k * (C + x i / q * ((1 + e) * q)) := by ring
    simp only [additionSignal, hS, h₃, h₄]
    generalize x i / q = t at *
    generalize (1 + e) * q = G at *
    have p₁ : 0 ≤ k * r * ((1 - t) * C) := by positivity
    have p₂ : 0 ≤ k * r * (t * C) := by positivity
    have p₃ : 0 ≤ k * r * (t * G) := by positivity
    rw [abs_le]
    constructor <;> linarith

/-- No set of spikes in `[0, q]` guarantees less than half the gap of the extreme pair. -/
theorem half_gap_le (hk : 0 < k) (hr : 0 ≤ r) (hr' : r < 1) (he : 0 ≤ e) (he' : e < 1)
    (hq : 0 < q) (hC : 0 < C) (hCK : C ∈ K) (hcK : C / amountFactor r e q C ∈ K) {x : ι → ℝ}
    (hx : ∀ i, x i ∈ Icc 0 q) {B : ℝ}
    (hB : B ∈ recoveryError (SpikeReading k b r e K x) fun θ => τ θ.2) :
    (τ C - τ (C / amountFactor r e q C)) / 2 ≤ B := by
  obtain ⟨α, z, h, h'⟩ := exists_shared_record (b := b) hk hr hr' he he' hq hC hCK hcK hx
  have : τ C - τ (C / amountFactor r e q C) ≤ 2 * B := mem_recoveryError_iff.1 hB _ _ z h h'
  linarith

/-- The unspiked sample and the spike `q` guarantee every error that covers the pairs left open by
`amount_le_of_shared`. -/
theorem mem_ends_of_forall (hk : 0 < k) (hr : 0 ≤ r) (hr' : r < 1) (he : 0 ≤ e) (hq : 0 < q)
    {B : ℝ} (h : ∀ c c', 0 < c → 0 < c' → c' ∈ K → (1 - e) * q * c' ≤
      c * (((1 + r) / (1 - r)) ^ 2 * (c' + (1 + e) * q) - c') → τ c' - τ c ≤ 2 * B) :
    B ∈ recoveryError (SpikeReading k b r e K ![0, q]) fun θ => τ θ.2 :=
  mem_recoveryError_iff.2 fun θ θ' _ hz hz' => h _ _ hz.2.1 hz'.2.1 hz'.2.2.1 <|
    amount_le_of_shared hk hr hr' hz hz' (add_pos hz'.2.1 (by positivity))

theorem ends_mem_Icc (hq : 0 ≤ q) : ∀ i, (![0, q] : Fin 2 → ℝ) i ∈ Icc 0 q := by
  simp [Fin.forall_fin_two, hq]

/-! ### Amount known to be at most `C` -/

theorem lowAmount_mem (hr : 0 ≤ r) (hr' : r < 1) (he : 0 ≤ e) (he' : e < 1) (hq : 0 < q)
    (hC : 0 < C) : C / amountFactor r e q C ∈ Iic C :=
  div_le_self hC.le (one_le_amountFactor hr hr' he he' hq hC)

theorem log_gap (hr : 0 ≤ r) (hr' : r < 1) (he : 0 ≤ e) (he' : e < 1) (hq : 0 < q)
    (hC : 0 < C) : Real.log C - Real.log (C / amountFactor r e q C) =
      Real.log (amountFactor r e q C) := by
  have hW := one_pos.trans_le (one_le_amountFactor hr hr' he he' hq hC)
  rw [Real.log_div hC.ne' hW.ne', sub_sub_cancel]

/-- The unspiked sample and the largest spike attain `isLeast_logAmountError`. -/
theorem isLeast_logAmountError_ends (hk : 0 < k) (hr : 0 ≤ r) (hr' : r < 1) (he : 0 ≤ e)
    (he' : e < 1) (hq : 0 < q) (hC : 0 < C) :
    IsLeast (recoveryError (SpikeReading k b r e (Iic C) ![0, q]) fun θ => Real.log θ.2)
      (Real.log (amountFactor r e q C) / 2) := by
  constructor
  · refine mem_ends_of_forall (τ := Real.log) hk hr hr' he hq fun c c' hc hc' hcC h => ?_
    have hD : 0 < (1 - e) * q := mul_pos (by linarith) hq
    have hW := one_pos.trans_le (one_le_amountFactor hr hr' he he' hq hC)
    have hle : c' ≤ amountFactor r e q C * c := by
      rw [amountFactor, div_mul_eq_mul_div, le_div_iff₀ hD]
      have := mul_nonneg hc.le (mul_nonneg (sub_nonneg.2 (one_le_ratio_sq hr hr'))
        (sub_nonneg.2 (mem_Iic.1 hcC)))
      linarith
    have := Real.log_le_log hc' hle
    rw [Real.log_mul hW.ne' hc.ne'] at this
    linarith
  · intro B hB
    rw [← log_gap hr hr' he he' hq hC]
    exact half_gap_le (τ := Real.log) hk hr hr' he he' hq hC (mem_Iic.2 le_rfl)
      (lowAmount_mem hr hr' he he' hq hC) (ends_mem_Icc hq.le) hB

/-- **Exact least error of the logarithm of the amount** over all finite sets of nominal spikes in
`[0, q]` and all estimators, for relative reading error `r`, relative spike error `e`, unknown
matrix factor and an amount of at most `C`. -/
theorem isLeast_logAmountError (hk : 0 < k) (hr : 0 ≤ r) (hr' : r < 1) (he : 0 ≤ e) (he' : e < 1)
    (hq : 0 < q) (hC : 0 < C) :
    IsLeast (spikeDesignError k b r e q (Iic C) Real.log)
      (Real.log (amountFactor r e q C) / 2) := by
  refine ⟨⟨2, _, ends_mem_Icc hq.le, (isLeast_logAmountError_ends hk hr hr' he he' hq hC).1⟩, ?_⟩
  rintro B ⟨n, x, hx, hB⟩
  rw [← log_gap hr hr' he he' hq hC]
  exact half_gap_le (τ := Real.log) hk hr hr' he he' hq hC (mem_Iic.2 le_rfl)
    (lowAmount_mem hr hr' he he' hq hC) hx hB

/-- The unspiked sample and the largest spike attain `isLeast_amountError`. -/
theorem isLeast_amountError_ends (hk : 0 < k) (hr : 0 ≤ r) (hr' : r < 1) (he : 0 ≤ e)
    (he' : e < 1) (hq : 0 < q) (hC : 0 < C) :
    IsLeast (recoveryError (SpikeReading k b r e (Iic C) ![0, q]) fun θ => θ.2)
      ((C - C / amountFactor r e q C) / 2) := by
  constructor
  · refine mem_ends_of_forall (τ := id) hk hr hr' he hq fun c c' hc _ hcC h => ?_
    have hD : 0 < (1 - e) * q := mul_pos (by linarith) hq
    have hP := one_le_ratio_sq hr hr'
    have hW := one_le_amountFactor hr hr' he he' hq hC
    rw [amountFactor, one_le_div hD] at hW
    have hle : C / amountFactor r e q C ≤ C - c' + c := by
      rw [amountFactor, div_div_eq_mul_div, div_le_iff₀ (hD.trans_le hW)]
      have h₁ := mul_nonneg hc.le (mul_nonneg (sub_nonneg.2 hP) (sub_nonneg.2 (mem_Iic.1 hcC)))
      have h₂ := mul_nonneg (sub_nonneg.2 (mem_Iic.1 hcC)) (sub_nonneg.2 hW)
      linarith
    simp only [id]
    linarith
  · exact fun B hB => half_gap_le (τ := id) hk hr hr' he he' hq hC (mem_Iic.2 le_rfl)
      (lowAmount_mem hr hr' he he' hq hC) (ends_mem_Icc hq.le) hB

/-- **Exact least error of the amount itself** over all finite sets of nominal spikes in `[0, q]`
and all estimators. -/
theorem isLeast_amountError (hk : 0 < k) (hr : 0 ≤ r) (hr' : r < 1) (he : 0 ≤ e) (he' : e < 1)
    (hq : 0 < q) (hC : 0 < C) :
    IsLeast (spikeDesignError k b r e q (Iic C) fun c => c)
      ((C - C / amountFactor r e q C) / 2) := by
  refine ⟨⟨2, _, ends_mem_Icc hq.le, (isLeast_amountError_ends hk hr hr' he he' hq hC).1⟩, ?_⟩
  rintro B ⟨n, x, hx, hB⟩
  exact half_gap_le (τ := fun c => c) hk hr hr' he he' hq hC (mem_Iic.2 le_rfl)
    (lowAmount_mem hr hr' he he' hq hC) hx hB

/-! ### No cap on the amount -/

/-- For inexact readings the smaller amount of the extreme pair stays bounded as `C` grows. -/
theorem lowAmount_le (hr : 0 < r) (hr' : r < 1) (he : 0 ≤ e) (he' : e < 1) (hq : 0 < q)
    (hC : 0 < C) : C / amountFactor r e q C ≤
      (1 - e) * q / (((1 + r) / (1 - r)) ^ 2 - 1) := by
  have hD : 0 < (1 - e) * q := mul_pos (by linarith) hq
  have hP : 0 < ((1 + r) / (1 - r)) ^ 2 - 1 :=
    sub_pos.2 (one_lt_pow₀ ((one_lt_div (by linarith)).2 (by linarith)) two_ne_zero)
  have hW := one_le_amountFactor hr.le hr' he he' hq hC
  rw [amountFactor, one_le_div hD] at hW
  rw [amountFactor, div_div_eq_mul_div, div_le_div_iff₀ (hD.trans_le hW) hP]
  generalize ((1 + r) / (1 - r)) ^ 2 = P at *
  have : 0 ≤ (1 - e) * q * (P * ((1 + e) * q)) :=
    mul_nonneg hD.le (mul_nonneg (by linarith) (by positivity))
  linarith

/-- Without a cap on the amount, inexact readings give no guarantee for any target that is monotone
and unbounded above on positive amounts. -/
theorem recoveryError_eq_empty [Finite ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hk : 0 < k)
    (hr : 0 < r) (hr' : r < 1) (he : 0 ≤ e) (he' : e < 1) (hτ : MonotoneOn τ (Ioi 0))
    (hτ' : ∀ D, ∃ c, 0 < c ∧ D < τ c) :
    recoveryError (SpikeReading k b r e univ x) (fun θ => τ θ.2) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun B hB => ?_
  obtain ⟨q, hq, hxq⟩ : ∃ q, 0 < q ∧ ∀ i, x i ≤ q := by
    obtain ⟨M, hM⟩ := Finite.exists_le x
    exact ⟨|M| + 1, by positivity, fun i => by linarith [hM i, le_abs_self M]⟩
  have hc₀ : 0 < (1 - e) * q / (((1 + r) / (1 - r)) ^ 2 - 1) :=
    div_pos (mul_pos (by linarith) hq)
      (sub_pos.2 (one_lt_pow₀ ((one_lt_div (by linarith)).2 (by linarith)) two_ne_zero))
  obtain ⟨C, hC, hD⟩ := hτ' (τ ((1 - e) * q / (((1 + r) / (1 - r)) ^ 2 - 1)) + 2 * B)
  have hW := one_pos.trans_le (one_le_amountFactor hr.le hr' he he' hq hC)
  have h₁ := half_gap_le hk hr.le hr' he he' hq hC (mem_univ _) (mem_univ _)
    (fun i => ⟨hx i, hxq i⟩) hB
  have h₂ := hτ (mem_Ioi.2 (div_pos hC hW)) (mem_Ioi.2 hc₀) (lowAmount_le hr hr' he he' hq hC)
  linarith

/-- **Without a cap on the amount, no guarantee for the amount.** -/
theorem amountError_eq_empty [Finite ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hk : 0 < k)
    (hr : 0 < r) (hr' : r < 1) (he : 0 ≤ e) (he' : e < 1) :
    recoveryError (SpikeReading k b r e univ x) (fun θ => θ.2) = ∅ :=
  recoveryError_eq_empty (τ := fun c => c) hx hk hr hr' he he' (fun _ _ _ _ h => h) fun D =>
    ⟨|D| + 1, by positivity, by linarith [le_abs_self D]⟩

/-- **Without a cap on the amount, no guarantee for its logarithm.** -/
theorem logAmountError_eq_empty [Finite ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hk : 0 < k)
    (hr : 0 < r) (hr' : r < 1) (he : 0 ≤ e) (he' : e < 1) :
    recoveryError (SpikeReading k b r e univ x) (fun θ => Real.log θ.2) = ∅ :=
  recoveryError_eq_empty hx hk hr hr' he he'
    (fun _ hc _ _ h => Real.log_le_log hc h) fun D =>
      ⟨Real.exp (D + 1), Real.exp_pos _, by rw [Real.log_exp]; linarith⟩

/-- **Exact readings need no cap on the logarithmic scale.** The spike error alone then sets the
least error, which no choice of spikes improves. -/
theorem isLeast_logAmountError_exact_readings (hk : 0 < k) (he : 0 ≤ e) (he' : e < 1)
    (hq : 0 < q) :
    IsLeast (spikeDesignError k b 0 e q univ Real.log)
      (Real.log ((1 + e) / (1 - e)) / 2) := by
  have hf : amountFactor 0 e q 1 = (1 + e) / (1 - e) := by
    rw [amountFactor, add_zero, sub_zero, div_one, one_pow, one_mul, add_sub_cancel_left,
      mul_div_mul_right _ _ hq.ne']
  constructor
  · refine ⟨2, _, ends_mem_Icc hq.le,
      mem_ends_of_forall (τ := Real.log) hk le_rfl one_pos he hq fun c c' hc hc' _ h => ?_⟩
    rw [add_zero, sub_zero, div_one, one_pow, one_mul, add_sub_cancel_left] at h
    have hle : c' ≤ (1 + e) / (1 - e) * c := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 he')]
      refine le_of_mul_le_mul_right ?_ hq
      linarith
    have := Real.log_le_log hc' hle
    rw [Real.log_mul (div_pos (by linarith) (by linarith)).ne' hc.ne'] at this
    linarith
  · rintro B ⟨n, x, hx, hB⟩
    rw [← hf, ← log_gap le_rfl one_pos he he' hq one_pos]
    exact half_gap_le (τ := Real.log) hk le_rfl one_pos he he' hq one_pos (mem_univ _)
      (mem_univ _) hx hB

end

end FormalChem.AnalyticalChemistry.StandardAdditionError
