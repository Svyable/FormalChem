module

public import FormalChem.Foundations.UncertainPointSlopeRecovery

/-!
# Error models for slope recovery with uncertain abscissas

Consequences of `UncertainPointSlopeRecovery` for particular ways in which the abscissa ranges and
the ordinate errors arise.

* `isLeast_logDesignError_ends`: if the abscissa error is `a + r * x` and the ordinate error is
  constant, the two ends of the allowed range are best among all finite designs, also below a cap on
  the slope (`isLeast_logDesignError_ends_capped`), and
  `logError_eq_empty_ends`: if the ranges at the two ends overlap, no design gives a guarantee.
* `recoveryError_known_intercept`: knowing the intercept to within a range is the same as having
  one more sample at abscissa zero.
* `isLeast_sharedScaleError`: if all abscissas share one unknown relative error, no number of
  samples removes it, and the exact least error is explicit.
* `relativeReading_eq_empty`: if the ordinate error is relative and the intercept is not capped,
  nothing is guaranteed, even with exact abscissas.

## Physical Scope
- All quantities are real numbers; clients supply units.
- Errors are deterministic bounds; no distribution is assumed.
-/

@[expose] public section

namespace FormalChem.Foundations.UncertainPointSlopeRecovery

open Set IntervalReadingRecovery

noncomputable section

variable {ι : Type*} {l u e x : ι → ℝ} {J K : Set ℝ} {B p q a r ε d : ℝ}

/-! ### Abscissa error affine in the abscissa -/

/-- Least abscissa compatible with the reading `x`, when its error is at most `a + r * x`. -/
def lowEnd (a r : ℝ) (x : ι → ℝ) (i : ι) : ℝ := x i - (a + r * x i)

/-- Largest abscissa compatible with the reading `x`, when its error is at most `a + r * x`. -/
def highEnd (a r : ℝ) (x : ι → ℝ) (i : ι) : ℝ := x i + (a + r * x i)

/-- The coordinates of the pair of samples at the ends `p < q` of the allowed range. -/
def endPoint (a r ε p q : ℝ) : ℝ × ℝ :=
  (2 * (a + r * p + (a + r * q)) / (q - p - (a + r * p + (a + r * q))),
    4 * ε / (q - p - (a + r * p + (a + r * q))))

theorem isDesign_affine (hp : 0 ≤ p) (ha : 0 ≤ a) (hr : 0 ≤ r) (hε : 0 ≤ ε)
    (hx : ∀ i, x i ∈ Icc p q) : IsDesign (lowEnd a r x) (highEnd a r x) fun _ => ε :=
  ⟨fun i => by
    have := mul_nonneg hr (hp.trans (hx i).1)
    simp only [lowEnd, highEnd]; linarith, fun _ => hε⟩

/-- The gap of any pair is at most the gap of the two ends, if the pair is separated. -/
theorem gap_le_ends (hp : 0 ≤ p) (ha : 0 ≤ a) (hr : 0 ≤ r) (hx : ∀ i, x i ∈ Icc p q) {i j : ι}
    (hij : highEnd a r x j < lowEnd a r x i) :
    lowEnd a r x i - highEnd a r x j ≤ q - p - (a + r * p + (a + r * q)) := by
  simp only [lowEnd, highEnd] at hij ⊢
  have hr₁ : r ≤ 1 := by
    by_contra! hcon
    have h₁ := mul_nonneg (sub_nonneg.2 hcon.le) (hp.trans (hx i).1)
    have h₂ := mul_nonneg hr (hp.trans (hx j).1)
    linarith [hp.trans (hx j).1]
  have h₁ := mul_nonneg (sub_nonneg.2 hr₁) (sub_nonneg.2 (hx i).2)
  have h₂ := mul_nonneg hr (sub_nonneg.2 (hx j).1)
  linarith [(hx j).1]

/-- The two ends have the least relative width and the least relative error of all pairs. -/
theorem endPoint_le (hp : 0 ≤ p) (ha : 0 ≤ a) (hr : 0 ≤ r) (hε : 0 ≤ ε)
    (hx : ∀ i, x i ∈ Icc p q) :
    ∀ w ∈ pairPoints (lowEnd a r x) (highEnd a r x) (fun _ => ε),
      (endPoint a r ε p q).1 ≤ w.1 ∧ (endPoint a r ε p q).2 ≤ w.2 := by
  rintro _ ⟨i, j, hij, rfl⟩
  have hG := gap_le_ends hp ha hr hx hij
  have hG₀ := sub_pos.2 hij
  simp only [endPoint, pairPoint]
  constructor
  · rw [div_le_div_iff₀ (hG₀.trans_le hG) hG₀]
    simp only [lowEnd, highEnd]
    have h₁ := mul_nonneg ha (show 0 ≤ (q - p) - (x i - x j) by linarith [(hx i).2, (hx j).1])
    have hpq : 0 ≤ q := hp.trans ((hx i).1.trans (hx i).2)
    have h₂ := mul_nonneg hr (mul_nonneg hpq (sub_nonneg.2 (hx j).1))
    have h₃ := mul_nonneg hr (mul_nonneg hp (sub_nonneg.2 (hx i).2))
    linarith
  · rw [show 2 * (ε + ε) = 4 * ε by ring]
    exact div_le_div_of_nonneg_left (by linarith) hG₀ hG

/-- **Two end samples are enough.** A design in `[p, q]` that contains both ends has least error
`log (1 + max (relative width) (relative error)) / 2` of the ends, whatever else it contains. -/
theorem isLeast_logError_ends [Finite ι] (hJ : IsFree J) (hp : 0 ≤ p) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hε : 0 ≤ ε) (hx : ∀ i, x i ∈ Icc p q) (hsep : 0 < q - p - (a + r * p + (a + r * q)))
    (h₁ : p ∈ range x) (h₂ : q ∈ range x) :
    IsLeast (logError (lowEnd a r x) (highEnd a r x) (fun _ => ε) J (Ici 0))
      (Real.log (1 + max (endPoint a r ε p q).1 (endPoint a r ε p q).2) / 2) := by
  obtain ⟨j, hj⟩ := h₁
  obtain ⟨i, hi⟩ := h₂
  refine isLeast_logError_of_forall_le (isDesign_affine hp ha hr hε hx) hJ ⟨i, j, ?_, ?_⟩
    (endPoint_le hp ha hr hε hx)
  · simp only [lowEnd, highEnd, hi, hj]; linarith
  · simp only [endPoint, pairPoint, lowEnd, highEnd, hi, hj]
    congr 1 <;> congr 1 <;> ring

/-- **Exact least error over all finite designs in `[p, q]` and all estimators.** -/
theorem isLeast_logDesignError_ends (hJ : IsFree J) (hp : 0 ≤ p) (hpq : p ≤ q) (ha : 0 ≤ a)
    (hr : 0 ≤ r) (hε : 0 ≤ ε) (hsep : 0 < q - p - (a + r * p + (a + r * q))) :
    IsLeast {B | ∃ (n : ℕ) (x : Fin n → ℝ), (∀ i, x i ∈ Icc p q) ∧
        B ∈ logError (lowEnd a r x) (highEnd a r x) (fun _ => ε) J (Ici 0)}
      (Real.log (1 + max (endPoint a r ε p q).1 (endPoint a r ε p q).2) / 2) := by
  constructor
  · have hx : ∀ i, (![p, q] : Fin 2 → ℝ) i ∈ Icc p q := by
      simp [Fin.forall_fin_two, hpq]
    exact ⟨2, ![p, q], hx, (isLeast_logError_ends hJ hp ha hr hε hx hsep ⟨0, rfl⟩ ⟨1, rfl⟩).1⟩
  · rintro B ⟨n, x, hx, hB⟩
    exact le_of_mem_logError (isDesign_affine hp ha hr hε hx) hJ
      (div_nonneg (by linarith) hsep.le) (endPoint_le hp ha hr hε hx) hB

/-- **The ends are also best below a cap on the slope.** Exact least error over all finite designs
in `[p, q]` and all estimators, when slopes are at most `M`. -/
theorem isLeast_logDesignError_ends_capped {M : ℝ} (hJ : IsFree J) (hp : 0 ≤ p) (hpq : p ≤ q)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hε : 0 ≤ ε) (hsep : 0 < q - p - (a + r * p + (a + r * q)))
    (hM : (endPoint a r ε p q).2 ≤ M) :
    IsLeast {B | ∃ (n : ℕ) (x : Fin n → ℝ), (∀ i, x i ∈ Icc p q) ∧
        B ∈ logError (lowEnd a r x) (highEnd a r x) (fun _ => ε) J (Icc 0 M)}
      (Real.log (1 + cappedValue M (endPoint a r ε p q)) / 2) := by
  constructor
  · have hx : ∀ i, (![p, q] : Fin 2 → ℝ) i ∈ Icc p q := by
      simp [Fin.forall_fin_two, hpq]
    refine ⟨2, ![p, q], hx, (isLeast_logError_capped_of_forall_le
      (isDesign_affine hp ha hr hε hx) hJ ⟨1, 0, ?_, ?_⟩ hM (endPoint_le hp ha hr hε hx)).1⟩
    · simp only [lowEnd, highEnd, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith
    · simp only [endPoint, pairPoint, lowEnd, highEnd, Matrix.cons_val_one, Matrix.cons_val_zero]
      congr 1 <;> congr 1 <;> ring
  · rintro B ⟨n, x, hx, hB⟩
    have hpos := mul_nonneg hr hp
    have hpos' := mul_nonneg hr (hp.trans hpq)
    exact le_of_mem_logError_capped (isDesign_affine hp ha hr hε hx) hJ
      (div_nonneg (by linarith) hsep.le) (div_nonneg (by linarith) hsep.le) hM
      (endPoint_le hp ha hr hε hx) hB

/-- **Overlapping ends give no guarantee.** If the abscissa ranges of the two ends overlap, no
finite design in `[p, q]` guarantees any finite error for `log (1 + m)`. -/
theorem logError_eq_empty_ends [Finite ι] (hJ : IsFree J) (hp : 0 ≤ p) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hε : 0 ≤ ε) (hx : ∀ i, x i ∈ Icc p q) (hsep : q - p ≤ a + r * p + (a + r * q)) :
    logError (lowEnd a r x) (highEnd a r x) (fun _ => ε) J (Ici 0) = ∅ := by
  rw [← not_nonempty_iff_eq_empty, logError_nonempty_iff (isDesign_affine hp ha hr hε hx) hJ]
  rintro ⟨i, j, hij⟩
  linarith [gap_le_ends hp ha hr hx hij]

/-! ### A known range for the intercept -/

/-- **Knowing the intercept is one more sample.** Restricting the intercept to `[b₀, b₁]` has
exactly the effect of a further sample at abscissa zero with ordinate error `(b₁ - b₀) / 2`. -/
theorem recoveryError_known_intercept {b₀ b₁ : ℝ} (hJ : Icc b₀ b₁ ⊆ J) (τ : ℝ → ℝ) :
    recoveryError (Reading l u e (Icc b₀ b₁) K) (fun θ => τ θ.2) =
      recoveryError (Reading (fun o : Option ι => o.elim 0 l) (fun o => o.elim 0 u)
        (fun o => o.elim ((b₁ - b₀) / 2) e) J K) (fun θ => τ θ.2) := by
  ext B
  constructor
  · rintro ⟨est, hest⟩
    refine ⟨fun z => est fun i => z (some i) - z none + (b₀ + b₁) / 2, fun θ z hz => ?_⟩
    obtain ⟨t, ht, hz₀⟩ := hz.2.2 none
    simp only [Option.elim, Icc_self, mem_singleton_iff] at ht hz₀
    rw [ht, mul_zero, add_zero, abs_le] at hz₀
    refine hest (θ.1 - z none + (b₀ + b₁) / 2, θ.2) _
      ⟨⟨by linarith [hz₀.2], by linarith [hz₀.1]⟩, hz.2.1, fun i => ?_⟩
    obtain ⟨s, hs, hzi⟩ := hz.2.2 (some i)
    refine ⟨s, hs, ?_⟩
    simp only [Option.elim] at hzi
    convert hzi using 2
    ring
  · rintro ⟨est, hest⟩
    refine ⟨fun z => est fun o => o.elim ((b₀ + b₁) / 2) z, fun θ z hz => ?_⟩
    refine hest θ _ ⟨hJ hz.1, hz.2.1, fun o => ?_⟩
    cases o with
    | none =>
      refine ⟨0, by simp, ?_⟩
      simp only [Option.elim, mul_zero, add_zero]
      rw [abs_le]; constructor <;> linarith [hz.1.1, hz.1.2]
    | some i => exact hz.2.2 i

/-! ### One relative abscissa error shared by all samples -/

/-- All true abscissas are `(1 + s) * x i` with one unknown `|s| ≤ d`; ordinates are read with
error at most `ε`. -/
def SharedScaleReading (x : ι → ℝ) (d ε : ℝ) (J K : Set ℝ) (θ : ℝ × ℝ) (z : ι → ℝ) : Prop :=
  θ.1 ∈ J ∧ θ.2 ∈ K ∧ ∃ s ∈ Icc (-d) d, ∀ i, |z i - (θ.1 + θ.2 * ((1 + s) * x i))| ≤ ε

/-- **A shared relative error cannot be averaged away.** For any design in `[p, q]` containing both
ends, the least error for `log (1 + m)` is
`log (1 + max (4 * ε / (q - p)) (2 * d) / (1 - d)) / 2`. -/
theorem isLeast_sharedScaleError (hJ : IsFree J) (hpq : p < q) (hd : 0 ≤ d) (hd₁ : d < 1)
    (hε : 0 ≤ ε) (hx : ∀ i, x i ∈ Icc p q) (h₁ : p ∈ range x) (h₂ : q ∈ range x) :
    IsLeast (recoveryError (SharedScaleReading x d ε J (Ici 0)) fun θ => Real.log (1 + θ.2))
      (Real.log (1 + max (4 * ε / (q - p)) (2 * d) / (1 - d)) / 2) := by
  set E := 4 * ε / (q - p)
  have hE₀ : 0 ≤ E := div_nonneg (by linarith) (by linarith)
  have hEm : E * (q - p) = 4 * ε := div_mul_cancel₀ _ (by linarith)
  have hd' : 0 < 1 - d := by linarith
  have hc : 0 ≤ max E (2 * d) / (1 - d) := div_nonneg (hE₀.trans (le_max_left _ _)) hd'.le
  constructor
  · rw [mem_recoveryError_iff]
    rintro ⟨b, k⟩ ⟨b', m⟩ z ⟨-, hk, s, hs, hz⟩ ⟨-, hm, s', hs', hz'⟩
    simp only [mem_Ici] at hk hm
    obtain ⟨j, hj⟩ := h₁
    obtain ⟨i, hi⟩ := h₂
    have a₁ := abs_le.1 (hz i)
    have a₂ := abs_le.1 (hz j)
    have a₃ := abs_le.1 (hz' i)
    have a₄ := abs_le.1 (hz' j)
    simp only [hi, hj] at a₁ a₂ a₃ a₄
    have h₃ : m * (1 + s') ≤ k * (1 + s) + E := by
      refine le_of_mul_le_mul_right (?_ : _ ≤ (k * (1 + s) + E) * (q - p)) (sub_pos.2 hpq)
      linarith [a₁.1, a₁.2, a₂.1, a₂.2, a₃.1, a₃.2, a₄.1, a₄.2]
    have h₄ : m * (1 - d) ≤ k * (1 + d) + E := by
      linarith [mul_le_mul_of_nonneg_left hs'.1 hm, mul_le_mul_of_nonneg_left hs.2 hk]
    have h₅ : 1 + m ≤ (1 + max E (2 * d) / (1 - d)) * (1 + k) := by
      refine le_of_mul_le_mul_right (?_ : _ ≤ _ * (1 - d)) hd'
      have : (1 + max E (2 * d) / (1 - d)) * (1 + k) * (1 - d) =
          (1 - d + max E (2 * d)) * (1 + k) := by field_simp
      rw [this]
      linarith [mul_le_mul_of_nonneg_right (le_max_right E (2 * d)) hk, le_max_left E (2 * d)]
    have h₆ := Real.log_le_log (by linarith) h₅
    rw [Real.log_mul (by linarith) (by linarith)] at h₆
    simp only
    linarith
  · intro B hB
    rw [mem_recoveryError_iff] at hB
    have hR : 0 < Real.exp (2 * B) := Real.exp_pos _
    have key : ∀ k, 0 ≤ k → 1 + (k * (1 + d) + E) / (1 - d) ≤ Real.exp (2 * B) * (1 + k) := by
      intro k hk
      set m := (k * (1 + d) + E) / (1 - d)
      have hm₀ : 0 ≤ m := div_nonneg (by linarith [mul_nonneg hk (show 0 ≤ 1 + d by linarith)])
        hd'.le
      have hme : m * (1 - d) = k * (1 + d) + E := div_mul_cancel₀ _ hd'.ne'
      obtain ⟨b, hb, hb'⟩ := hJ (E * (p + q) / 2)
      have hmid : ∀ i, |E * (x i - (p + q) / 2)| ≤ 2 * ε := fun i => by
        rw [abs_mul, abs_of_nonneg hE₀]
        have : |x i - (p + q) / 2| ≤ (q - p) / 2 :=
          abs_le.2 ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
        linarith [mul_le_mul_of_nonneg_left this hE₀]
      have := hB (b + E * (p + q) / 2, k) (b, m)
        (fun i => b + m * ((1 - d) * x i) - E * (x i - (p + q) / 2) / 2)
        ⟨hb', hk, d, ⟨by linarith, le_rfl⟩, fun i => ?_⟩
        ⟨hb, hm₀, -d, ⟨le_rfl, by linarith⟩, fun i => ?_⟩
      · simp only at this
        rw [← Real.log_exp (2 * B)] at this
        have h₃ := (Real.log_le_log_iff (by linarith) (by positivity)).1
          (show Real.log (1 + m) ≤ Real.log (Real.exp (2 * B) * (1 + k)) by
            rw [Real.log_mul hR.ne' (by linarith)]; linarith)
        exact h₃
      · have h₃ : m * ((1 - d) * x i) = (k * (1 + d) + E) * x i := by rw [← hme]; ring
        have h₄ := abs_le.1 (hmid i)
        rw [abs_le]
        simp only [h₃]
        constructor <;> linarith [h₄.1, h₄.2]
      · have h₄ := abs_le.1 (hmid i)
        rw [abs_le]
        simp only
        constructor <;> linarith [h₄.1, h₄.2]
    have hzero := key 0 le_rfl
    rw [zero_mul, zero_add, add_zero, mul_one] at hzero
    have hlim : (1 + d) / (1 - d) ≤ Real.exp (2 * B) := by
      by_contra! hcon
      have h₃ := sub_pos.2 hcon
      have h₄ := key (Real.exp (2 * B) / ((1 + d) / (1 - d) - Real.exp (2 * B)))
        (div_nonneg hR.le h₃.le)
      have h₅ := div_mul_cancel₀ (Real.exp (2 * B)) h₃.ne'
      set k := Real.exp (2 * B) / ((1 + d) / (1 - d) - Real.exp (2 * B))
      have h₆ : (k * (1 + d) + E) / (1 - d) = k * ((1 + d) / (1 - d)) + E / (1 - d) := by
        ring
      rw [h₆] at h₄
      linarith [div_nonneg hE₀ hd'.le]
    have h₃ : 1 + max E (2 * d) / (1 - d) ≤ Real.exp (2 * B) := by
      rcases max_choice E (2 * d) with h | h <;> rw [h]
      · exact hzero
      · have : 1 + 2 * d / (1 - d) = (1 + d) / (1 - d) := by field_simp; ring
        rwa [this]
    have h₄ := Real.log_le_log (by linarith) h₃
    rw [Real.log_exp] at h₄
    linarith

/-! ### Relative ordinate error -/

/-- Exact abscissas `x i`; ordinates are read with relative error at most `r`. -/
def RelativeReading (x : ι → ℝ) (r : ℝ) (J K : Set ℝ) (θ : ℝ × ℝ) (z : ι → ℝ) : Prop :=
  θ.1 ∈ J ∧ θ.2 ∈ K ∧ ∀ i, |z i - (θ.1 + θ.2 * x i)| ≤ r * (θ.1 + θ.2 * x i)

/-- **Relative ordinate error needs a capped intercept.** If the ordinate error is relative and
the positive intercept has no upper limit, no finite set of samples guarantees any finite error for
a function of the slope that is not bounded above, even with exact abscissas. -/
theorem relativeReading_eq_empty [Finite ι] (hx : ∀ i, 0 ≤ x i) (hr : 0 < r) {τ : ℝ → ℝ}
    (hτ : ¬BddAbove (τ '' Ici 0)) :
    recoveryError (RelativeReading x r (Ioi 0) (Ici 0)) (fun θ => τ θ.2) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun B hB => ?_
  rw [mem_recoveryError_iff] at hB
  obtain ⟨_, ⟨m, hm, rfl⟩, hlt⟩ := not_bddAbove_iff.1 hτ (τ 0 + 2 * B)
  obtain ⟨X, hX⟩ := (finite_range x).bddAbove
  have hm' : 0 ≤ m := hm
  set b := m * |X| / r + 1 with hb
  have hb₀ : 0 < b := by positivity
  have hbr : b * r = m * |X| + r := by rw [hb]; field_simp
  have := hB (b, 0) (b, m) (fun _ => b) ⟨hb₀, le_rfl, fun i => ?_⟩ ⟨hb₀, hm, fun i => ?_⟩
  · simp only at this; linarith
  · simp only [zero_mul, add_zero, sub_self, abs_zero]; positivity
  · have h₁ := mul_nonneg hm' (hx i)
    have h₂ := mul_le_mul_of_nonneg_left ((hX ⟨i, rfl⟩).trans (le_abs_self X)) hm'
    have h₃ := mul_nonneg hr.le h₁
    simp only [sub_add_cancel_left, abs_neg]
    rw [abs_of_nonneg h₁]
    linarith

end

end FormalChem.Foundations.UncertainPointSlopeRecovery
