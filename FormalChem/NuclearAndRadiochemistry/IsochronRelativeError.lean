module

public import FormalChem.Foundations.RelativeLineRecovery
public import FormalChem.NuclearAndRadiochemistry.IsochronAgeError

/-!
# Worst-case isochron age error with relative errors in both isotope ratios

A suite of closed samples shares one initial daughter ratio, known to lie in `[b₀, b₁]` with
`0 < b₀`, and one age `t ≥ 0` without an upper limit. The measured parent ratio of sample `i` is
`x i`; the true one lies in `[δ * x i, γ * x i]`. The daughter ratio is read between `α` and `β`
times its true value. The estimator may be any function of the readings.

* `isLeast_relativeAgeError`: the exact least age error over all finite suites with measured parent
  ratios in `[p, q]`. A suite of two samples, at `p` and `q`, attains it.
* `isLeast_relativeAgeError_overlap`: an explicit value when the parent ranges at `p` and `q`
  overlap. Then only the sample at `q` and the range of the initial ratio matter.

Without an upper limit on the initial ratio, relative daughter error leaves no guarantee at all
(`IsochronAgeError.relativeDaughterError_eq_empty`).

## Provenance
The isochron equation and `Sample` are those of `IsochronDating`; the reduction from ages to lines
is `IsochronAgeError.isLeast_ageErrorOf`. The results are translations of `RelativeLineRecovery`.

## Physical Scope
- Closed samples with one decay channel, a common age and a common initial daughter ratio.
- All ratios use one stable reference isotope and are dimensionless; `rate` is in inverse time.
- Relative errors are deterministic bounds, conditional on the measured parent ratios.
- The decay constant is exact. Its uncertainty is not included.
-/

@[expose] public section

namespace FormalChem.NuclearAndRadiochemistry.IsochronRelativeError

open Set FormalChem.Foundations.IntervalReadingRecovery FormalChem.Foundations.ConfusableSettings
  FormalChem.Foundations.UncertainPointSlopeRecovery FormalChem.Foundations.RelativeLineRecovery
  IsochronAgeError

noncomputable section

variable {ι : Type*} {rate α β δ γ b₀ b₁ p q : ℝ} {x : ι → ℝ}

/-- The true parent ratio is between `δ` and `γ` times the measured value `x i`; the daughter
reading is between `α` and `β` times the true daughter ratio. -/
def RelativeModel (δ γ α β : ℝ) (x p d z : ι → ℝ) : Prop :=
  ∀ i, p i ∈ Icc (δ * x i) (γ * x i) ∧ α * d i ≤ z i ∧ z i ≤ β * d i

/-- For nonnegative abscissas the relative model is a line read in bands. -/
theorem lineReading_relativeModel (hα : 0 < α) (hαβ : α ≤ β) (hδ : 0 < δ) (hδγ : δ ≤ γ)
    (hb₀ : 0 < b₀) (hx : ∀ i, 0 ≤ x i) :
    LineReading (Icc b₀ b₁) (Ici 0) (RelativeModel δ γ α β x) =
      BandReading (lineLow α δ) (lineHigh β γ) (lineStates b₀ b₁) x := by
  funext θ z
  refine propext ⟨?_, ?_⟩
  · rintro ⟨hb, hm, t, h⟩
    have hm' : 0 ≤ θ.2 := hm
    have hβ : 0 < β := hα.trans_le hαβ
    refine ⟨⟨hb, hm⟩, fun i => ⟨le_trans ?_ (h i).2.1, (h i).2.2.trans ?_⟩⟩
    · have := mul_le_mul_of_nonneg_left (h i).1.1 hm'
      exact mul_le_mul_of_nonneg_left (by linarith) hα.le
    · have := mul_le_mul_of_nonneg_left (h i).1.2 hm'
      exact mul_le_mul_of_nonneg_left (by linarith) hβ.le
  · rintro ⟨⟨hb, hm⟩, h⟩
    have key : ∀ i, ∃ t ∈ Icc (δ * x i) (γ * x i),
        α * (θ.1 + θ.2 * t) ≤ z i ∧ z i ≤ β * (θ.1 + θ.2 * t) := fun i => by
      have hδx : 0 ≤ δ * x i := mul_nonneg hδ.le (hx i)
      have hle : δ * x i ≤ γ * x i := mul_le_mul_of_nonneg_right hδγ (hx i)
      have h₁ : α * (θ.1 + θ.2 * (δ * x i)) ≤ z i := (h i).1
      have h₂ : z i ≤ β * (θ.1 + θ.2 * (γ * x i)) := (h i).2
      rcases le_total (α * (θ.1 + θ.2 * (γ * x i))) (z i) with h₃ | h₃
      · exact ⟨γ * x i, ⟨hle, le_rfl⟩, h₃, h₂⟩
      · -- the reading equals `α` times the ordinate at an intermediate abscissa
        obtain ⟨t, ht, hzt⟩ := intermediate_value_Icc hle
          (f := fun t => α * (θ.1 + θ.2 * t)) (by fun_prop) ⟨h₁, h₃⟩
        have hzt' : α * (θ.1 + θ.2 * t) = z i := hzt
        refine ⟨t, ht, hzt'.le, ?_⟩
        have h₄ := mul_nonneg hm (hδx.trans ht.1)
        rw [← hzt']
        exact mul_le_mul_of_nonneg_right hαβ (by linarith [hb.1])
    choose t ht using key
    exact ⟨hb, hm, t, ht⟩

/-- The age errors guaranteed by some finite suite with measured parent ratios in `S`. -/
def relativeAgeDesignError (rate δ γ α β b₀ b₁ : ℝ) (S : Set ℝ) : Set ℝ :=
  {B | ∃ (n : ℕ) (x : Fin n → ℝ), (∀ i, x i ∈ S) ∧
    B ∈ ageErrorOf rate (Icc b₀ b₁) (Ici 0) (RelativeModel δ γ α β x)}

/-- Ages of finite suites are logarithms of slopes of lines, scaled by `1 / rate`. -/
theorem isLeast_relativeAgeDesignError (hr : 0 < rate) (hα : 0 < α) (hαβ : α ≤ β) (hδ : 0 < δ)
    (hδγ : δ ≤ γ) (hb₀ : 0 < b₀) (hp : 0 < p) {B : ℝ}
    (h : IsLeast (designError (lineLow α δ) (lineHigh β γ) (lineStates b₀ b₁) (Icc p q)
      fun θ => Real.log (1 + θ.2)) B) :
    IsLeast (relativeAgeDesignError rate δ γ α β b₀ b₁ (Icc p q)) (B / rate) := by
  constructor
  · obtain ⟨n, x, hx, hB⟩ := h.1
    refine ⟨n, x, hx, (mem_ageErrorOf_iff hr (isAgeRange_Ici hr)).2 ?_⟩
    rwa [lineReading_relativeModel hα hαβ hδ hδγ hb₀ fun i => hp.le.trans (hx i).1]
  · rintro D ⟨n, x, hx, hD⟩
    rw [show D = D * rate / rate from (mul_div_cancel_right₀ _ hr.ne').symm,
      mem_ageErrorOf_iff hr (isAgeRange_Ici hr),
      lineReading_relativeModel hα hαβ hδ hδγ hb₀ fun i => hp.le.trans (hx i).1] at hD
    rw [div_le_iff₀ hr]
    exact h.2 ⟨n, x, hx, hD⟩

/-- **Exact least age error with relative errors in both ratios.** Over all finite suites with
measured parent ratios in `[p, q]`, all ages and all estimators it is
`log (1 + v) / (2 * rate)`, where `v` is the least `pairValue` over `relPoints`. The suite with
measured parent ratios `p` and `q` attains it. -/
theorem isLeast_relativeAgeError (hr : 0 < rate) (hα : 0 < α) (hαβ : α ≤ β) (hδ : 0 < δ)
    (hδγ : δ ≤ γ) (hb₀ : 0 < b₀) (hb : b₀ ≤ b₁) (hp : 0 < p) (hpq : p < q) :
    ∃ v ∈ relPoints δ γ (β / α) b₀ b₁ p q, ∃ w ∈ relPoints δ γ (β / α) b₀ b₁ p q,
      (∀ v' ∈ relPoints δ γ (β / α) b₀ b₁ p q, ∀ w' ∈ relPoints δ γ (β / α) b₀ b₁ p q,
        pairValue v w ≤ pairValue v' w') ∧
      Real.log (1 + pairValue v w) / (2 * rate) ∈
        ageErrorOf rate (Icc b₀ b₁) (Ici 0) (RelativeModel δ γ α β ![p, q]) ∧
      IsLeast (relativeAgeDesignError rate δ γ α β b₀ b₁ (Icc p q))
        (Real.log (1 + pairValue v w) / (2 * rate)) := by
  obtain ⟨v, hv, w, hw, hmin, h₂, h⟩ :=
    isLeast_relativeSlopeError hα hαβ hδ hδγ hb₀ hb hp hpq
  refine ⟨v, hv, w, hw, hmin, ?_, ?_⟩ <;> rw [← div_div]
  · rw [mem_ageErrorOf_iff hr (isAgeRange_Ici hr), lineReading_relativeModel hα hαβ hδ hδγ hb₀]
    · exact h₂.1
    · simp [Fin.forall_fin_two, hp.le, (hp.trans hpq).le]
  · exact isLeast_relativeAgeDesignError hr hα hαβ hδ hδγ hb₀ hp h

/-- **Overlapping parent ranges.** If the parent ranges at `p` and `q` overlap, the least age error
over all suites in `[p, q]` is set by the sample at `q` and the range of the initial ratio. -/
theorem isLeast_relativeAgeError_overlap (hr : 0 < rate) (hα : 0 < α) (hαβ : α ≤ β) (hδ : 0 < δ)
    (hδγ : δ ≤ γ) (hb₀ : 0 < b₀) (hb : b₀ ≤ b₁) (hp : 0 < p) (hpq : p < q)
    (hov : δ * q ≤ γ * p) :
    IsLeast (relativeAgeDesignError rate δ γ α β b₀ b₁ (Icc p q))
      (Real.log (1 + max (β / α * γ / δ - 1) ((β / α * b₁ - b₀) / (δ * q))) / (2 * rate)) := by
  obtain ⟨v, hv, w, hw, -, -, h⟩ := isLeast_relativeAgeError hr hα hαβ hδ hδγ hb₀ hb hp hpq
  have hfar : ∀ r ∈ relPoints δ γ (β / α) b₀ b₁ p q, r = farPoint δ γ (β / α) b₀ b₁ q := by
    rintro r (hr | ⟨hlt, -⟩)
    · exact hr
    · exact (hov.not_gt hlt).elim
  rwa [hfar v hv, hfar w hw, pairValue_self, farPoint] at h

end

end FormalChem.NuclearAndRadiochemistry.IsochronRelativeError
