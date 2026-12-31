module

public import FormalChem.Foundations.ConfusableSettings
public import FormalChem.Foundations.UncertainPointSlopeRecovery

/-!
# Recovering the slope of a line when both coordinates have relative error

A state is an intercept `b ∈ [b₀, b₁]`, `0 < b₀`, and a slope `m ≥ 0`. A sample has a nominal
abscissa `s ∈ [p, q]`, `0 < p < q`; its true abscissa lies in `[δ * s, γ * s]` and its ordinate is
read between `α` and `β` times the true value. The target is `log (1 + m)`.

* `endsConfuse_line`: only the samples at `p` and `q` matter.
* `exists_confusable_iff`: the slopes `k ≤ m` can share a record exactly when `m` lies below one or
  two explicit lines in `k` (`relPoints`).
* `isLeast_lineError`: for any finite nonempty family of such lines, the least error for
  `log (1 + m)` is `log (1 + v) / 2` with `v` the least `pairValue` of two of them.
* `isLeast_relativeSlopeError`: the exact least error over all finite designs in `[p, q]`.

## Provenance
`isLeast_lineError` is the argument of `UncertainPointSlopeRecovery` for `log (1 + m)`, stated for
an arbitrary family of lines instead of the lines of separated pairs. It reuses `pairValue` and
`forall_exists_line_iff` from there.

## Physical Scope
- All quantities are real numbers; clients supply units.
- Errors are deterministic bounds, proportional to the true ordinate and the nominal abscissa.
-/

@[expose] public section

namespace FormalChem.Foundations.RelativeLineRecovery

open Set IntervalReadingRecovery ConfusableSettings UncertainPointSlopeRecovery

noncomputable section

variable {α β δ γ R b₀ b₁ p q s k m c B : ℝ} {W : Set (ℝ × ℝ)}

/-! ### The logarithm of one plus the slope below finitely many lines -/

/-- The errors guaranteed for `log (1 + m)` when slopes `k ≤ m` can share a record exactly if `m`
lies below all lines `k * (1 + w.1) + w.2`, `w ∈ W`. -/
def lineError (W : Set (ℝ × ℝ)) : Set ℝ :=
  {B | ∀ k, 0 ≤ k → ∀ m, k ≤ m → (∀ w ∈ W, m ≤ k * (1 + w.1) + w.2) →
    Real.log (1 + m) - Real.log (1 + k) ≤ 2 * B}

/-- The factor `1 + c` is guaranteed exactly when two of the lines enforce it. -/
theorem mem_lineError_iff (hW : W.Finite) (hc : 0 ≤ c) :
    Real.log (1 + c) / 2 ∈ lineError W ↔ ∃ v ∈ W, ∃ w ∈ W, pairValue v w ≤ c := by
  rw [← forall_exists_line_iff hW]
  constructor
  · intro H k hk
    by_contra! hcon
    obtain ⟨m, hm, hm'⟩ := Finset.exists_between' (s := {(1 + c) * (1 + k) - 1})
      (t := hW.toFinset.image fun p => k * (1 + p.1) + p.2) (by
        simp only [Finset.mem_singleton, forall_eq, Finset.mem_image, Finite.mem_toFinset,
          forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        intro p hp
        linarith [hcon p hp])
    simp only [Finset.mem_singleton, forall_eq, Finset.mem_image, Finite.mem_toFinset,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hm hm'
    have hkm : k ≤ m := by
      have := mul_nonneg hc (show 0 ≤ 1 + k by linarith)
      linarith
    have h₀ := H k hk m hkm fun p hp => (hm' p hp).le
    have h₁ : Real.log (1 + c) + Real.log (1 + k) < Real.log (1 + m) := by
      rw [← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_lt_log (by positivity) (by linarith)
    linarith
  · intro H k hk m hkm hp
    obtain ⟨p, hpW, hpc⟩ := H k hk
    have h₁ := hp p hpW
    have h₂ : Real.log (1 + m) ≤ Real.log (1 + c) + Real.log (1 + k) := by
      rw [← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log (by linarith) (by linarith)
    linarith

/-- Guaranteed errors are nonnegative. -/
theorem nonneg_of_mem_lineError (hs : ∀ w ∈ W, 0 ≤ w.2) (hB : B ∈ lineError W) : 0 ≤ B := by
  have := hB 0 le_rfl 0 le_rfl fun w hw => by linarith [hs w hw]
  linarith

/-- **Exact least error for `log (1 + m)` below finitely many lines.** -/
theorem isLeast_lineError (hW : W.Finite) (hne : W.Nonempty) (hs : ∀ w ∈ W, 0 ≤ w.2) :
    ∃ v ∈ W, ∃ w ∈ W, (∀ v' ∈ W, ∀ w' ∈ W, pairValue v w ≤ pairValue v' w') ∧
      IsLeast (lineError W) (Real.log (1 + pairValue v w) / 2) := by
  obtain ⟨⟨v, w⟩, ⟨hv, hw⟩, hmin⟩ := exists_min_image _ (fun r => pairValue r.1 r.2)
    (hW.prod hW) (hne.prod hne)
  have h₀ := pairValue_nonneg (hs v hv) (hs w hw)
  refine ⟨v, hv, w, hw, fun v' hv' w' hw' => hmin (v', w') ⟨hv', hw'⟩,
    (mem_lineError_iff hW h₀).2 ⟨v, hv, w, hw, le_rfl⟩, fun B hB => ?_⟩
  have hB₀ := nonneg_of_mem_lineError hs hB
  have h₁ : 0 ≤ Real.exp (2 * B) - 1 := by linarith [Real.add_one_le_exp (2 * B)]
  have h₂ : Real.log (1 + (Real.exp (2 * B) - 1)) / 2 = B := by
    rw [add_sub_cancel, Real.log_exp]
    ring
  rw [← h₂, mem_lineError_iff hW h₁] at hB
  obtain ⟨v', hv', w', hw', h⟩ := hB
  have h₃ : pairValue v w ≤ pairValue v' w' := hmin (v', w') ⟨hv', hw'⟩
  rw [← h₂]
  linarith [Real.log_le_log (by linarith)
    (show 1 + pairValue v w ≤ 1 + (Real.exp (2 * B) - 1) by linarith)]

/-! ### Relative errors in both coordinates -/

/-- States with intercept in `[b₀, b₁]` and nonnegative slope. -/
def lineStates (b₀ b₁ : ℝ) : Set (ℝ × ℝ) := {θ | θ.1 ∈ Icc b₀ b₁ ∧ 0 ≤ θ.2}

/-- The least reading of the state `θ = (b, m)` at the nominal abscissa `s`. -/
def lineLow (α δ : ℝ) (θ : ℝ × ℝ) (s : ℝ) : ℝ := α * (θ.1 + θ.2 * (δ * s))

/-- The greatest reading of the state `θ = (b, m)` at the nominal abscissa `s`. -/
def lineHigh (β γ : ℝ) (θ : ℝ × ℝ) (s : ℝ) : ℝ := β * (θ.1 + θ.2 * (γ * s))

theorem lineLow_le_lineHigh (hα : 0 < α) (hαβ : α ≤ β) (hδγ : δ ≤ γ) (hδ : 0 < δ) (hb₀ : 0 < b₀)
    {θ : ℝ × ℝ} (hθ : θ ∈ lineStates b₀ b₁) (hs : 0 ≤ s) :
    lineLow α δ θ s ≤ lineHigh β γ θ s := by
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδγ hs) hθ.2
  have h₂ := hθ.1.1
  have h₃ := mul_nonneg hθ.2 (mul_nonneg hδ.le hs)
  exact mul_le_mul hαβ (by linarith) (by linarith) (by linarith)

/-- **States confusable at two abscissas are confusable in between.** -/
theorem endsConfuse_line {P : Set (ℝ × ℝ)} :
    EndsConfuse (lineLow α δ) (lineHigh β γ) P p q :=
  endsConfuse_of_affine (fun θ θ' => α * θ.1 - β * θ'.1)
    (fun θ θ' => α * (θ.2 * δ) - β * (θ'.2 * γ)) fun θ _ θ' _ s _ => by
      rw [lineLow, lineHigh]
      constructor <;> intro h <;> linarith

theorem mem_confusable_line (hα : 0 < α) {θ θ' : ℝ × ℝ} :
    s ∈ confusable (lineLow α δ) (lineHigh β γ) θ θ' ↔
      θ.1 + θ.2 * (δ * s) ≤ β / α * (θ'.1 + θ'.2 * (γ * s)) ∧
        θ'.1 + θ'.2 * (δ * s) ≤ β / α * (θ.1 + θ.2 * (γ * s)) := by
  rw [← mul_le_mul_iff_ratio hα, ← mul_le_mul_iff_ratio hα]
  rfl

/-- What the sample at `q` alone enforces, using the known range of the intercept. -/
def farPoint (δ γ R b₀ b₁ q : ℝ) : ℝ × ℝ := (R * γ / δ - 1, (R * b₁ - b₀) / (δ * q))

/-- What the samples at `p` and `q` enforce together when their abscissa ranges are disjoint. -/
def bothPoint (δ γ R b₁ p q : ℝ) : ℝ × ℝ :=
  ((R ^ 2 * (γ * q) - δ * p) / (R * (δ * q - γ * p)) - 1,
    (R ^ 2 - 1) * b₁ / (R * (δ * q - γ * p)))

/-- The one or two lines that limit slopes sharing a record. -/
def relPoints (δ γ R b₀ b₁ p q : ℝ) : Set (ℝ × ℝ) :=
  {w | w = farPoint δ γ R b₀ b₁ q ∨ γ * p < δ * q ∧ w = bothPoint δ γ R b₁ p q}

theorem finite_relPoints : (relPoints δ γ R b₀ b₁ p q).Finite :=
  ((finite_singleton _).insert _).subset (s := {farPoint δ γ R b₀ b₁ q, bothPoint δ γ R b₁ p q})
    fun _ h => h.elim .inl fun h => .inr h.2

theorem relPoints_snd_nonneg (hδ : 0 < δ) (hR : 1 ≤ R) (hb₀ : 0 < b₀) (hb : b₀ ≤ b₁) (hq : 0 < q) :
    ∀ w ∈ relPoints δ γ R b₀ b₁ p q, 0 ≤ w.2 := by
  rintro w (rfl | ⟨h, rfl⟩)
  · have := mul_nonneg (sub_nonneg.2 hR) (hb₀.le.trans hb)
    exact div_nonneg (by linarith) (by positivity)
  · exact div_nonneg (mul_nonneg (sub_nonneg.2 (one_le_pow₀ hR)) (hb₀.le.trans hb))
      (mul_nonneg (by linarith) (by linarith))

theorem le_farPoint_iff (hδ : 0 < δ) (hq : 0 < q) :
    m ≤ k * (1 + (farPoint δ γ R b₀ b₁ q).1) + (farPoint δ γ R b₀ b₁ q).2 ↔
      b₀ + m * (δ * q) ≤ R * (b₁ + k * (γ * q)) := by
  have h : k * (1 + (farPoint δ γ R b₀ b₁ q).1) + (farPoint δ γ R b₀ b₁ q).2 =
      (R * (b₁ + k * (γ * q)) - b₀) / (δ * q) := by
    simp only [farPoint]
    field_simp
    ring
  rw [h, le_div_iff₀ (by positivity), le_sub_iff_add_le']

theorem le_bothPoint_iff (hR : 0 < R) (h : γ * p < δ * q) :
    m ≤ k * (1 + (bothPoint δ γ R b₁ p q).1) + (bothPoint δ γ R b₁ p q).2 ↔
      b₁ + k * (δ * p) + R * (m * (δ * q)) ≤
        R ^ 2 * (b₁ + k * (γ * q)) + R * (m * (γ * p)) := by
  have h₀ : 0 < R * (δ * q - γ * p) := mul_pos hR (sub_pos.2 h)
  have h₁ : k * (1 + (bothPoint δ γ R b₁ p q).1) + (bothPoint δ γ R b₁ p q).2 =
      (k * (R ^ 2 * (γ * q) - δ * p) + (R ^ 2 - 1) * b₁) / (R * (δ * q - γ * p)) := by
    simp only [bothPoint, add_sub_cancel]
    rw [← mul_div_assoc, ← add_div]
  rw [h₁, le_div_iff₀ h₀]
  constructor <;> intro h <;> linarith

/-- **Which slopes can share a record.** For slopes `k ≤ m`, some intercepts in `[b₀, b₁]` make the
two states confusable at `p` and at `q` exactly when `m` lies below the lines of `relPoints`. -/
theorem exists_confusable_iff (hα : 0 < α) (hαβ : α ≤ β) (hδ : 0 < δ) (hδγ : δ ≤ γ) (hb₀ : 0 < b₀)
    (hb : b₀ ≤ b₁) (hp : 0 < p) (hpq : p < q) (hk : 0 ≤ k) (hkm : k ≤ m) :
    (∃ b ∈ Icc b₀ b₁, ∃ b' ∈ Icc b₀ b₁,
      p ∈ confusable (lineLow α δ) (lineHigh β γ) (b, k) (b', m) ∧
        q ∈ confusable (lineLow α δ) (lineHigh β γ) (b, k) (b', m)) ↔
      ∀ w ∈ relPoints δ γ (β / α) b₀ b₁ p q, m ≤ k * (1 + w.1) + w.2 := by
  have hR : 1 ≤ β / α := (one_le_div hα).2 hαβ
  simp only [mem_confusable_line hα]
  generalize β / α = R at hR ⊢
  have hR₀ : 0 < R := by linarith
  have hq : 0 < q := hp.trans hpq
  have hγ : 0 < γ := hδ.trans_le hδγ
  have hb₁ : 0 < b₁ := hb₀.trans_le hb
  have hm : 0 ≤ m := hk.trans hkm
  constructor
  · rintro ⟨b, hbI, b', hbI', ⟨h₁, h₂⟩, h₃, h₄⟩ w (rfl | ⟨h, rfl⟩)
    · rw [le_farPoint_iff hδ hq]
      have := mul_le_mul_of_nonneg_left hbI.2 hR₀.le
      linarith [hbI'.1]
    · rw [le_bothPoint_iff hR₀ h]
      have h₅ := mul_le_mul_of_nonneg_left h₄ hR₀.le
      have h₆ := mul_nonneg (sub_nonneg.2 (one_le_pow₀ hR (n := 2))) (sub_nonneg.2 hbI.2)
      linarith
  · intro H
    have h₁ := (le_farPoint_iff hδ hq).1 (H _ (.inl rfl))
    have hkp : 0 ≤ k * (δ * p) := by positivity
    have hkp' : k * (δ * p) ≤ k * (γ * p) := by gcongr
    have hkm' : k * (δ * p) ≤ m * (δ * p) := by gcongr
    have hmp : m * (δ * p) ≤ m * (γ * p) := by gcongr
    have hRk := mul_nonneg (sub_nonneg.2 hR) (hkp.trans hkp')
    have hRb := mul_nonneg (sub_nonneg.2 hR) hb₁.le
    have hd : (b₁ + k * (δ * p)) / R ≤ b₁ + k * (δ * p) :=
      div_le_self (by linarith) hR
    have hd' : R * ((b₁ + k * (δ * p)) / R) = b₁ + k * (δ * p) := mul_div_cancel₀ _ hR₀.ne'
    have hle := le_max_right b₀ ((b₁ + k * (δ * p)) / R - m * (γ * p))
    have hle' := mul_le_mul_of_nonneg_left hle hR₀.le
    refine ⟨b₁, ⟨hb, le_rfl⟩, max b₀ ((b₁ + k * (δ * p)) / R - m * (γ * p)),
      ⟨le_max_left _ _, max_le hb (by linarith)⟩, ⟨by linarith, ?_⟩, ?_, ?_⟩
    · rw [← le_sub_iff_add_le]
      refine max_le ?_ (by linarith)
      rcases le_total (m * δ) (R * (k * γ)) with h | h
      · linarith [mul_le_mul_of_nonneg_right h hp.le]
      · linarith [mul_le_mul_of_nonneg_left hpq.le (sub_nonneg.2 h)]
    · have h₂ : 0 ≤ (R - 1) * (m * (γ * (q - p))) :=
        mul_nonneg (sub_nonneg.2 hR) (mul_nonneg hm (mul_nonneg hγ.le (sub_nonneg.2 hpq.le)))
      have h₃ : k * (δ * (q - p)) ≤ m * (γ * (q - p)) :=
        mul_le_mul hkm (mul_le_mul_of_nonneg_right hδγ (sub_nonneg.2 hpq.le))
          (mul_nonneg hδ.le (sub_nonneg.2 hpq.le)) hm
      linarith
    · rw [← le_sub_iff_add_le]
      refine max_le (by linarith) ?_
      rcases lt_or_ge (γ * p) (δ * q) with h | h
      · have h₂ := (le_bothPoint_iff hR₀ h).1 (H _ (.inr ⟨h, rfl⟩))
        refine le_of_mul_le_mul_left ?_ hR₀
        linarith
      · have h₂ := mul_le_mul_of_nonneg_left h hm
        have h₃ : k * (γ * p) ≤ k * (γ * q) := by gcongr
        have h₄ := mul_nonneg (sub_nonneg.2 hR) ((hkp.trans hkp').trans h₃)
        linarith

/-- **Exact least error for `log (1 + m)`** over all finite designs in `[p, q]` and all estimators,
with relative error in both coordinates and an intercept known to lie in `[b₀, b₁]`. The design
`{p, q}` attains it. -/
theorem isLeast_relativeSlopeError (hα : 0 < α) (hαβ : α ≤ β) (hδ : 0 < δ) (hδγ : δ ≤ γ)
    (hb₀ : 0 < b₀) (hb : b₀ ≤ b₁) (hp : 0 < p) (hpq : p < q) :
    ∃ v ∈ relPoints δ γ (β / α) b₀ b₁ p q, ∃ w ∈ relPoints δ γ (β / α) b₀ b₁ p q,
      (∀ v' ∈ relPoints δ γ (β / α) b₀ b₁ p q, ∀ w' ∈ relPoints δ γ (β / α) b₀ b₁ p q,
        pairValue v w ≤ pairValue v' w') ∧
      IsLeast (recoveryError (BandReading (lineLow α δ) (lineHigh β γ) (lineStates b₀ b₁) ![p, q])
        fun θ => Real.log (1 + θ.2)) (Real.log (1 + pairValue v w) / 2) ∧
      IsLeast (designError (lineLow α δ) (lineHigh β γ) (lineStates b₀ b₁) (Icc p q)
        fun θ => Real.log (1 + θ.2)) (Real.log (1 + pairValue v w) / 2) := by
  have hle : ∀ θ ∈ lineStates b₀ b₁, ∀ s ∈ Icc p q, lineLow α δ θ s ≤ lineHigh β γ θ s :=
    fun θ hθ s hs => lineLow_le_lineHigh hα hαβ hδγ hδ hb₀ hθ (hp.le.trans hs.1)
  have hs := relPoints_snd_nonneg (γ := γ) (p := p) hδ ((one_le_div hα).2 hαβ) hb₀ hb
    (hp.trans hpq)
  have key : recoveryError (BandReading (lineLow α δ) (lineHigh β γ) (lineStates b₀ b₁) ![p, q])
      (fun θ => Real.log (1 + θ.2)) = lineError (relPoints δ γ (β / α) b₀ b₁ p q) := by
    have hx : ∀ i, (![p, q] : Fin 2 → ℝ) i ∈ Icc p q := by
      simp [Fin.forall_fin_two, hpq.le]
    ext B
    rw [mem_bandError_iff fun θ hθ i => hle θ hθ _ (hx i)]
    constructor
    · intro H k hk m hkm hw
      obtain ⟨b, hbI, b', hbI', h₁, h₂⟩ :=
        (exists_confusable_iff hα hαβ hδ hδγ hb₀ hb hp hpq hk hkm).2 hw
      exact H (b, k) ⟨hbI, hk⟩ (b', m) ⟨hbI', hk.trans hkm⟩ (Fin.forall_fin_two.2 ⟨h₁, h₂⟩)
    · rintro H ⟨b, k⟩ ⟨hbI, hk⟩ ⟨b', m⟩ ⟨hbI', hm⟩ hc
      rcases le_total k m with hkm | hkm
      · exact H k hk m hkm ((exists_confusable_iff hα hαβ hδ hδγ hb₀ hb hp hpq hk hkm).1
          ⟨b, hbI, b', hbI', hc 0, hc 1⟩)
      · have hm₀ : 0 ≤ m := hm
        have h₁ := nonneg_of_mem_lineError hs H
        have h₂ := Real.log_le_log (by linarith) (show 1 + m ≤ 1 + k by linarith)
        simp only
        linarith
  obtain ⟨v, hv, w, hw, hmin, h⟩ := isLeast_lineError
    (finite_relPoints (δ := δ) (γ := γ) (R := β / α) (b₀ := b₀) (b₁ := b₁) (p := p) (q := q))
    ⟨_, .inl rfl⟩ hs
  rw [designError_eq_ends hpq.le hle endsConfuse_line, key]
  exact ⟨v, hv, w, hw, hmin, h, h⟩

end

end FormalChem.Foundations.RelativeLineRecovery
