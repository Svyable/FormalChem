module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Recovering the intercept of a line from interval readings

A state is an intercept `s` and a slope `b` in a known set. A run at setting `x` can return any
number between `s + p x - b * u x` and `s + q x - b * v x`, where `v x ≤ u x` and `p x ≤ q x`. This
is what remains of a line in a coordinate that is itself only known to lie in `[v x, u x]`.

* `mem_recoveryError_iff`: for any relation between states and records, an estimator with error
  `B` exists exactly when two states sharing a record have targets at most `2 * B` apart.
* `intervalError_eq_empty`: if the slope is unlimited and every setting is uncertain, no finite
  set of runs guarantees any finite error for the intercept.
* `isLeast_intervalDesignError`: if the slope lies in `[α, β]` and one allowed setting `h` has the
  least `v`, the least `u - v` and the least `q - p`, the least worst-case error over all finite
  designs and all estimators is `interceptRadius`, evaluated at the largest `slopeFloor` of an
  allowed setting `t`. The two runs `t` and `h` attain it.
* `isLeast_intervalError`: the same formula gives the exact least error of any single design that
  contains `h`.

## Provenance
The first statement is the classical identity "least error is half the diameter of the set of
targets sharing a record" of information-based complexity and optimal recovery (Smolyak; Micchelli
and Rivlin; Traub, Wasilkowski and Wozniakowski). The bounds use its two-point form and one
multiplier. The proofs here are self-contained.

## Physical Scope
- All quantities are dimensionless real numbers; clients supply units.
- Errors are deterministic and may differ from run to run; no distribution is assumed.
-/

@[expose] public section

namespace FormalChem.Foundations.IntervalReadingRecovery

noncomputable section

section General

variable {Θ Θ' Z : Type*}

/-- The errors `B` that some estimator guarantees for the target `τ`, when state `θ` can produce
exactly the records `z` with `Rec θ z`. The estimator is an arbitrary function. -/
def recoveryError (Rec : Θ → Z → Prop) (τ : Θ → ℝ) : Set ℝ :=
  {B | ∃ est : Z → ℝ, ∀ θ z, Rec θ z → |est z - τ θ| ≤ B}

/-- An error `B` can be guaranteed exactly when states sharing a record have targets at most
`2 * B` apart. -/
theorem mem_recoveryError_iff {Rec : Θ → Z → Prop} {τ : Θ → ℝ} {B : ℝ} :
    B ∈ recoveryError Rec τ ↔ ∀ θ θ' z, Rec θ z → Rec θ' z → τ θ' - τ θ ≤ 2 * B := by
  constructor
  · rintro ⟨est, h⟩ θ θ' z hz hz'
    linarith [(abs_le.1 (h θ z hz)).2, (abs_le.1 (h θ' z hz')).1]
  · intro h
    refine ⟨fun z => sSup {r | ∃ θ, Rec θ z ∧ τ θ = r} - B, fun θ z hz => ?_⟩
    have hb : ∀ r ∈ {r | ∃ θ, Rec θ z ∧ τ θ = r}, r ≤ τ θ + 2 * B := by
      rintro _ ⟨θ', hz', rfl⟩
      linarith [h θ θ' z hz hz']
    have h₁ := le_csSup ⟨τ θ + 2 * B, hb⟩
      (show τ θ ∈ {r | ∃ θ, Rec θ z ∧ τ θ = r} from ⟨θ, hz, rfl⟩)
    have h₂ := csSup_le (Set.nonempty_of_mem
      (show τ θ ∈ {r | ∃ θ, Rec θ z ∧ τ θ = r} from ⟨θ, hz, rfl⟩)) hb
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Fewer possible records for each state can only help. -/
theorem recoveryError_mono {Rec Rec' : Θ → Z → Prop} {τ : Θ → ℝ}
    (h : ∀ θ z, Rec θ z → Rec' θ z) : recoveryError Rec' τ ⊆ recoveryError Rec τ := by
  rintro B ⟨est, hest⟩
  exact ⟨est, fun θ z hz => hest θ z (h θ z hz)⟩

/-- Renaming the states and rescaling the target by `c > 0` rescales the guaranteed errors. -/
theorem mem_recoveryError_reparam {Rec : Θ → Z → Prop} {τ : Θ → ℝ} {Rec' : Θ' → Z → Prop}
    {τ' : Θ' → ℝ} {c a B : ℝ} (hc : 0 < c) (f : Θ → Θ') (hf : ∀ θ z, Rec θ z → Rec' (f θ) z)
    (hs : ∀ θ' z, Rec' θ' z → ∃ θ, f θ = θ' ∧ Rec θ z) (hτ : ∀ θ, τ θ = c * τ' (f θ) + a) :
    c * B ∈ recoveryError Rec τ ↔ B ∈ recoveryError Rec' τ' := by
  simp only [mem_recoveryError_iff]
  constructor
  · intro h θ₁ θ₂ z h₁ h₂
    obtain ⟨η₁, rfl, k₁⟩ := hs _ _ h₁
    obtain ⟨η₂, rfl, k₂⟩ := hs _ _ h₂
    have := h _ _ _ k₁ k₂
    rw [hτ, hτ] at this
    nlinarith
  · intro h θ₁ θ₂ z h₁ h₂
    have := h _ _ _ (hf _ _ h₁) (hf _ _ h₂)
    rw [hτ, hτ]
    nlinarith

/-- `IsLeast` form of `mem_recoveryError_reparam`. -/
theorem isLeast_recoveryError_reparam {Rec : Θ → Z → Prop} {τ : Θ → ℝ} {Rec' : Θ' → Z → Prop}
    {τ' : Θ' → ℝ} {c a B : ℝ} (hc : 0 < c) (f : Θ → Θ') (hf : ∀ θ z, Rec θ z → Rec' (f θ) z)
    (hs : ∀ θ' z, Rec' θ' z → ∃ θ, f θ = θ' ∧ Rec θ z) (hτ : ∀ θ, τ θ = c * τ' (f θ) + a)
    (h : IsLeast (recoveryError Rec' τ') B) : IsLeast (recoveryError Rec τ) (c * B) := by
  have key := fun B => mem_recoveryError_reparam (B := B) hc f hf hs hτ
  refine ⟨(key B).2 h.1, fun C hC => ?_⟩
  have hC' : C / c ∈ recoveryError Rec' τ' := (key _).1 (by rwa [mul_div_cancel₀ _ hc.ne'])
  have := (le_div_iff₀ hc).1 (h.2 hC')
  linarith

end General

section Interval

variable {X ι : Type*} {p q u v : X → ℝ} {K : Set ℝ} {x : ι → X}

/-- The state `θ = (s, b)` has its slope in `K` and can produce the record `z`: each entry lies
between `s + p - b * u` and `s + q - b * v` at the setting of its run. -/
def IntervalReading (p q u v : X → ℝ) (K : Set ℝ) (x : ι → X) (θ : ℝ × ℝ) (z : ι → ℝ) : Prop :=
  θ.2 ∈ K ∧ ∀ i, θ.1 + p (x i) - θ.2 * u (x i) ≤ z i ∧ z i ≤ θ.1 + q (x i) - θ.2 * v (x i)

/-- The errors that some estimator guarantees for the intercept `s` from the runs `x`. -/
def intervalError (p q u v : X → ℝ) (K : Set ℝ) (x : ι → X) : Set ℝ :=
  recoveryError (IntervalReading p q u v K x) Prod.fst

/-- Two states share a record exactly when their reading intervals meet in every run. -/
theorem mem_intervalError_iff (hK : ∀ b ∈ K, 0 ≤ b) (hx : ∀ i, v (x i) ≤ u (x i))
    (he : ∀ i, p (x i) ≤ q (x i)) {B : ℝ} :
    B ∈ intervalError p q u v K x ↔ ∀ D, ∀ b ∈ K, ∀ b' ∈ K,
      (∀ i, D ≤ q (x i) - p (x i) + b' * u (x i) - b * v (x i) ∧
        -D ≤ q (x i) - p (x i) + b * u (x i) - b' * v (x i)) → D ≤ 2 * B := by
  rw [intervalError, mem_recoveryError_iff]
  constructor
  · intro h D b hb b' hb' hD
    have := h (0, b) (D, b')
      (fun i => max (0 + p (x i) - b * u (x i)) (D + p (x i) - b' * u (x i)))
      ⟨hb, fun i => ⟨le_max_left _ _, max_le ?_ ?_⟩⟩
      ⟨hb', fun i => ⟨le_max_right _ _, max_le ?_ ?_⟩⟩
    · simpa using this
    · have := mul_le_mul_of_nonneg_left (hx i) (hK b hb)
      simp only; linarith [he i]
    · have := (hD i).1
      simp only; linarith
    · have := (hD i).2
      simp only; linarith
    · have := mul_le_mul_of_nonneg_left (hx i) (hK b' hb')
      simp only; linarith [he i]
  · rintro h ⟨s, b⟩ ⟨s', b'⟩ z ⟨hb, hz⟩ ⟨hb', hz'⟩
    refine h _ b hb b' hb' fun i => ?_
    have h₁ := hz i
    have h₂ := hz' i
    simp only at h₁ h₂
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- **An unlimited slope and uncertain settings guarantee nothing.** If slopes in `K` are not
bounded and `u - v ≥ g > 0` at every setting used, no estimator guarantees any finite error. -/
theorem intervalError_eq_empty (hK : ∀ b ∈ K, 0 ≤ b) (hK' : ¬BddAbove K)
    (he : ∀ i, p (x i) ≤ q (x i)) {g : ℝ} (hg : 0 < g) (hu : ∀ i, v (x i) + g ≤ u (x i)) :
    intervalError p q u v K x = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun B hB => ?_
  rw [mem_intervalError_iff hK (fun i => by linarith [hu i]) he] at hB
  obtain ⟨b, hb, hlt⟩ := not_bddAbove_iff.1 hK' ((2 * |B| + 1) / g)
  have hbig : 2 * |B| + 1 ≤ b * g := ((div_lt_iff₀ hg).1 hlt).le
  have := hB (b * g) b hb b hb fun i => by
    have h₁ := mul_le_mul_of_nonneg_left (hu i) (hK b hb)
    have h₂ : 0 ≤ b * g := mul_nonneg (hK b hb) hg.le
    constructor <;> linarith [he i]
  linarith [le_abs_self B]

/-- The least slope still compatible, in the worst case, with a run at `t` beside one at `h` when
the slope may be as large as `β`. -/
def slopeFloor (p q u v : X → ℝ) (β : ℝ) (h t : X) : ℝ :=
  (β * (v t - u h) - (q t - p t) - (q h - p h)) / (u t - v h)

/-- Half the largest gap in the intercept between slopes `b` and `β` that agree at `h`. -/
def interceptRadius (p q u v : X → ℝ) (β : ℝ) (h : X) (b : ℝ) : ℝ :=
  (q h - p h + β * u h - b * v h) / 2

/-- `h` is the best single setting among those in `S`: it has the least `v`, the least width
`u - v` and the least error `q - p`, and the widths are positive. -/
structure IsAnchor (p q u v : X → ℝ) (S : Set X) (h : X) : Prop where
  /-- The anchor is allowed. -/
  mem : h ∈ S
  /-- Settings are nonnegative. -/
  nonneg : 0 ≤ v h
  /-- The anchor itself is uncertain. -/
  lt : v h < u h
  /-- Reading errors are nonnegative. -/
  err : p h ≤ q h
  /-- The anchor has the least lower end. -/
  low : ∀ t ∈ S, v h ≤ v t
  /-- The anchor has the least width. -/
  width : ∀ t ∈ S, u h - v h ≤ u t - v t
  /-- The anchor has the least reading error. -/
  err_le : ∀ t ∈ S, q h - p h ≤ q t - p t

variable {S : Set X} {h t : X} {α β b : ℝ}

/-- The slope floor never exceeds the slope cap. -/
theorem slopeFloor_le (H : IsAnchor p q u v S h) (hβ : 0 ≤ β) (ht : t ∈ S) :
    slopeFloor p q u v β h t ≤ β := by
  have h₁ := H.lt
  have h₂ := H.low t ht
  have h₃ := H.width t ht
  rw [slopeFloor, div_le_iff₀ (by linarith)]
  have := mul_le_mul_of_nonneg_left (show v t - u h ≤ u t - v h by linarith) hβ
  linarith [H.err, H.err_le t ht]

/-- **Lower bound for every estimator.** If no run used has a slope floor above `b`, the guaranteed
error is at least `interceptRadius` at `b`. -/
theorem interceptRadius_le (H : IsAnchor p q u v S h) (hα : 0 ≤ α) (hαb : α ≤ b) (hbβ : b ≤ β)
    (hx : ∀ i, x i ∈ S) (hb : ∀ i, slopeFloor p q u v β h (x i) ≤ b) {B : ℝ}
    (hB : B ∈ intervalError p q u v (Set.Icc α β) x) : interceptRadius p q u v β h b ≤ B := by
  have h₁ := H.lt
  rw [mem_intervalError_iff (K := Set.Icc α β) (fun b hb => hα.trans hb.1)
    (fun i => by linarith [H.width _ (hx i)])
    (fun i => by linarith [H.err, H.err_le _ (hx i)])] at hB
  have := hB (q h - p h + β * u h - b * v h) b ⟨hαb, hbβ⟩ β ⟨hαb.trans hbβ, le_rfl⟩ fun i => by
    have h₂ := H.low _ (hx i)
    have h₃ := H.width _ (hx i)
    have h₄ := H.err_le _ (hx i)
    have h₅ := (div_le_iff₀ (by linarith)).1 (hb i)
    constructor
    · have k₁ := mul_nonneg (sub_nonneg.2 hbβ) (sub_nonneg.2 h₂)
      have k₂ := mul_nonneg (hα.trans (hαb.trans hbβ)) (sub_nonneg.2 h₃)
      linarith
    · linarith
  rw [interceptRadius]
  linarith

/-- **Upper bound.** The runs `t` and `h` guarantee `interceptRadius` at the larger of the known
least slope and the slope floor of `t`. -/
theorem interceptRadius_mem (H : IsAnchor p q u v S h) (hα : 0 ≤ α)
    (hx : ∀ i, x i ∈ S) (ht : t ∈ Set.range x) (hh : h ∈ Set.range x) :
    interceptRadius p q u v β h (max α (slopeFloor p q u v β h t)) ∈
      intervalError p q u v (Set.Icc α β) x := by
  have h₁ := H.lt
  rw [mem_intervalError_iff (K := Set.Icc α β) (fun b hb => hα.trans hb.1)
    (fun i => by linarith [H.width _ (hx i)])
    (fun i => by linarith [H.err, H.err_le _ (hx i)])]
  intro D b hb b' hb' hD
  obtain ⟨i, rfl⟩ := ht
  obtain ⟨j, hj⟩ := hh
  have hDh := (hD j).1
  have hDt := (hD i).2
  rw [hj] at hDh
  have h₂ := H.low _ (hx i)
  have h₃ := H.width _ (hx i)
  have hpos : 0 < u (x i) - v h := by linarith
  have hu : 0 ≤ u h := H.nonneg.trans h₁.le
  have k₁ := mul_le_mul_of_nonneg_right hb'.2 hu
  rw [interceptRadius]
  rcases le_total α (slopeFloor p q u v β h (x i)) with hc | hc
  · rw [max_eq_right hc]
    have hφ : slopeFloor p q u v β h (x i) * (u (x i) - v h) =
        β * (v (x i) - u h) - (q (x i) - p (x i)) - (q h - p h) := by
      rw [slopeFloor, div_mul_cancel₀ _ hpos.ne']
    set φ := slopeFloor p q u v β h (x i)
    -- weigh the condition at `h` by `u t` and the condition at `t` by `v h`
    have k₂ : D * (u (x i) - v h) ≤ (q h - p h + β * u h - φ * v h) * (u (x i) - v h) := by
      have m₁ := mul_le_mul_of_nonneg_left hDh (show 0 ≤ u (x i) by linarith [H.nonneg])
      have m₂ := mul_le_mul_of_nonneg_left hDt H.nonneg
      have m₃ : 0 ≤ (β - b') * (u h * u (x i) - v h * v (x i)) := by
        refine mul_nonneg (sub_nonneg.2 hb'.2) ?_
        nlinarith [H.nonneg]
      have m₄ : φ * v h * (u (x i) - v h) =
          v h * (β * (v (x i) - u h) - (q (x i) - p (x i)) - (q h - p h)) := by
        rw [← hφ]; ring
      nlinarith
    linarith [le_of_mul_le_mul_right k₂ hpos]
  · rw [max_eq_left hc]
    have := mul_le_mul_of_nonneg_right hb.1 H.nonneg
    linarith

/-- **Exact least error of one design.** If the design contains `h` and its largest slope floor is
reached at the run `t`, the least error over all estimators is `interceptRadius`. -/
theorem isLeast_intervalError (H : IsAnchor p q u v S h) (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hx : ∀ i, x i ∈ S) (ht : t ∈ Set.range x) (hh : h ∈ Set.range x)
    (hmax : ∀ i, slopeFloor p q u v β h (x i) ≤ slopeFloor p q u v β h t) :
    IsLeast (intervalError p q u v (Set.Icc α β) x)
      (interceptRadius p q u v β h (max α (slopeFloor p q u v β h t))) := by
  have htS : t ∈ S := by
    obtain ⟨i, rfl⟩ := ht
    exact hx i
  exact ⟨interceptRadius_mem H hα hx ht hh, fun B hB =>
    interceptRadius_le H hα (le_max_left _ _) (max_le hαβ (slopeFloor_le H (hα.trans hαβ) htS)) hx
      (fun i => (hmax i).trans (le_max_right _ _)) hB⟩

/-- **Exact least error over all finite designs and all estimators.** The two runs at `h` and at a
setting `t` with the largest slope floor are best among all finite designs in `S`. -/
theorem isLeast_intervalDesignError (H : IsAnchor p q u v S h) (hα : 0 ≤ α) (hαβ : α ≤ β)
    (ht : t ∈ S) (hmax : ∀ r ∈ S, slopeFloor p q u v β h r ≤ slopeFloor p q u v β h t) :
    IsLeast {B | ∃ (n : ℕ) (x : Fin n → X), (∀ i, x i ∈ S) ∧
        B ∈ intervalError p q u v (Set.Icc α β) x}
      (interceptRadius p q u v β h (max α (slopeFloor p q u v β h t))) := by
  refine ⟨⟨2, ![t, h], ?_, interceptRadius_mem H hα ?_ ⟨0, rfl⟩ ⟨1, rfl⟩⟩, ?_⟩
  · simpa [Fin.forall_fin_two] using ⟨ht, H.mem⟩
  · simpa [Fin.forall_fin_two] using ⟨ht, H.mem⟩
  · rintro B ⟨n, x, hx, hB⟩
    exact interceptRadius_le H hα (le_max_left _ _)
      (max_le hαβ (slopeFloor_le H (hα.trans hαβ) ht)) hx
      (fun i => (hmax _ (hx i)).trans (le_max_right _ _)) hB

end Interval

end

end FormalChem.Foundations.IntervalReadingRecovery
