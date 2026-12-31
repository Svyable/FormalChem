module

public import Chemlib.Kinetics.ArrheniusLaw
public import Chemlib.SurfaceAndCatalysis.EyringTST
public import FormalChem.Foundations.SharedOffsetRecovery

/-!
# Activation entropy and prefactor when the temperatures are uncertain

Rate constants are measured at finitely many temperatures in `[T₁, T₂]`. Each reading of `log k` is
within `ε`, and each true temperature is within `δ` of the nominal one. The wanted quantity is the
intercept: the activation entropy `S` of the Eyring equation, or `log A` of the Arrhenius equation.

* `isLeast_eyringExactError` (an instance of an earlier result, not a new one): with exact
  temperatures the least worst-case error of `S` over all finite sets of temperatures and all
  estimators is `R * (ε * ((T₂ + T₁) / (T₂ - T₁)))`.
* `eyringError_eq_empty`: with independent temperature errors and no upper bound on the activation
  enthalpy, no finite set of runs guarantees any finite error for `S`.
* `isLeast_eyringError_ends`, `isLeast_arrheniusError_ends`: if the enthalpy or energy is known to
  lie in an interval, and `(T₂ - T₁) ^ 2 ≤ 2 * T₁ ^ 2 + 2 * δ ^ 2`, the two end temperatures attain
  the exact least error. `eyring_ends_best_iff`: this condition on the window is necessary if the
  ends are to be best for every upper bound on the enthalpy.
* `eyringOffsetError_eq_empty`: if one unknown thermometer offset is shared by all runs, two
  temperatures guarantee nothing. `isLeast_eyringOffsetError`, `isLeast_arrheniusOffsetError`: three
  temperatures suffice without any bound on the enthalpy, and the exact least error is
  `offsetRadius`.

The uncertain temperature enters both the factor `T` and the exponent of the Eyring equation; both
are treated exactly.

## Provenance
The rate laws are `Chemlib.Kinetics.ArrheniusLaw.arrhenius` and
`Chemlib.SurfaceAndCatalysis.EyringTST.gibbsRate`. The general statements and their classical
sources are in `ReciprocalReadingRecovery` and `SharedOffsetRecovery`.

## Physical Scope
- Temperatures are absolute and positive: `δ < T₁`.
- Unit transmission coefficient, temperature-independent activation enthalpy `H ≥ 0` and entropy
  `S`, or a temperature-independent prefactor `A > 0` and activation energy `Ea ≥ 0`.
- `S` and `R` share units, `H` and `Ea` have the units of `R * T`, and `log k` is the logarithm of
  the numerical value of `k` in the units of `kB * T / h`.
- `ε` bounds the error of `log k`. Subtracting the logarithm of the nominal temperature, as in an
  Eyring plot of `log (k / T)`, changes no information.
-/

@[expose] public section

namespace FormalChem.Kinetics.ActivationTemperatureError

open Chemlib.Kinetics.ArrheniusLaw (arrhenius log_arrhenius)
open Chemlib.SurfaceAndCatalysis.EyringTST (gibbsRate eyring_plot)
open FormalChem.Foundations.IntervalReadingRecovery
open FormalChem.Foundations.ReciprocalReadingRecovery
open FormalChem.Foundations.SharedOffsetRecovery
open Real

noncomputable section

variable {ι : Type*} {kB h R δ ε T₁ T₂ E₀ E₁ H₀ H₁ B : ℝ} {Es Hs : Set ℝ} {x : ι → ℝ}

/-- The errors that some estimator guarantees for the activation entropy `S` when the activation
enthalpy lies in `Hs`, the true temperature of each run is within `δ` of the nominal `x i`, and
`log k` is read to within `ε`. -/
def eyringError (kB h R δ ε : ℝ) (Hs : Set ℝ) (x : ι → ℝ) : Set ℝ :=
  {B | ∃ est : (ι → ℝ) → ℝ, ∀ S, ∀ H ∈ Hs, ∀ t : ι → ℝ, (∀ i, |t i - x i| ≤ δ) →
    ∀ z : ι → ℝ, (∀ i, |z i - log (gibbsRate kB h R (t i) (H - t i * S))| ≤ ε) → |est z - S| ≤ B}

/-- The errors that some estimator guarantees for `log A` when the activation energy lies in `Es`,
the true temperature of each run is within `δ` of the nominal `x i`, and `log k` is read to within
`ε`. -/
def arrheniusError (R δ ε : ℝ) (Es : Set ℝ) (x : ι → ℝ) : Set ℝ :=
  {B | ∃ est : (ι → ℝ) → ℝ, ∀ A, 0 < A → ∀ Ea ∈ Es, ∀ t : ι → ℝ, (∀ i, |t i - x i| ≤ δ) →
    ∀ z : ι → ℝ, (∀ i, |z i - log (arrhenius A Ea R (t i))| ≤ ε) → |est z - log A| ≤ B}

/-- As `eyringError` with `H ≥ 0`, but every run has the same unknown temperature offset `c`. -/
def eyringOffsetError (kB h R δ ε : ℝ) (x : ι → ℝ) : Set ℝ :=
  {B | ∃ est : (ι → ℝ) → ℝ, ∀ S H c, 0 ≤ H → |c| ≤ δ → ∀ z : ι → ℝ,
    (∀ i, |z i - log (gibbsRate kB h R (x i + c) (H - (x i + c) * S))| ≤ ε) → |est z - S| ≤ B}

/-- As `arrheniusError` with `Ea ≥ 0`, but every run has the same unknown temperature offset. -/
def arrheniusOffsetError (R δ ε : ℝ) (x : ι → ℝ) : Set ℝ :=
  {B | ∃ est : (ι → ℝ) → ℝ, ∀ A Ea c, 0 < A → 0 ≤ Ea → |c| ≤ δ → ∀ z : ι → ℝ,
    (∀ i, |z i - log (arrhenius A Ea R (x i + c))| ≤ ε) → |est z - log A| ≤ B}

/-- The logarithm of the Eyring rate is a reciprocal law with power one. -/
theorem log_gibbsRate_eq (hk : 0 < kB) (hh : 0 < h) (hR : 0 < R) {t : ℝ} (ht : 0 < t) (H S : ℝ) :
    log (gibbsRate kB h R t (H - t * S)) = reciprocalLaw 1 (log (kB / h) + S / R) (H / R) t := by
  have hpos : 0 < gibbsRate kB h R t (H - t * S) :=
    mul_pos (div_pos (mul_pos hk ht) hh) (exp_pos _)
  have := eyring_plot hk hh hR ht H S
  rw [log_div hpos.ne' ht.ne'] at this
  rw [reciprocalLaw, div_eq_mul_one_div (H / R)]
  linarith

/-- The logarithm of the Arrhenius rate is a reciprocal law with power zero. -/
theorem log_arrhenius_eq {A : ℝ} (hA : 0 < A) (Ea t : ℝ) :
    log (arrhenius A Ea R t) = reciprocalLaw 0 (log A) (Ea / R) t := by
  rw [log_arrhenius hA, reciprocalLaw, div_div]
  ring

private theorem abs_sub_mul_le {e S a : ℝ} (hR : 0 < R) :
    |e - (a + S / R)| ≤ B ↔ |R * (e - a) - S| ≤ R * B := by
  have : R * (e - a) - S = R * (e - (a + S / R)) := by field_simp; ring
  rw [this, abs_mul, abs_of_pos hR, mul_le_mul_iff_right₀ hR]

/-- An error of `S` is `R` times an error of the intercept of the reciprocal law. -/
theorem mul_mem_eyringError_iff (hk : 0 < kB) (hh : 0 < h) (hR : 0 < R) (hx : ∀ i, δ < x i) :
    R * B ∈ eyringError kB h R δ ε Hs x ↔ B ∈ settingError 1 δ ε {b | R * b ∈ Hs} x := by
  have hpos : ∀ {i t}, |t - x i| ≤ δ → 0 < t := fun {i t} ht => by
    linarith [(abs_le.1 ht).1, hx i]
  constructor
  · rintro ⟨est, hest⟩
    refine ⟨fun z => log (kB / h) + est z / R, fun θ z hz => ?_⟩
    choose t ht hr using hz.2
    have := hest (R * (θ.1 - log (kB / h))) (R * θ.2) hz.1 t ht z fun i => by
      rw [log_gibbsRate_eq hk hh hR (hpos (ht i)), mul_div_cancel_left₀ _ hR.ne',
        mul_div_cancel_left₀ _ hR.ne', add_sub_cancel]
      exact hr i
    have e : log (kB / h) + est z / R - θ.1 = (est z - R * (θ.1 - log (kB / h))) / R := by
      field_simp; ring
    rw [e, abs_div, abs_of_pos hR, div_le_iff₀ hR]
    linarith
  · rintro ⟨est, hest⟩
    refine ⟨fun z => R * (est z - log (kB / h)), fun S H hH t ht z hz => ?_⟩
    have := hest (log (kB / h) + S / R, H / R) z ⟨by simpa [mul_div_cancel₀ _ hR.ne'] using hH,
      fun i => ⟨t i, ht i, by rw [← log_gibbsRate_eq hk hh hR (hpos (ht i))]; exact hz i⟩⟩
    exact (abs_sub_mul_le hR).1 this

/-- An error of `log A` is an error of the intercept of the reciprocal law with power zero. -/
theorem arrheniusError_eq (hR : 0 < R) :
    arrheniusError R δ ε Es x = settingError 0 δ ε {b | R * b ∈ Es} x := by
  ext B
  constructor
  · rintro ⟨est, hest⟩
    refine ⟨est, fun θ z hz => ?_⟩
    choose t ht hr using hz.2
    have := hest (exp θ.1) (exp_pos _) (R * θ.2) hz.1 t ht z fun i => by
      rw [log_arrhenius_eq (exp_pos _), log_exp, mul_div_cancel_left₀ _ hR.ne']
      exact hr i
    rwa [log_exp] at this
  · rintro ⟨est, hest⟩
    exact ⟨est, fun A hA Ea hE t ht z hz => hest (log A, Ea / R) z
      ⟨by simpa [mul_div_cancel₀ _ hR.ne'] using hE,
        fun i => ⟨t i, ht i, by rw [← log_arrhenius_eq hA]; exact hz i⟩⟩⟩

/-- As `mul_mem_eyringError_iff`, for a shared offset. -/
theorem mul_mem_eyringOffsetError_iff (hk : 0 < kB) (hh : 0 < h) (hR : 0 < R)
    (hx : ∀ i, δ < x i) : R * B ∈ eyringOffsetError kB h R δ ε x ↔ B ∈ offsetError 1 δ ε x := by
  have hpos : ∀ {i c}, |c| ≤ δ → 0 < x i + c := fun {i c} hc => by
    linarith [(abs_le.1 hc).1, hx i]
  constructor
  · rintro ⟨est, hest⟩
    refine ⟨fun z => log (kB / h) + est z / R, fun θ z ⟨hb, c, hc, hr⟩ => ?_⟩
    have := hest (R * (θ.1 - log (kB / h))) (R * θ.2) c (mul_nonneg hR.le hb) hc z fun i => by
      rw [log_gibbsRate_eq hk hh hR (hpos hc), mul_div_cancel_left₀ _ hR.ne',
        mul_div_cancel_left₀ _ hR.ne', add_sub_cancel]
      exact hr i
    have e : log (kB / h) + est z / R - θ.1 = (est z - R * (θ.1 - log (kB / h))) / R := by
      field_simp; ring
    rw [e, abs_div, abs_of_pos hR, div_le_iff₀ hR]
    linarith
  · rintro ⟨est, hest⟩
    refine ⟨fun z => R * (est z - log (kB / h)), fun S H c hH hc z hz => ?_⟩
    have := hest (log (kB / h) + S / R, H / R) z ⟨div_nonneg hH hR.le, c, hc, fun i => by
      rw [← log_gibbsRate_eq hk hh hR (hpos hc)]; exact hz i⟩
    exact (abs_sub_mul_le hR).1 this

/-- As `arrheniusError_eq`, for a shared offset. -/
theorem arrheniusOffsetError_eq (hR : 0 < R) :
    arrheniusOffsetError R δ ε x = offsetError 0 δ ε x := by
  ext B
  constructor
  · rintro ⟨est, hest⟩
    refine ⟨est, fun θ z ⟨hb, c, hc, hr⟩ => ?_⟩
    have := hest (exp θ.1) (R * θ.2) c (exp_pos _) (mul_nonneg hR.le hb) hc z fun i => by
      rw [log_arrhenius_eq (exp_pos _), log_exp, mul_div_cancel_left₀ _ hR.ne']
      exact hr i
    rwa [log_exp] at this
  · rintro ⟨est, hest⟩
    exact ⟨est, fun A Ea c hA hE hc z hz => hest (log A, Ea / R) z
      ⟨div_nonneg hE hR.le, c, hc, fun i => by rw [← log_arrhenius_eq hA]; exact hz i⟩⟩

private theorem setOf_mul_mem_Icc (hR : 0 < R) :
    {b | R * b ∈ Set.Icc E₀ E₁} = Set.Icc (E₀ / R) (E₁ / R) := by
  ext b
  simp [Set.mem_Icc, div_le_iff₀ hR, le_div_iff₀ hR, mul_comm]

private theorem setOf_mul_mem_Ici (hR : 0 < R) : {b | R * b ∈ Set.Ici 0} = Set.Ici 0 := by
  ext b
  simp [mul_nonneg_iff_of_pos_left hR]

/-- Least errors over designs scale with the target. -/
private theorem isLeast_design_mul {F G : ∀ m : ℕ, (Fin m → ℝ) → Set ℝ} (hR : 0 < R)
    (hδT : δ < T₁) (hFG : ∀ m x C, (∀ i, δ < x i) → (R * C ∈ F m x ↔ C ∈ G m x))
    (hG : IsLeast {C | ∃ (m : ℕ) (x : Fin m → ℝ), (∀ i, x i ∈ Set.Icc T₁ T₂) ∧ C ∈ G m x} B) :
    IsLeast {C | ∃ (m : ℕ) (x : Fin m → ℝ), (∀ i, x i ∈ Set.Icc T₁ T₂) ∧ C ∈ F m x} (R * B) := by
  obtain ⟨⟨m, x, hx, hB⟩, hle⟩ := hG
  refine ⟨⟨m, x, hx, (hFG m x B fun i => hδT.trans_le (hx i).1).2 hB⟩, ?_⟩
  rintro C ⟨m, x, hx, hC⟩
  rw [← mul_div_cancel₀ C hR.ne'] at hC ⊢
  exact mul_le_mul_of_nonneg_left
    (hle ⟨m, x, hx, (hFG m x _ fun i => hδT.trans_le (hx i).1).1 hC⟩) hR.le

/-- **Exact temperatures.** An instance of `BoundedErrorRecovery.isLeast_boxDesignError`: with
exact temperatures in `[T₁, T₂]` and any `H ≥ 0`, the least worst-case error of the activation
entropy over all finite designs and all estimators is `R * (ε * ((T₂ + T₁) / (T₂ - T₁)))`. -/
theorem isLeast_eyringExactError (hk : 0 < kB) (hh : 0 < h) (hR : 0 < R) (hε : 0 ≤ ε)
    (hT₁ : 0 < T₁) (hT : T₁ < T₂) :
    IsLeast {B | ∃ (m : ℕ) (x : Fin m → ℝ), (∀ i, x i ∈ Set.Icc T₁ T₂) ∧
      B ∈ eyringError kB h R 0 ε (Set.Ici 0) x} (R * (ε * ((T₂ + T₁) / (T₂ - T₁)))) :=
  isLeast_design_mul (F := fun _ x => eyringError kB h R 0 ε (Set.Ici 0) x) hR hT₁
    (fun m x C hx => by
      have := mul_mem_eyringError_iff (B := C) (ε := ε) (Hs := Set.Ici 0) hk hh hR hx
      rwa [setOf_mul_mem_Ici hR] at this) (isLeast_exactDesignError hε hT₁ hT)

/-- **Nothing is guaranteed without a bound on the enthalpy.** If every temperature has its own
error and the activation enthalpy has no upper bound, no finite set of runs and no estimator
guarantee any finite error for the activation entropy, even with exact rate constants. -/
theorem eyringError_eq_empty [Finite ι] (hk : 0 < kB) (hh : 0 < h) (hR : 0 < R) (hδ : 0 < δ)
    (hε : 0 ≤ ε) (hx : ∀ i, δ < x i) : eyringError kB h R δ ε (Set.Ici 0) x = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun B hB => ?_
  rw [← mul_div_cancel₀ B hR.ne', mul_mem_eyringError_iff hk hh hR hx, setOf_mul_mem_Ici hR,
    settingError_eq_empty zero_le_one hδ hε (fun _ => id) (not_bddAbove_Ici 0) hx] at hB
  exact hB

/-- **The best two temperatures for the activation entropy.** With the enthalpy in `[H₀, H₁]` and
independent temperature errors up to `δ`, the runs at `T₁` and `T₂` attain the exact least
worst-case error over all finite designs in the window, provided
`(T₂ - T₁) ^ 2 ≤ 2 * T₁ ^ 2 + 2 * δ ^ 2`. -/
theorem isLeast_eyringError_ends (hk : 0 < kB) (hh : 0 < h) (hR : 0 < R) (hδ : 0 < δ)
    (hε : 0 ≤ ε) (hT₁ : δ < T₁) (hT : T₁ ≤ T₂) (hw : (T₂ - T₁) ^ 2 ≤ 2 * T₁ ^ 2 + 2 * δ ^ 2)
    (hH₀ : 0 ≤ H₀) (hH : H₀ ≤ H₁) :
    R * hotRadius 1 δ ε (H₁ / R) T₂ (max (H₀ / R) (coldFloor 1 δ ε (H₁ / R) T₂ T₁)) ∈
        eyringError kB h R δ ε (Set.Icc H₀ H₁) ![T₁, T₂] ∧
      IsLeast {B | ∃ (m : ℕ) (x : Fin m → ℝ), (∀ i, x i ∈ Set.Icc T₁ T₂) ∧
          B ∈ eyringError kB h R δ ε (Set.Icc H₀ H₁) x}
        (R * hotRadius 1 δ ε (H₁ / R) T₂
          (max (H₀ / R) (coldFloor 1 δ ε (H₁ / R) T₂ T₁))) := by
  have key := isLeast_settingDesignError_ends zero_le_one hδ hε hT₁ hT hw (div_nonneg hH₀ hR.le)
    ((div_le_div_iff_of_pos_right hR).2 hH)
  refine ⟨?_, isLeast_design_mul (F := fun _ x => eyringError kB h R δ ε (Set.Icc H₀ H₁) x) hR hT₁
    (fun m x C hx => ?_) key.2⟩
  · rw [mul_mem_eyringError_iff hk hh hR (by simp [Fin.forall_fin_two, hT₁, hT₁.trans_le hT]),
      setOf_mul_mem_Icc hR]
    exact key.1
  · rw [mul_mem_eyringError_iff hk hh hR hx, setOf_mul_mem_Icc hR]

/-- **The window condition is sharp.** The two end temperatures are best for the activation entropy
for every upper bound `H₁` on the enthalpy exactly when
`(T₂ - T₁) ^ 2 ≤ 2 * T₁ ^ 2 + 2 * δ ^ 2`. On a wider window an added interior temperature does
better once `H₁` is large. -/
theorem eyring_ends_best_iff (hk : 0 < kB) (hh : 0 < h) (hR : 0 < R) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hT₁ : δ < T₁) (hT : T₁ < T₂) (hH₀ : 0 ≤ H₀) :
    (∀ H₁, H₀ ≤ H₁ → ∃ B ∈ eyringError kB h R δ ε (Set.Icc H₀ H₁) ![T₁, T₂],
      IsLeast {B | ∃ (m : ℕ) (x : Fin m → ℝ), (∀ i, x i ∈ Set.Icc T₁ T₂) ∧
          B ∈ eyringError kB h R δ ε (Set.Icc H₀ H₁) x} B) ↔
      (T₂ - T₁) ^ 2 ≤ 2 * T₁ ^ 2 + 2 * δ ^ 2 := by
  refine ⟨fun H => ?_, fun hw H₁ hH =>
    ⟨_, isLeast_eyringError_ends hk hh hR hδ hε hT₁ hT.le hw hH₀ hH⟩⟩
  have hR' : ∀ β, H₀ / R ≤ β ↔ H₀ ≤ R * β := fun β => by rw [div_le_iff₀ hR, mul_comm]
  have hset : ∀ β, {b | R * b ∈ Set.Icc H₀ (R * β)} = Set.Icc (H₀ / R) β := fun β => by
    rw [setOf_mul_mem_Icc hR, mul_div_cancel_left₀ _ hR.ne']
  rw [← extremes_best_iff zero_le_one hδ hε hT₁ hT (div_nonneg hH₀ hR.le)]
  intro β hβ
  obtain ⟨B, hB, -, hle⟩ := H (R * β) ((hR' β).1 hβ)
  have hends : ∀ i, δ < (![T₁, T₂] : Fin 2 → ℝ) i := by
    simp [Fin.forall_fin_two, hT₁, hT₁.trans hT]
  rw [← mul_div_cancel₀ B hR.ne', mul_mem_eyringError_iff hk hh hR hends, hset] at hB
  refine ⟨B / R, hB, ⟨2, _, by simp [Fin.forall_fin_two, hT.le], hB⟩, ?_⟩
  rintro C ⟨m, x, hx, hC⟩
  rw [div_le_iff₀ hR, mul_comm]
  refine hle ⟨m, x, hx, ?_⟩
  rw [mul_mem_eyringError_iff hk hh hR fun i => hT₁.trans_le (hx i).1, hset]
  exact hC

/-- **The best two temperatures for the Arrhenius prefactor**, with the activation energy in
`[E₀, E₁]` and the same window condition. -/
theorem isLeast_arrheniusError_ends (hR : 0 < R) (hδ : 0 < δ) (hε : 0 ≤ ε) (hT₁ : δ < T₁)
    (hT : T₁ ≤ T₂) (hw : (T₂ - T₁) ^ 2 ≤ 2 * T₁ ^ 2 + 2 * δ ^ 2) (hE₀ : 0 ≤ E₀) (hE : E₀ ≤ E₁) :
    hotRadius 0 δ ε (E₁ / R) T₂ (max (E₀ / R) (coldFloor 0 δ ε (E₁ / R) T₂ T₁)) ∈
        arrheniusError R δ ε (Set.Icc E₀ E₁) ![T₁, T₂] ∧
      IsLeast {B | ∃ (m : ℕ) (x : Fin m → ℝ), (∀ i, x i ∈ Set.Icc T₁ T₂) ∧
          B ∈ arrheniusError R δ ε (Set.Icc E₀ E₁) x}
        (hotRadius 0 δ ε (E₁ / R) T₂ (max (E₀ / R) (coldFloor 0 δ ε (E₁ / R) T₂ T₁))) := by
  simp only [arrheniusError_eq hR, setOf_mul_mem_Icc hR]
  exact isLeast_settingDesignError_ends le_rfl hδ hε hT₁ hT hw (div_nonneg hE₀ hR.le)
    ((div_le_div_iff_of_pos_right hR).2 hE)

/-- **A shared thermometer offset defeats two temperatures.** With all runs at two nominal
temperatures and one unknown offset common to all, no estimator guarantees any finite error for the
activation entropy, even with exact rate constants. -/
theorem eyringOffsetError_eq_empty (hk : 0 < kB) (hh : 0 < h) (hR : 0 < R) (hδ : 0 < δ)
    (hε : 0 ≤ ε) (hT₁ : δ < T₁) (hT : T₁ < T₂) (hx : ∀ i, x i = T₁ ∨ x i = T₂) :
    eyringOffsetError kB h R δ ε x = ∅ := by
  have hx' : ∀ i, δ < x i := fun i => by rcases hx i with h | h <;> linarith
  refine Set.eq_empty_iff_forall_notMem.2 fun B hB => ?_
  rw [← mul_div_cancel₀ B hR.ne', mul_mem_eyringOffsetError_iff hk hh hR hx',
    offsetError_eq_empty zero_le_one hδ hε hT₁ hT hx] at hB
  exact hB

/-- **Three temperatures defeat a shared offset.** With one unknown offset common to all runs and no
upper bound on the enthalpy, the ends of the window and `middleSetting` attain the exact least error
of the activation entropy over all finite designs and all estimators. The reading error must be at
least of second order in `δ / T₁`. -/
theorem isLeast_eyringOffsetError (hk : 0 < kB) (hh : 0 < h) (hR : 0 < R) (hδ : 0 < δ)
    (hε : 0 ≤ ε) (hT₁ : δ < T₁) (hT : T₁ < T₂) (hthr : δ ^ 2 ≤ 2 * ε * (T₁ * (T₁ - δ))) :
    R * offsetRadius δ ε T₁ T₂ ∈
        eyringOffsetError kB h R δ ε ![T₁, middleSetting δ T₁ T₂, T₂] ∧
      IsLeast {B | ∃ (m : ℕ) (x : Fin m → ℝ), (∀ i, x i ∈ Set.Icc T₁ T₂) ∧
        B ∈ eyringOffsetError kB h R δ ε x} (R * offsetRadius δ ε T₁ T₂) := by
  have key := isLeast_offsetDesignError zero_le_one hδ hε hT₁ hT (by rwa [one_mul])
  refine ⟨(mul_mem_eyringOffsetError_iff hk hh hR ?_).2 key.1, isLeast_design_mul
    (F := fun _ x => eyringOffsetError kB h R δ ε x) hR hT₁
    (fun m x C hx => mul_mem_eyringOffsetError_iff hk hh hR hx) key.2⟩
  have := (middleSetting_mem hδ.le hT₁ hT).1
  simp [Fin.forall_fin_succ, hT₁, hT₁.trans hT, hT₁.trans this]

/-- **Three temperatures defeat a shared offset, Arrhenius prefactor.** Here every reading error
`ε ≥ 0` is allowed. -/
theorem isLeast_arrheniusOffsetError (hR : 0 < R) (hδ : 0 < δ) (hε : 0 ≤ ε) (hT₁ : δ < T₁)
    (hT : T₁ < T₂) :
    offsetRadius δ ε T₁ T₂ ∈ arrheniusOffsetError R δ ε ![T₁, middleSetting δ T₁ T₂, T₂] ∧
      IsLeast {B | ∃ (m : ℕ) (x : Fin m → ℝ), (∀ i, x i ∈ Set.Icc T₁ T₂) ∧
        B ∈ arrheniusOffsetError R δ ε x} (offsetRadius δ ε T₁ T₂) := by
  simp only [arrheniusOffsetError_eq hR]
  refine isLeast_offsetDesignError le_rfl hδ hε hT₁ hT ?_
  rw [zero_mul]
  exact mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))

end

end FormalChem.Kinetics.ActivationTemperatureError
