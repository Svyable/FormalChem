module

public import FormalChem.ChemicalEngineering.FilmThicknessDesign
public import FormalChem.Foundations.UncertainSettingRecovery

/-!
# Interfacial resistance from films whose thicknesses are uncertain

`FilmThicknessDesign` finds the best runs for measuring the interfacial resistance `R` of a steady
gas-liquid interface when the film thicknesses are known exactly. Here the true thicknesses of run
`i` are only known to within relative errors `dG` (gas film) and `dL` (liquid film).

* `filmThicknessError_eq_empty_gas`, `filmThicknessError_eq_empty_liquid`: if nothing is known
  about the diffusivities, an independent error in one film's thickness rules out every finite
  worst-case error for `R`, for every finite set of runs, even with exact resistance readings.
* `filmSharedScaleError_eq`: a relative error shared by all runs, such as a wrong viscosity in a
  film-thickness correlation, costs nothing. `filmSharedOffsetError_eq_empty`: an additive error
  shared by all runs, such as a wrong zero, rules out every finite error.
* `isLeast_filmThicknessError_box`: if the diffusivities are at least `DG₀` and `DL₀`, the least
  worst-case error over all finite designs in the box and all estimators is the smallest of three
  explicit numbers, attained by one run at the thinnest films or by two runs.
* `isLeast_filmThicknessError_scaled`: if these lower bounds are loose enough, scaling both films
  together stays best. `scaled_runs_not_best` shows that it does not always.

## Provenance
The general statements and their classical sources are in
`FormalChem.Foundations.UncertainSettingRecovery`; the film model and its reading law are those of
`FilmTheory`, `FilmInterfacialResistance` and `FilmThicknessDesign`.

## Physical Scope
- Steady one-dimensional film transport, constant diffusivities, linear Henry equilibrium and one
  interfacial resistance `R ≥ 0`, the same in every run.
- Thickness errors are deterministic relative bounds below one, so true thicknesses are positive.
- The error `ε` bounds each overall resistance reading at the true thicknesses.
- Lower bounds use positive pressures, concentrations, fluxes and diffusivities.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.FilmTheory

open FormalChem.Foundations.UncertainSettingRecovery

noncomputable section

variable {ι : Type*} {m ε dG dL DG₀ DL₀ : ℝ} {x : ι → ℝ × ℝ}

/-- `FilmReading m ε DG DL R t z` says that the numbers `z i` can be recorded, with error at most
`ε`, as overall resistances of positive steady states with film thicknesses `t i`. -/
def FilmReading (m ε DG DL R : ℝ) (t : ι → ℝ × ℝ) (z : ι → ℝ) : Prop :=
  ∃ pG cL ci pi N : ι → ℝ, (∀ i, 0 < pG i ∧ 0 < cL i ∧ 0 < ci i ∧ 0 < pi i ∧ 0 < N i) ∧
    (∀ i, ResistiveInterface (DG / (t i).1) (DL / (t i).2) m R (pG i) (cL i) (ci i) (pi i)
      (N i)) ∧ ∀ i, |z i - (pG i - m * cL i) / N i| ≤ ε

/-- For positive films, a record is possible exactly when each entry is within `ε` of the affine
resistance law at the true thicknesses. -/
theorem filmReading_iff (hm : 0 < m) {DG DL R : ℝ} (hG : 0 < DG) (hL : 0 < DL) (hR : 0 ≤ R)
    {t : ι → ℝ × ℝ} (ht : ∀ i, 0 < (t i).1 ∧ 0 < (t i).2) {z : ι → ℝ} :
    FilmReading m ε DG DL R t z ↔
      ∀ i, |z i - (1 / DG * (t i).1 + m / DL * (t i).2 + R)| ≤ ε := by
  constructor
  · rintro ⟨pG, cL, ci, pi, N, hpos, hs, hz⟩ i
    have := hz i
    rwa [(hs i).overall_resistance hG.ne' hL.ne' (ht i).1.ne' (ht i).2.ne' (hpos i).2.2.2.2.ne',
      filmResistanceMap_apply] at this
  · intro h
    have hs : ∀ i, ResistiveInterface (DG / (t i).1) (DL / (t i).2) m R
        (m * (1 + (t i).2 / DL) + R + (t i).1 / DG) 1 (1 + (t i).2 / DL)
        (m * (1 + (t i).2 / DL) + R) 1 := fun i => by
      obtain ⟨h₁, h₂⟩ := ht i
      constructor <;> field_simp <;> ring
    refine ⟨_, _, _, _, _, fun i => ?_, hs, fun i => ?_⟩
    · obtain ⟨h₁, h₂⟩ := ht i
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> positivity
    · rw [(hs i).overall_resistance hG.ne' hL.ne' (ht i).1.ne' (ht i).2.ne' one_ne_zero,
        filmResistanceMap_apply]
      exact h i

/-- The errors that some estimator guarantees for `R` from the nominal thicknesses `x`, when the
true thicknesses are within relative errors `dG` and `dL`, the diffusivities are positive and at
least `DG₀` and `DL₀`, and each overall resistance is read to within `ε`. Taking `DG₀ = 0` or
`DL₀ = 0` means that nothing is known about that diffusivity. -/
def filmThicknessError (m ε dG dL DG₀ DL₀ : ℝ) (x : ι → ℝ × ℝ) : Set ℝ :=
  {B | ∃ est : (ι → ℝ) → ℝ, ∀ DG DL R : ℝ, 0 < DG → 0 < DL → DG₀ ≤ DG → DL₀ ≤ DL → 0 ≤ R →
    ∀ t : ι → ℝ × ℝ,
      (∀ i, |(t i).1 - (x i).1| ≤ dG * (x i).1 ∧ |(t i).2 - (x i).2| ≤ dL * (x i).2) →
      ∀ z, FilmReading m ε DG DL R t z → |est z - R| ≤ B}

/-- Slopes and offset of physical films with the given lower bounds on the diffusivities. -/
def filmSlopes (m DG₀ DL₀ : ℝ) : Set ((Fin 2 → ℝ) × ℝ) :=
  {θ | (0 < θ.1 0 ∧ θ.1 0 * DG₀ ≤ 1) ∧ (0 < θ.1 1 ∧ θ.1 1 * DL₀ ≤ m) ∧ 0 ≤ θ.2}

/-- The chemical problem is exactly the general problem of recovering an offset from uncertain
settings, with the two film thicknesses as coordinates. -/
theorem filmThicknessError_eq (hm : 0 < m) (hG : dG < 1) (hL : dL < 1)
    (hx : ∀ i, 0 < (x i).1 ∧ 0 < (x i).2) :
    filmThicknessError m ε dG dL DG₀ DL₀ x =
      uncertainError (fun i => ![(x i).1, (x i).2]) (filmSlopes m DG₀ DL₀) ![dG, dL] ε := by
  have hpos : ∀ {d u v : ℝ}, d < 1 → 0 < u → |v - u| ≤ d * u → 0 < v := fun hd hu h => by
    nlinarith [(abs_le.1 h).1]
  ext B
  refine exists_congr fun est => ⟨?_, ?_⟩
  · rintro h ⟨a, R⟩ ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, hR⟩ t ht z hz
    simp only at ha ha' hb hb' hR hz ⊢
    have ht' : ∀ i, |t i 0 - (x i).1| ≤ dG * (x i).1 ∧ |t i 1 - (x i).2| ≤ dL * (x i).2 :=
      fun i => ⟨by simpa using ht i 0, by simpa using ht i 1⟩
    refine h (1 / a 0) (m / a 1) R (by positivity) (by positivity)
      ((le_div_iff₀ ha).2 (by linarith)) ((le_div_iff₀ hb).2 (by linarith)) hR
      (fun i => (t i 0, t i 1)) ht' z ?_
    rw [filmReading_iff hm (by positivity) (by positivity) hR fun i =>
      ⟨hpos hG (hx i).1 (ht' i).1, hpos hL (hx i).2 (ht' i).2⟩]
    intro i
    simpa [Fin.sum_univ_two, div_div_cancel₀ hm.ne'] using hz i
  · intro h DG DL R hDG hDL hDG₀ hDL₀ hR t ht z hz
    rw [filmReading_iff hm hDG hDL hR fun i =>
      ⟨hpos hG (hx i).1 (ht i).1, hpos hL (hx i).2 (ht i).2⟩] at hz
    refine h (![1 / DG, m / DL], R) ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hR⟩ (fun i => ![(t i).1, (t i).2])
      (fun i => ?_) z fun i => ?_
    · simpa using hDG
    · simpa using (inv_mul_le_iff₀ hDG).2 (by simpa using hDG₀)
    · simpa using div_pos hm hDL
    · simpa [div_mul_eq_mul_div] using (div_le_iff₀ hDL).2 (mul_le_mul_of_nonneg_left hDL₀ hm.le)
    · simpa [Fin.forall_fin_two] using ht i
    · simpa [Fin.sum_univ_two] using hz i

/-- **Nothing is guaranteed without a diffusivity bound, gas film.** If the gas diffusivity is
unknown and gas-film thicknesses have independent relative errors, no finite set of runs and no
estimator guarantee any finite error for `R`, even with exact readings and exact liquid films. -/
theorem filmThicknessError_eq_empty_gas [Finite ι] (hm : 0 < m) (hε : 0 ≤ ε) (hG : 0 < dG)
    (hG₁ : dG < 1) (hL : 0 ≤ dL) (hL₁ : dL < 1) (hx : ∀ i, 0 < (x i).1 ∧ 0 < (x i).2) :
    filmThicknessError m ε dG dL 0 DL₀ x = ∅ := by
  rw [filmThicknessError_eq hm hG₁ hL₁ hx]
  have hb : 0 < m / (|DL₀| + 1) := by positivity
  refine uncertainError_eq_empty (j₀ := 0) (b := fun _ => m / (|DL₀| + 1))
    (fun i j => by fin_cases j <;> simp [(hx i).1.le, (hx i).2.le]) (fun i => (hx i).1)
    (fun j => by fin_cases j <;> simp [hG.le, hL]) hG hε fun a R ha hR =>
    ⟨⟨by simpa using ha, by simp⟩, ⟨by simpa using hb, ?_⟩, hR⟩
  have : DL₀ ≤ |DL₀| + 1 := by linarith [le_abs_self DL₀]
  simpa [div_mul_eq_mul_div] using
    (div_le_iff₀ (by positivity : 0 < |DL₀| + 1)).2 (mul_le_mul_of_nonneg_left this hm.le)

/-- **Nothing is guaranteed without a diffusivity bound, liquid film.** -/
theorem filmThicknessError_eq_empty_liquid [Finite ι] (hm : 0 < m) (hε : 0 ≤ ε) (hG : 0 ≤ dG)
    (hG₁ : dG < 1) (hL : 0 < dL) (hL₁ : dL < 1) (hx : ∀ i, 0 < (x i).1 ∧ 0 < (x i).2) :
    filmThicknessError m ε dG dL DG₀ 0 x = ∅ := by
  rw [filmThicknessError_eq hm hG₁ hL₁ hx]
  have hb : 0 < 1 / (|DG₀| + 1) := by positivity
  refine uncertainError_eq_empty (j₀ := 1) (b := fun _ => 1 / (|DG₀| + 1))
    (fun i j => by fin_cases j <;> simp [(hx i).1.le, (hx i).2.le]) (fun i => (hx i).2)
    (fun j => by fin_cases j <;> simp [hG, hL.le]) hL hε fun a R ha hR =>
    ⟨⟨by simpa using hb, ?_⟩, ⟨by simpa using ha, by simpa using hm.le⟩, hR⟩
  have : DG₀ ≤ |DG₀| + 1 := by linarith [le_abs_self DG₀]
  simpa [div_eq_inv_mul] using
    (inv_mul_le_iff₀ (by positivity : 0 < |DG₀| + 1)).2 (by simpa using this)

/-- Guaranteed errors when all runs share one unknown relative thickness error per film. -/
def filmSharedScaleError (m ε dG dL : ℝ) {n : ℕ} (x : Fin n → ℝ × ℝ) : Set ℝ :=
  {B | ∃ est : (Fin n → ℝ) → ℝ, ∀ DG DL R : ℝ, 0 < DG → 0 < DL → 0 ≤ R →
    ∀ u v : ℝ, |u| ≤ dG → |v| ≤ dL → ∀ z,
      FilmReading m ε DG DL R (fun i => ((1 + u) * (x i).1, (1 + v) * (x i).2)) z →
      |est z - R| ≤ B}

/-- **A shared relative error is free.** It rescales the two diffusivities and leaves the
guaranteed errors for `R` exactly as they are with known thicknesses, for every set of runs. -/
theorem filmSharedScaleError_eq (hG : 0 ≤ dG) (hG₁ : dG < 1) (hL : 0 ≤ dL) (hL₁ : dL < 1)
    {n : ℕ} (x : Fin n → ℝ × ℝ) :
    filmSharedScaleError m ε dG dL x = filmDesignError m ε x := by
  ext B
  refine exists_congr fun est => ⟨?_, ?_⟩
  · intro h DG DL R hDG hDL hR pG cL ci pi N hpos hs z hz
    exact h DG DL R hDG hDL hR 0 0 (by simpa using hG) (by simpa using hL) z
      ⟨pG, cL, ci, pi, N, hpos, by simpa using hs, hz⟩
  · rintro h DG DL R hDG hDL hR u v hu hv z ⟨pG, cL, ci, pi, N, hpos, hs, hz⟩
    have hu' : 0 < 1 + u := by linarith [(abs_le.1 hu).1]
    have hv' : 0 < 1 + v := by linarith [(abs_le.1 hv).1]
    exact h (DG / (1 + u)) (DL / (1 + v)) R (div_pos hDG hu') (div_pos hDL hv') hR pG cL ci pi N
      hpos (fun i => by simpa only [div_div] using hs i) z hz

/-- With a shared relative error, scaling both films together keeps the least worst-case error
`ε * ((k + 1) / (k - 1))`, `k = min r s`, that it has for exact thicknesses. -/
theorem isLeast_filmSharedScaleError_box (hm : 0 < m) (hε : 0 ≤ ε) (hG : 0 ≤ dG) (hG₁ : dG < 1)
    (hL : 0 ≤ dL) (hL₁ : dL < 1) {p q r s : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 1 < r)
    (hs : 1 < s) :
    IsLeast {B | ∃ (n : ℕ) (x : Fin n → ℝ × ℝ),
        (∀ i, x i ∈ Set.Icc p (r * p) ×ˢ Set.Icc q (s * q)) ∧
          B ∈ filmSharedScaleError m ε dG dL x}
      (ε * ((min r s + 1) / (min r s - 1))) := by
  simp only [filmSharedScaleError_eq hG hG₁ hL hL₁]
  exact isLeast_filmDesignError_box hm hε hp hq hr hs

/-- Guaranteed errors when all gas films share one unknown additive thickness error, at most `δ`. -/
def filmSharedOffsetError (m ε δ : ℝ) (x : ι → ℝ × ℝ) : Set ℝ :=
  {B | ∃ est : (ι → ℝ) → ℝ, ∀ DG DL R : ℝ, 0 < DG → 0 < DL → 0 ≤ R →
    ∀ c : ℝ, |c| ≤ δ → ∀ z,
      FilmReading m ε DG DL R (fun i => ((x i).1 + c, (x i).2)) z → |est z - R| ≤ B}

/-- **A shared zero error is fatal.** One unknown additive error in the gas-film thickness, the
same in every run and smaller than every film, rules out every finite worst-case error for `R`,
for any number of runs. -/
theorem filmSharedOffsetError_eq_empty (hm : 0 < m) (hε : 0 ≤ ε) {δ : ℝ} (hδ : 0 < δ)
    (hx : ∀ i, δ < (x i).1 ∧ 0 < (x i).2) : filmSharedOffsetError m ε δ x = ∅ := by
  have key := sharedOffsetError_eq_empty (x := fun i => ![(x i).1, (x i).2])
    (K := filmSlopes m 0 0) (j₀ := 0) (b := fun _ => 1) (δ := ![δ, 0]) (ε := ε)
    (fun j => by fin_cases j <;> simp [hδ.le]) hδ hε fun a R ha hR =>
      ⟨⟨by simpa using ha, by simp⟩, ⟨by simp, by simpa using hm.le⟩, hR⟩
  refine Set.subset_empty_iff.1 (key ▸ ?_)
  rintro B ⟨est, h⟩
  refine ⟨est, ?_⟩
  rintro ⟨a, R⟩ ⟨⟨ha, -⟩, ⟨hb, -⟩, hR⟩ c hc z hz
  simp only at ha hb hR hz ⊢
  have hc₀ : |c 0| ≤ δ := by simpa using hc 0
  have hc₁ : c 1 = 0 := by simpa using hc 1
  refine h (1 / a 0) (m / a 1) R (by positivity) (by positivity) hR (c 0) hc₀ z ?_
  refine (filmReading_iff (DG := 1 / a 0) (DL := m / a 1)
    (t := fun i => ((x i).1 + c 0, (x i).2)) hm (by positivity) (by positivity) hR fun i =>
    ⟨by linarith [(abs_le.1 hc₀).1, (hx i).1], (hx i).2⟩).2 fun i => ?_
  simpa [Fin.sum_univ_two, hc₁, div_div_cancel₀ hm.ne'] using hz i

/-- The error guaranteed by weights `μ + 1` and `-μ` on two runs. Here `a = p / DG₀` and
`b = m * q / DL₀` are the largest possible resistances of the thinnest gas and liquid films, and
`r` and `s` are the thickness ranges. -/
def filmCappedError (δ ε a b r s μ : ℝ) : ℝ :=
  ε * (2 * μ + 1) +
    a * max (2 * δ * (μ + 1) / (1 + δ)) (((1 + δ) * (μ + 1) - (1 - δ) * r * μ) / 2) +
    b * max (2 * δ * (μ + 1) / (1 + δ)) (((1 + δ) * (μ + 1) - (1 - δ) * s * μ) / 2)

/-- Errors guaranteed by some finite set of runs with nominal thicknesses `x ∈ [p, r * p]` and
`y ∈ [q, s * q]`, independent relative thickness errors up to `δ`, and diffusivities at least
`DG₀` and `DL₀`. -/
def filmBoxError (m ε δ DG₀ DL₀ p q r s : ℝ) : Set ℝ :=
  {B | ∃ (n : ℕ) (x : Fin n → ℝ × ℝ),
    (∀ i, x i ∈ Set.Icc p (r * p) ×ˢ Set.Icc q (s * q)) ∧
      B ∈ filmThicknessError m ε δ δ DG₀ DL₀ x}

/-- Positive lower bounds on the diffusivities are caps on the two slopes. -/
theorem filmSlopes_eq (hG : 0 < DG₀) (hL : 0 < DL₀) :
    filmSlopes m DG₀ DL₀ = cappedSet ![1 / DG₀, m / DL₀] := by
  ext ⟨a, R⟩
  simp [filmSlopes, cappedSet, Fin.forall_fin_two, le_div_iff₀ hL, ← le_div_iff₀ hG, and_assoc]

theorem filmBoxError_eq (hm : 0 < m) {δ p q r s : ℝ} (hδ₁ : δ < 1) (hG : 0 < DG₀) (hL : 0 < DL₀)
    (hp : 0 < p) (hq : 0 < q) :
    filmBoxError m ε δ DG₀ DL₀ p q r s =
      cappedDesignError ![1 / DG₀, m / DL₀] ![p, q] ![r, s] δ ε := by
  have hK := filmSlopes_eq (m := m) hG hL
  have hd : (![δ, δ] : Fin 2 → ℝ) = fun _ => δ := by ext j; fin_cases j <;> rfl
  ext B
  constructor
  · rintro ⟨n, x, hx, hB⟩
    refine ⟨n, fun i => ![(x i).1, (x i).2], fun i j => ?_, ?_⟩
    · obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hx i
      fin_cases j
      · exact ⟨h₁, h₂⟩
      · exact ⟨h₃, h₄⟩
    · rwa [filmThicknessError_eq hm hδ₁ hδ₁ fun i =>
        ⟨hp.trans_le (hx i).1.1, hq.trans_le (hx i).2.1⟩, hK, hd] at hB
  · rintro ⟨n, x, hx, hB⟩
    have h₀ : ∀ i, p ≤ x i 0 ∧ x i 0 ≤ r * p := fun i => by simpa using hx i 0
    have h₁ : ∀ i, q ≤ x i 1 ∧ x i 1 ≤ s * q := fun i => by simpa using hx i 1
    refine ⟨n, fun i => (x i 0, x i 1), fun i => ⟨h₀ i, h₁ i⟩, ?_⟩
    rw [filmThicknessError_eq hm hδ₁ hδ₁ fun i =>
      ⟨hp.trans_le (h₀ i).1, hq.trans_le (h₁ i).1⟩, hK, hd]
    have hxe : (fun i => ![x i 0, x i 1]) = x := by
      ext i j
      fin_cases j <;> rfl
    exact hxe ▸ hB

theorem cappedError_film {δ p q r s μ : ℝ} :
    cappedError ![1 / DG₀, m / DL₀] ![p, q] ![r, s] δ ε μ =
      filmCappedError δ ε (p / DG₀) (m * q / DL₀) r s μ := by
  simp only [cappedError, filmCappedError, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- **Exact least error for the interfacial resistance.** With thickness errors up to `δ` in both
films, reading errors up to `ε` and diffusivities at least `DG₀` and `DL₀`, the least worst-case
error for `R` over all finite sets of runs in the box and all estimators is the smallest value of
`filmCappedError` at `0` and at the multipliers of the two ranges. -/
theorem isLeast_filmThicknessError_box (hm : 0 < m) (hε : 0 ≤ ε) {δ p q r s : ℝ} (hδ : 0 ≤ δ)
    (hδ₁ : δ < 1) (hG : 0 < DG₀) (hL : 0 < DL₀) (hp : 0 < p) (hq : 0 < q) (hr : 1 < r)
    (hs : 1 < s) :
    IsLeast (filmBoxError m ε δ DG₀ DL₀ p q r s)
      (min (filmCappedError δ ε (p / DG₀) (m * q / DL₀) r s 0)
        (min (filmCappedError δ ε (p / DG₀) (m * q / DL₀) r s (rangeMultiplier δ r))
          (filmCappedError δ ε (p / DG₀) (m * q / DL₀) r s (rangeMultiplier δ s)))) := by
  obtain ⟨μ, hμ, hleast, hmin⟩ := exists_isLeast_cappedDesignError (A := ![1 / DG₀, m / DL₀])
    (p := ![p, q]) (r := ![r, s]) (δ := δ) (ε := ε)
    (by simp [Fin.forall_fin_two, hG, div_pos hm hL]) (by simp [Fin.forall_fin_two, hp, hq])
    (by simp [Fin.forall_fin_two, hr, hs]) hδ hδ₁ hε
  simp only [cappedError_film] at hleast hmin
  rw [filmBoxError_eq hm hδ₁ hG hL hp hq]
  convert hleast using 1
  refine le_antisymm ?_ (le_min (hmin 0 le_rfl) (le_min (hmin _ (rangeMultiplier_pos hδ hδ₁ hr).le)
    (hmin _ (rangeMultiplier_pos hδ hδ₁ hs).le)))
  rcases hμ with rfl | ⟨j, rfl⟩
  · exact min_le_left _ _
  · fin_cases j
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)

/-- **Scaling both films together stays best when the diffusivity bounds are loose.** Let the gas
film have the smaller range `r ≤ s`, and let `a = p / DG₀` and `b = m * q / DL₀` be the largest
resistances of the thinnest films. If `4 * ε + 4 * δ * b / (1 + δ) ≤ ((1 - δ) * r - (1 + δ)) * a`,
the runs `(p, q)` and `(r * p, r * q)` attain the least error over all designs in the box. The
first term is the reading error and the second is the price of the thickness errors. -/
theorem isLeast_filmThicknessError_scaled (hm : 0 < m) (hε : 0 ≤ ε) {δ p q r s : ℝ} (hδ : 0 ≤ δ)
    (hδ₁ : δ < 1) (hG : 0 < DG₀) (hL : 0 < DL₀) (hp : 0 < p) (hq : 0 < q) (hr : 1 < r)
    (hrs : r ≤ s) (hloose : 4 * ε + 4 * δ / (1 + δ) * (m * q / DL₀) ≤
      ((1 - δ) * r - (1 + δ)) * (p / DG₀)) :
    IsLeast (filmBoxError m ε δ DG₀ DL₀ p q r s)
      (ε * ((r * (1 + δ) + (1 - δ)) / (r * (1 + δ) - (1 - δ))) +
        2 * δ * r / (r * (1 + δ) - (1 - δ)) * (p / DG₀ + m * q / DL₀)) ∧
      ε * ((r * (1 + δ) + (1 - δ)) / (r * (1 + δ) - (1 - δ))) +
        2 * δ * r / (r * (1 + δ) - (1 - δ)) * (p / DG₀ + m * q / DL₀) ∈
          filmThicknessError m ε δ δ DG₀ DL₀ ![(p, q), (r * p, r * q)] := by
  have hs : 1 < s := hr.trans_le hrs
  have hW : 0 < r * (1 + δ) - (1 - δ) := by nlinarith
  have ha : 0 < p / DG₀ := div_pos hp hG
  have hb : 0 < m * q / DL₀ := by positivity
  have hμ : rangeMultiplier δ r = (1 - δ) / (r * (1 + δ) - (1 - δ)) := by
    rw [eq_div_iff hW.ne']
    linear_combination rangeMultiplier_mul hδ hδ₁ hr
  -- both maxima are the first term at the multiplier of the smaller range
  have hmax : ∀ k, r ≤ k → max (2 * δ * (rangeMultiplier δ r + 1) / (1 + δ))
      (((1 + δ) * (rangeMultiplier δ r + 1) - (1 - δ) * k * rangeMultiplier δ r) / 2) =
        2 * δ * r / (r * (1 + δ) - (1 - δ)) := by
    intro k hk
    have e₁ : 2 * δ * (rangeMultiplier δ r + 1) / (1 + δ) =
        2 * δ * r / (r * (1 + δ) - (1 - δ)) := by
      rw [hμ]
      field_simp
      ring
    rw [e₁, max_eq_left]
    rw [hμ, div_add_one hW.ne', mul_div_assoc', mul_div_assoc', ← sub_div, div_div,
      div_le_div_iff₀ (by positivity) hW]
    have h₂ : 0 ≤ (1 - δ) * (1 - δ) * (k - r) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    nlinarith [mul_nonneg h₂ hW.le]
  have hval : cappedError ![1 / DG₀, m / DL₀] ![p, q] ![r, s] δ ε (rangeMultiplier δ r) =
      ε * ((r * (1 + δ) + (1 - δ)) / (r * (1 + δ) - (1 - δ))) +
        2 * δ * r / (r * (1 + δ) - (1 - δ)) * (p / DG₀ + m * q / DL₀) := by
    rw [cappedError_film, filmCappedError, hmax r le_rfl, hmax s hrs,
      show 2 * rangeMultiplier δ r + 1 =
        (r * (1 + δ) + (1 - δ)) / (r * (1 + δ) - (1 - δ)) by rw [hμ]; field_simp; ring]
    ring
  have key := isLeast_scaledRuns (A := ![1 / DG₀, m / DL₀]) (p := ![p, q]) (r := ![r, s])
    (δ := δ) (ε := ε) (by simp [Fin.forall_fin_two, hG, div_pos hm hL])
    (by simp [Fin.forall_fin_two, hp, hq]) (by simp [Fin.forall_fin_two, hr, hs]) hδ hδ₁ hε
    (j₀ := 0) (by simp [Fin.forall_fin_two, hrs]) (by
      have e₁ : 1 / DG₀ * p = p / DG₀ := by ring
      have e₂ : m / DL₀ * q = m * q / DL₀ := by ring
      simp only [designSlack, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, lt_irrefl, ite_false, e₁, e₂]
      rcases hrs.lt_or_eq with h | rfl
      · have : (1 + δ) - (1 - δ) ^ 2 / (1 + δ) = 4 * δ / (1 + δ) := by
          field_simp
          ring
        simp only [h, ite_true, one_mul, this]
        linarith
      · have h₃ : 0 ≤ (1 - δ) * r - (1 + δ) := by
          have : 0 ≤ 4 * ε + 4 * δ / (1 + δ) * (m * q / DL₀) := by positivity
          exact nonneg_of_mul_nonneg_left (this.trans hloose) ha
        have h₄ : 0 ≤ 4 * δ / (1 + δ) * (m * q / DL₀) := by positivity
        simp only [lt_irrefl, ite_false]
        nlinarith [mul_nonneg h₃ hb.le])
  simp only [Matrix.cons_val_zero, hval] at key
  refine ⟨by rw [filmBoxError_eq hm hδ₁ hG hL hp hq]; exact key.1, ?_⟩
  have hpos : ∀ i, 0 < ((![(p, q), (r * p, r * q)] : Fin 2 → ℝ × ℝ) i).1 ∧
      0 < ((![(p, q), (r * p, r * q)] : Fin 2 → ℝ × ℝ) i).2 := by
    have : 0 < r := by linarith
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact ⟨⟨hp, hq⟩, by positivity, by positivity⟩
  have hd : (![δ, δ] : Fin 2 → ℝ) = fun _ => δ := by ext j; fin_cases j <;> rfl
  have hset : (fun i => ![((![(p, q), (r * p, r * q)] : Fin 2 → ℝ × ℝ) i).1,
      ((![(p, q), (r * p, r * q)] : Fin 2 → ℝ × ℝ) i).2]) = ![![p, q], r • ![p, q]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [filmThicknessError_eq hm hδ₁ hδ₁ hpos, filmSlopes_eq hG hL, hd, hset]
  exact key.2

/-- **Scaling both films together is not always best.** With both diffusivities at least one, the
thinnest films of thickness one, `m = 1`, one percent thickness error and reading error `3 / 10`,
let the gas film range over `[1, 2]`. Then a liquid range `[1, 10]` allows a strictly smaller
worst-case error than the range `[1, 2]`, which contains every scaled pair of runs. -/
theorem scaled_runs_not_best : ∃ B B' : ℝ, B < B' ∧
    IsLeast (filmBoxError 1 (3 / 10) (1 / 100) 1 1 1 1 2 10) B ∧
    IsLeast (filmBoxError 1 (3 / 10) (1 / 100) 1 1 1 1 2 2) B' := by
  refine ⟨_, _, ?_, isLeast_filmThicknessError_box one_pos (by norm_num) (by norm_num)
    (by norm_num) one_pos one_pos one_pos one_pos (by norm_num) (by norm_num),
    isLeast_filmThicknessError_box one_pos (by norm_num) (by norm_num)
    (by norm_num) one_pos one_pos one_pos one_pos (by norm_num) (by norm_num)⟩
  norm_num [filmCappedError, rangeMultiplier, max_def, min_def]

end

end FormalChem.ChemicalEngineering.FilmTheory
