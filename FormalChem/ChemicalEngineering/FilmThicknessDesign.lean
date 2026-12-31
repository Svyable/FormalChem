module

public import FormalChem.ChemicalEngineering.FilmInterfacialResistance
public import FormalChem.Foundations.BoundedErrorRecovery
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Choosing film thicknesses to measure an interfacial resistance

For the steady linear interface `ResistiveInterface`, a run with gas film thickness `x`, liquid
film thickness `y` and flux `N ≠ 0` has overall resistance `(pG - m * cL) / N = a * x + b * y + R`
with `a = 1 / DG` and `b = m / DL`. The interfacial resistance `R` is therefore the value of an
affine function at zero thickness, where no run can be made, and
`FormalChem.Foundations.BoundedErrorRecovery` applies.

* `filmDesignError_nonempty_iff`: a finite set of runs bounds `R` with some finite error exactly
  when zero thickness lies in the affine span of the settings.
* `film_parameters_determined_iff`: it determines `a`, `b` and `R` exactly when the settings are
  not all on one line. Two settings on a ray through zero give `R` but not `a` or `b`
  (`ray_pair_slopes_undetermined`).
* `isLeast_filmDesignError_box`: with `x ∈ [p, r * p]` and `y ∈ [q, s * q]`, the least worst-case
  error over all finite designs and all estimators is `ε * ((k + 1) / (k - 1))`, `k = min r s`.
  The settings `(p, q)` and `(k * p, k * q)` attain it.
* `isLeast_filmDesignError_axis`: changing one film at a time from `(p, q)` has least error
  `ε * (1 + 2 / (r - 1) + 2 / (s - 1))`, which is strictly larger (`box_factor_lt_axis_factor`).

## Provenance
The three axis settings, their recovery formula and the sharp error of that formula are
formalized separately in `ThicknessResistanceIdentifiability` (Sven Benson, branch
`research/thickness-resistance-identifiability-gate-20261231` of `Svyable/formalchem`). This file
covers arbitrary finite designs and arbitrary estimators, and does not import that one.

## Physical Scope
- Steady one-dimensional film transport with constant diffusivities and linear Henry equilibrium.
- The interface law is linear with one resistance `R`, the same in every run.
- Thicknesses are known exactly and are strictly positive.
- The error `ε` bounds each overall resistance reading, not the raw flux or concentrations.
- Lower bounds use runs with positive pressures, concentrations, flux and diffusivities and
  `R ≥ 0`, so they are attained inside the physical range of the model.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.FilmTheory

open FormalChem.Foundations.BoundedErrorRecovery

noncomputable section

/-- The overall resistance as an affine function of the two film thicknesses. -/
def filmResistanceMap (a b R : ℝ) : ℝ × ℝ →ᵃ[ℝ] ℝ :=
  (a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ).toAffineMap + AffineMap.const ℝ (ℝ × ℝ) R

@[simp] theorem filmResistanceMap_apply (a b R : ℝ) (v : ℝ × ℝ) :
    filmResistanceMap a b R v = a * v.1 + b * v.2 + R := by
  simp [filmResistanceMap]

/-- Every affine function of two thicknesses has this form. -/
theorem eq_filmResistanceMap (f : ℝ × ℝ →ᵃ[ℝ] ℝ) :
    f = filmResistanceMap (f.linear (1, 0)) (f.linear (0, 1)) (f 0) := by
  ext v
  have h₁ : f v = f.linear v + f 0 := by simpa using f.map_vadd 0 v
  have h₂ : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  rw [h₁, filmResistanceMap_apply]
  conv_lhs => rw [h₂, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

/-- Resistance maps of physical films: positive slopes and nonnegative interfacial resistance. -/
def physicalFilms : Set (ℝ × ℝ →ᵃ[ℝ] ℝ) :=
  {f | ∃ a b R : ℝ, 0 < a ∧ 0 < b ∧ 0 ≤ R ∧ f = filmResistanceMap a b R}

/-- Physical films leave room for any perturbation around a suitable base film. -/
theorem physicalFilms_room (δ : ℝ × ℝ →ᵃ[ℝ] ℝ) :
    ∃ f, f + δ ∈ physicalFilms ∧ f - δ ∈ physicalFilms := by
  set α := δ.linear (1, 0)
  set β := δ.linear (0, 1)
  set ρ := δ 0
  have hδ : δ = filmResistanceMap α β ρ := eq_filmResistanceMap δ
  refine ⟨filmResistanceMap (|α| + 1) (|β| + 1) |ρ|,
    ⟨|α| + 1 + α, |β| + 1 + β, |ρ| + ρ, ?_, ?_, ?_, ?_⟩,
    ⟨|α| + 1 - α, |β| + 1 - β, |ρ| - ρ, ?_, ?_, ?_, ?_⟩⟩
  · linarith [neg_abs_le α]
  · linarith [neg_abs_le β]
  · linarith [neg_abs_le ρ]
  · rw [hδ]; ext v; simp; ring
  · linarith [le_abs_self α]
  · linarith [le_abs_self β]
  · linarith [le_abs_self ρ]
  · rw [hδ]; ext v; simp; ring

variable {m R ε : ℝ}

/-- Reading law: the driving force per unit flux is affine in the two film thicknesses. -/
theorem ResistiveInterface.overall_resistance {DG DL x y pG cL ci pi N : ℝ} (hG : DG ≠ 0)
    (hL : DL ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hN : N ≠ 0)
    (s : ResistiveInterface (DG / x) (DL / y) m R pG cL ci pi N) :
    (pG - m * cL) / N = filmResistanceMap (1 / DG) (m / DL) R (x, y) := by
  rw [s.pressure_balance (div_ne_zero hG hx) (div_ne_zero hL hy), mul_div_cancel_right₀ _ hN]
  simp only [resistiveTotal, gasResistance, liquidResistance, filmResistanceMap_apply]
  field_simp

/-- The errors that some estimator guarantees for `R` from the runs `x`, over every pair of
positive diffusivities, every `R ≥ 0` and every positive steady state, when each overall
resistance is read to within `ε`. -/
def filmDesignError (m ε : ℝ) {n : ℕ} (x : Fin n → ℝ × ℝ) : Set ℝ :=
  {B | ∃ est : (Fin n → ℝ) → ℝ, ∀ DG DL R : ℝ, 0 < DG → 0 < DL → 0 ≤ R →
    ∀ pG cL ci pi N : Fin n → ℝ,
      (∀ i, 0 < pG i ∧ 0 < cL i ∧ 0 < ci i ∧ 0 < pi i ∧ 0 < N i) →
      (∀ i, ResistiveInterface (DG / (x i).1) (DL / (x i).2) m R (pG i) (cL i) (ci i) (pi i)
        (N i)) →
      ∀ z : Fin n → ℝ, (∀ i, |z i - (pG i - m * cL i) / N i| ≤ ε) → |est z - R| ≤ B}

/-- Every physical resistance map is realized by positive steady states at any positive
settings, so the chemical problem is exactly the affine extrapolation problem. -/
theorem filmDesignError_eq (hm : 0 < m) {n : ℕ} {x : Fin n → ℝ × ℝ}
    (hx : ∀ i, 0 < (x i).1 ∧ 0 < (x i).2) :
    filmDesignError m ε x =
      guaranteedError (fun i => evalAt (x i)) (evalAt 0) physicalFilms ε := by
  ext B
  refine exists_congr fun est => ⟨?_, ?_⟩
  · rintro h _ ⟨a, b, R, ha, hb, hR, rfl⟩ z hz
    have hs : ∀ i, ResistiveInterface (1 / a / (x i).1) (m / b / (x i).2) m R
        (m * (1 + b * (x i).2 / m) + R + a * (x i).1) 1 (1 + b * (x i).2 / m)
        (m * (1 + b * (x i).2 / m) + R) 1 := fun i => by
      obtain ⟨h₁, h₂⟩ := hx i
      constructor <;> field_simp <;> ring
    have key := h (1 / a) (m / b) R (by positivity) (by positivity) hR _ _ _ _ _
      (fun i => by
        obtain ⟨h₁, h₂⟩ := hx i
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> positivity) hs z fun i => by
        obtain ⟨h₁, h₂⟩ := hx i
        rw [(hs i).overall_resistance (by positivity) (by positivity) h₁.ne' h₂.ne' one_ne_zero]
        simpa [div_div_cancel₀ hm.ne'] using hz i
    simpa using key
  · intro h DG DL R hG hL hR pG cL ci pi N hpos hs z hz
    have key := h (filmResistanceMap (1 / DG) (m / DL) R)
      ⟨1 / DG, m / DL, R, by positivity, by positivity, hR, rfl⟩ z fun i => by
        rw [evalAt_apply, ← (hs i).overall_resistance hG.ne' hL.ne' (hx i).1.ne' (hx i).2.ne'
          (hpos i).2.2.2.2.ne']
        exact hz i
    simpa using key

/-- **When `R` can be measured.** At positive settings, some finite worst-case error is possible
exactly when zero thickness lies in the affine span of the settings. -/
theorem filmDesignError_nonempty_iff (hm : 0 < m) (hε : 0 ≤ ε) {n : ℕ} {x : Fin n → ℝ × ℝ}
    (hx : ∀ i, 0 < (x i).1 ∧ 0 < (x i).2) :
    (filmDesignError m ε x).Nonempty ↔ (0 : ℝ × ℝ) ∈ affineSpan ℝ (Set.range x) := by
  rw [filmDesignError_eq hm hx, ← determined_iff_mem_affineSpan]
  have key := determined_iff_exists_weights (A := fun i => evalAt (x i))
    (τ := evalAt (0 : ℝ × ℝ))
  simp only [evalAt_apply] at key
  rw [key]
  constructor
  · intro hne
    by_contra h
    rw [guaranteedError_eq_empty hε physicalFilms_room h] at hne
    exact Set.not_nonempty_empty hne
  · intro h
    obtain ⟨w, -, -, hw⟩ := exists_isLeast_guaranteedError (A := fun i => evalAt (x i))
      (τ := evalAt (0 : ℝ × ℝ)) hε physicalFilms_room h
    exact ⟨_, hw.1⟩

/-- **When everything can be measured.** Exact overall resistances determine both slopes and `R`
exactly when the settings do not all lie on one line. -/
theorem film_parameters_determined_iff {n : ℕ} {x : Fin n → ℝ × ℝ} :
    (∀ a b R a' b' R' : ℝ, 0 < a → 0 < b → 0 ≤ R → 0 < a' → 0 < b' → 0 ≤ R' →
      (∀ i, filmResistanceMap a b R (x i) = filmResistanceMap a' b' R' (x i)) →
        a = a' ∧ b = b' ∧ R = R') ↔ ¬ Collinear ℝ (Set.range x) := by
  have htop : ¬ Collinear ℝ (Set.range x) ↔ affineSpan ℝ (Set.range x) = ⊤ := by
    rw [collinear_iff_finrank_le_one, not_le,
      AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial]
    have h2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
    constructor
    · intro h
      exact Submodule.eq_top_of_finrank_eq
        (le_antisymm (Submodule.finrank_le _) (by omega))
    · intro h
      rw [h, finrank_top, h2]
      norm_num
  rw [htop, ← determined_all_iff_affineSpan_eq_top]
  constructor
  · intro h f g hfg
    obtain ⟨θ, ⟨a, b, R, ha, hb, hR, h₁⟩, ⟨a', b', R', ha', hb', hR', h₂⟩⟩ :=
      physicalFilms_room (f - g)
    obtain ⟨rfl, rfl, rfl⟩ := h a b R a' b' R' ha hb hR ha' hb' hR' fun i => by
      rw [← h₁, ← h₂]
      simp [hfg i]
    ext v
    have := congrArg (fun F : ℝ × ℝ →ᵃ[ℝ] ℝ => F v) (h₁.trans h₂.symm)
    simp only [FunLike.coe_add, FunLike.coe_sub, Pi.add_apply, Pi.sub_apply] at this
    linarith
  · intro h a b R a' b' R' _ _ _ _ _ _ hx
    have heq := h _ _ hx
    have h0 := congrArg (fun F : ℝ × ℝ →ᵃ[ℝ] ℝ => F 0) heq
    have h1 := congrArg (fun F : ℝ × ℝ →ᵃ[ℝ] ℝ => F (1, 0)) heq
    have h2 := congrArg (fun F : ℝ × ℝ →ᵃ[ℝ] ℝ => F (0, 1)) heq
    simp only [filmResistanceMap_apply, Prod.fst_zero, Prod.snd_zero, mul_zero, mul_one,
      zero_add, add_zero] at h0 h1 h2
    exact ⟨by linarith, by linarith, h0⟩

/-- Two settings on one ray through zero cannot separate the films: two physical films with the
same `R` and different slopes give the same readings at `(p, q)` and `(k * p, k * q)`. -/
theorem ray_pair_slopes_undetermined {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (k : ℝ) :
    ∃ a b a' b' : ℝ, 0 < a ∧ 0 < b ∧ 0 < a' ∧ 0 < b' ∧ a ≠ a' ∧ b ≠ b' ∧
      filmResistanceMap a b R (p, q) = filmResistanceMap a' b' R (p, q) ∧
      filmResistanceMap a b R (k * p, k * q) = filmResistanceMap a' b' R (k * p, k * q) := by
  refine ⟨q, 2 * p, 2 * q, p, hq, by positivity, by positivity, hp, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  all_goals simp only [filmResistanceMap_apply]; ring

/-- The two-setting estimate `(k * z₁ - z₂) / (k - 1)` from runs at `(p, q)` and `(k * p, k * q)`
has error at most `ε * ((k + 1) / (k - 1))`, for any nonzero fluxes and any real `R`. -/
theorem two_setting_estimate {DG DL p q k : ℝ} (hG : DG ≠ 0) (hL : DL ≠ 0) (hp : 0 < p)
    (hq : 0 < q) (hk : 1 < k) {pG₁ cL₁ ci₁ pi₁ N₁ pG₂ cL₂ ci₂ pi₂ N₂ z₁ z₂ : ℝ} (hN₁ : N₁ ≠ 0)
    (hN₂ : N₂ ≠ 0) (s₁ : ResistiveInterface (DG / p) (DL / q) m R pG₁ cL₁ ci₁ pi₁ N₁)
    (s₂ : ResistiveInterface (DG / (k * p)) (DL / (k * q)) m R pG₂ cL₂ ci₂ pi₂ N₂)
    (h₁ : |z₁ - (pG₁ - m * cL₁) / N₁| ≤ ε) (h₂ : |z₂ - (pG₂ - m * cL₂) / N₂| ≤ ε) :
    |(k * z₁ - z₂) / (k - 1) - R| ≤ ε * ((k + 1) / (k - 1)) := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  have hk1 : 0 < k - 1 := sub_pos.2 hk
  rw [s₁.overall_resistance hG hL hp.ne' hq.ne' hN₁, filmResistanceMap_apply] at h₁
  rw [s₂.overall_resistance hG hL (mul_pos hk0 hp).ne' (mul_pos hk0 hq).ne' hN₂,
    filmResistanceMap_apply] at h₂
  rw [div_sub' hk1.ne', abs_div, abs_of_pos hk1, ← mul_div_assoc, div_le_div_iff_of_pos_right hk1,
    abs_le]
  rw [abs_le] at h₁ h₂
  constructor <;> nlinarith

/-- **Best film-thickness design.** Allow any finite number of runs with `x ∈ [p, r * p]` and
`y ∈ [q, s * q]`, and any estimator. The least worst-case error for the interfacial resistance is
`ε * ((k + 1) / (k - 1))` with `k = min r s`. -/
theorem isLeast_filmDesignError_box (hm : 0 < m) (hε : 0 ≤ ε) {p q r s : ℝ} (hp : 0 < p)
    (hq : 0 < q) (hr : 1 < r) (hs : 1 < s) :
    IsLeast {B | ∃ (n : ℕ) (x : Fin n → ℝ × ℝ),
        (∀ i, x i ∈ Set.Icc p (r * p) ×ˢ Set.Icc q (s * q)) ∧ B ∈ filmDesignError m ε x}
      (ε * ((min r s + 1) / (min r s - 1))) := by
  have hk : 1 < min r s := lt_min hr hs
  set S : Set (ℝ × ℝ) := Set.Icc p (r * p) ×ˢ Set.Icc q (s * q)
  have hhull : convexHull ℝ S = S :=
    ((convex_Icc p (r * p)).prod (convex_Icc q (s * q))).convexHull_eq
  have hmain := isLeast_designError (S := S) (c := 0) (y := (p, q)) (K := physicalFilms) hk hε
    (by
      rw [hhull]
      rintro ⟨u, v⟩ ⟨hu, hv⟩ t ht
      obtain ⟨⟨h₁, _⟩, h₂, h₄⟩ : (p ≤ t * u ∧ q ≤ t * v) ∧ t * u ≤ r * p ∧ t * v ≤ s * q := by
        simpa [S] using ht
      have hu0 : 0 < u := hp.trans_le hu.1
      have ht0 : 0 < t := pos_of_mul_pos_left (hp.trans_le h₁) hu0.le
      refine le_min ?_ ?_
      · exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left hu.1 ht0.le).trans h₂) hp
      · exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left hv.1 ht0.le).trans h₄) hq)
    ⟨⟨le_rfl, le_mul_of_one_le_left hp.le hr.le⟩, le_rfl, le_mul_of_one_le_left hq.le hs.le⟩
    (by
      simp only [sub_zero, zero_add, Prod.smul_mk, smul_eq_mul]
      exact ⟨⟨le_mul_of_one_le_left hp.le hk.le,
          mul_le_mul_of_nonneg_right (min_le_left r s) hp.le⟩,
        le_mul_of_one_le_left hq.le hk.le, mul_le_mul_of_nonneg_right (min_le_right r s) hq.le⟩)
    physicalFilms_room
  convert hmain using 1
  ext B
  refine exists_congr fun n => exists_congr fun x => and_congr_right fun hx => ?_
  rw [filmDesignError_eq hm fun i => ⟨hp.trans_le (hx i).1.1, hq.trans_le (hx i).2.1⟩]

/-- **One film at a time.** From the settings `(p, q)`, `(r * p, q)` and `(p, s * q)`, the least
worst-case error over all estimators is `ε * (1 + 2 / (r - 1) + 2 / (s - 1))`. -/
theorem isLeast_filmDesignError_axis (hm : 0 < m) (hε : 0 ≤ ε) {p q r s : ℝ} (hp : 0 < p)
    (hq : 0 < q) (hr : 1 < r) (hs : 1 < s) :
    IsLeast (filmDesignError m ε ![(p, q), (r * p, q), (p, s * q)])
      (ε * (1 + 2 / (r - 1) + 2 / (s - 1))) := by
  have hr1 : 0 < r - 1 := sub_pos.2 hr
  have hs1 : 0 < s - 1 := sub_pos.2 hs
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hs0 : 0 < s := zero_lt_one.trans hs
  rw [filmDesignError_eq hm (by simp [Fin.forall_fin_succ, hp, hq, hr0, hs0])]
  have hiff := fun w : Fin 3 → ℝ => forall_weighted_eval_iff
    (x := ![(p, q), (r * p, q), (p, s * q)]) (c := 0) (w := w)
  have hex : ∃ w : Fin 3 → ℝ, ∀ f, ∑ i, w i * evalAt (![(p, q), (r * p, q), (p, s * q)] i) f =
      evalAt 0 f := by
    refine ⟨![1 + 1 / (r - 1) + 1 / (s - 1), -1 / (r - 1), -1 / (s - 1)], (hiff _).2 ⟨?_, ?_⟩⟩
    · simp [Fin.sum_univ_three]; ring
    · ext <;> simp [Fin.sum_univ_three] <;> field_simp <;> ring
  obtain ⟨w, hw, -, hleast⟩ := exists_isLeast_guaranteedError hε physicalFilms_room hex
  obtain ⟨h1, h2⟩ := (hiff w).1 hw
  -- three settings off one line leave no freedom in the weights
  simp only [Fin.sum_univ_three, Matrix.cons_val, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
    Prod.mk_eq_zero] at h1 h2
  have e₁ : w 1 = -1 / (r - 1) := by
    rw [eq_div_iff hr1.ne']
    refine mul_right_cancel₀ hp.ne' ?_
    linear_combination h2.1 - p * h1
  have e₂ : w 2 = -1 / (s - 1) := by
    rw [eq_div_iff hs1.ne']
    refine mul_right_cancel₀ hq.ne' ?_
    linear_combination h2.2 - q * h1
  have e₀ : w 0 = 1 + 1 / (r - 1) + 1 / (s - 1) := by
    rw [e₁, e₂] at h1
    linear_combination h1
  have hsum : ∑ i, |w i| = 1 + 2 / (r - 1) + 2 / (s - 1) := by
    rw [Fin.sum_univ_three, e₀, e₁, e₂, neg_div, neg_div, abs_neg, abs_neg,
      abs_of_pos (by positivity), abs_of_pos (by positivity), abs_of_pos (by positivity)]
    ring
  rwa [hsum] at hleast

/-- The best two-setting factor is strictly below the one-film-at-a-time factor. The excess over
one is `2 / (min r s - 1)` against `2 / (r - 1) + 2 / (s - 1)`, half as much when `r = s`. -/
theorem box_factor_lt_axis_factor {r s : ℝ} (hr : 1 < r) (hs : 1 < s) :
    (min r s + 1) / (min r s - 1) < 1 + 2 / (r - 1) + 2 / (s - 1) := by
  have hr1 : 0 < r - 1 := sub_pos.2 hr
  have hs1 : 0 < s - 1 := sub_pos.2 hs
  have h : ∀ k : ℝ, 0 < k - 1 → (k + 1) / (k - 1) = 1 + 2 / (k - 1) := fun k hk => by
    field_simp
    ring
  have h₁ : 0 < 2 / (r - 1) := by positivity
  have h₂ : 0 < 2 / (s - 1) := by positivity
  rcases min_choice r s with hc | hc <;> rw [hc, h _ (by assumption)] <;> linarith

end

end FormalChem.ChemicalEngineering.FilmTheory
