module

public import FormalChem.ChemicalEngineering.FilmInterfacialResistance

/-!
# Choosing film thicknesses to measure an interfacial resistance

For the steady linear interface `ResistiveInterface`, a run with gas film thickness `x`, liquid
film thickness `y` and flux `N ≠ 0` has overall resistance
`(pG - m * cL) / N = x / DG + m * y / DL + R`. The interfacial resistance `R` is the value of this
affine function at zero thickness, where no run can be made. This file asks how well `R` can be
guaranteed when each overall resistance is read to within `ε`.

* `isLeast_filmDesignError_box`: with `x ∈ [p, r * p]` and `y ∈ [q, s * q]`, the least worst-case
  error over all finite sets of runs and all estimators is `ε * ((k + 1) / (k - 1))`, where
  `k = min r s`.
* `mem_filmDesignError_pair`: two runs, at `(p, q)` and `(k * p, k * q)`, attain it.
* `isLeast_filmDesignError_axis`: changing one film at a time from `(p, q)` has least error
  `ε * (1 + 2 / (r - 1) + 2 / (s - 1))`, which is strictly larger (`box_factor_lt_axis_factor`).

## Provenance
The method is classical: extrapolation designs go back to Elfving (1952) and Hoel and Levine (1964),
and bounds over all estimators from two states sharing a record to optimal recovery (Smolyak 1965;
Micchelli and Rivlin 1977). The proofs here are self-contained.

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

noncomputable section

variable {m R ε : ℝ}

/-- Reading law: the driving force per unit flux is affine in the two film thicknesses. -/
theorem ResistiveInterface.overall_resistance {DG DL x y pG cL ci pi N : ℝ} (hG : DG ≠ 0)
    (hL : DL ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hN : N ≠ 0)
    (s : ResistiveInterface (DG / x) (DL / y) m R pG cL ci pi N) :
    (pG - m * cL) / N = x / DG + m * y / DL + R := by
  rw [s.pressure_balance (div_ne_zero hG hx) (div_ne_zero hL hy), mul_div_cancel_right₀ _ hN]
  simp only [resistiveTotal, gasResistance, liquidResistance]
  field_simp

/-- The errors that some estimator guarantees for `R` from the runs `x`, over every pair of
positive diffusivities, every `R ≥ 0` and every positive steady state, when each overall
resistance is read to within `ε`. The estimator is an arbitrary function of the readings. -/
def filmDesignError (m ε : ℝ) {n : ℕ} (x : Fin n → ℝ × ℝ) : Set ℝ :=
  {B | ∃ est : (Fin n → ℝ) → ℝ, ∀ DG DL R : ℝ, 0 < DG → 0 < DL → 0 ≤ R →
    ∀ pG cL ci pi N : Fin n → ℝ,
      (∀ i, 0 < pG i ∧ 0 < cL i ∧ 0 < ci i ∧ 0 < pi i ∧ 0 < N i) →
      (∀ i, ResistiveInterface (DG / (x i).1) (DL / (x i).2) m R (pG i) (cL i) (ci i) (pi i)
        (N i)) →
      ∀ z : Fin n → ℝ, (∀ i, |z i - (pG i - m * cL i) / N i| ≤ ε) → |est z - R| ≤ B}

/-- Weights that reproduce the value at zero thickness give a guaranteed error, with the weighted
sum of the readings as estimator. -/
theorem mem_filmDesignError_of_weights {n : ℕ} {x : Fin n → ℝ × ℝ}
    (hx : ∀ i, 0 < (x i).1 ∧ 0 < (x i).2) {w : Fin n → ℝ} (h₀ : ∑ i, w i = 1)
    (h₁ : ∑ i, w i * (x i).1 = 0) (h₂ : ∑ i, w i * (x i).2 = 0) :
    ε * ∑ i, |w i| ∈ filmDesignError m ε x := by
  refine ⟨fun z => ∑ i, w i * z i, fun DG DL R hG hL _ pG cL ci pi N hpos hs z hz => ?_⟩
  have key : ∑ i, w i * z i - R = ∑ i, w i * (z i - (pG i - m * cL i) / N i) := by
    have hR : ∑ i, w i * ((pG i - m * cL i) / N i) = R := by
      calc ∑ i, w i * ((pG i - m * cL i) / N i)
          = ∑ i, (w i * (x i).1 * (1 / DG) + w i * (x i).2 * (m / DL) + w i * R) :=
            Finset.sum_congr rfl fun i _ => by
              rw [(hs i).overall_resistance hG.ne' hL.ne' (hx i).1.ne' (hx i).2.ne'
                (hpos i).2.2.2.2.ne']
              ring
        _ = R := by
            simp only [Finset.sum_add_distrib, ← Finset.sum_mul, h₀, h₁, h₂]
            ring
    simp only [mul_sub, Finset.sum_sub_distrib, hR]
  rw [key, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, mul_comm ε]
  exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)

/-- Every positive pair of slopes and every `R ≥ 0` is realized by a positive steady state with
unit flux. -/
theorem exists_positive_run (hm : 0 < m) {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hR : 0 ≤ R)
    (hx : 0 < x) (hy : 0 < y) :
    ∃ pG cL ci pi : ℝ, (0 < pG ∧ 0 < cL ∧ 0 < ci ∧ 0 < pi) ∧
      ResistiveInterface (1 / a / x) (m / b / y) m R pG cL ci pi 1 ∧
      pG - m * cL = a * x + b * y + R := by
  refine ⟨m * (1 + b * y / m) + R + a * x, 1, 1 + b * y / m, m * (1 + b * y / m) + R,
    ⟨by positivity, by positivity, by positivity, by positivity⟩, ?_, ?_⟩
  · constructor <;> field_simp <;> ring
  · field_simp
    ring

/-- Lower bound for every estimator. If `α * x + β * y + ρ` stays within `1` at every run, two
physical films whose resistances differ by `2 * ε * ρ` can give the same readings. -/
theorem le_of_mem_filmDesignError (hm : 0 < m) (hε : 0 ≤ ε) {n : ℕ} {x : Fin n → ℝ × ℝ}
    (hx : ∀ i, 0 < (x i).1 ∧ 0 < (x i).2) {α β ρ B : ℝ}
    (h : ∀ i, |α * (x i).1 + β * (x i).2 + ρ| ≤ 1) (hB : B ∈ filmDesignError m ε x) :
    ε * ρ ≤ B := by
  obtain ⟨est, hest⟩ := hB
  -- the reading that both films share
  let z : Fin n → ℝ := fun i => (|ε * α| + 1) * (x i).1 + (|ε * β| + 1) * (x i).2 + |ε * ρ|
  have film : ∀ σ : ℝ, |σ| = 1 → |est z - (|ε * ρ| + σ * (ε * ρ))| ≤ B := by
    intro σ hσ
    have hpos : ∀ t : ℝ, 0 ≤ |t| + σ * t := fun t => by
      have := neg_abs_le (σ * t)
      rw [abs_mul, hσ, one_mul] at this
      linarith
    have ha : 0 < |ε * α| + 1 + σ * (ε * α) := by linarith [hpos (ε * α)]
    have hb : 0 < |ε * β| + 1 + σ * (ε * β) := by linarith [hpos (ε * β)]
    choose pG cL ci pi hp hs hT using fun i =>
      exists_positive_run hm ha hb (hpos (ε * ρ)) (hx i).1 (hx i).2
    refine hest _ _ _ (one_div_pos.2 ha) (div_pos hm hb) (hpos _) pG cL ci pi (fun _ => 1)
      (fun i => ⟨(hp i).1, (hp i).2.1, (hp i).2.2.1, (hp i).2.2.2, one_pos⟩) hs z fun i => ?_
    have hd : z i - (pG i - m * cL i) / 1 =
        -(σ * (ε * (α * (x i).1 + β * (x i).2 + ρ))) := by
      rw [div_one, hT i]
      ring
    rw [hd, abs_neg, abs_mul, hσ, one_mul, abs_mul, abs_of_nonneg hε]
    exact mul_le_of_le_one_right hε (h i)
  have h₁ := (abs_le.1 (film 1 abs_one)).1
  have h₂ := (abs_le.1 (film (-1) (by simp))).2
  linarith

/-- Scaling both films together by `k` gives the error `ε * ((k + 1) / (k - 1))`, with the
estimator `(k * z₀ - z₁) / (k - 1)`. -/
theorem mem_filmDesignError_pair {p q k : ℝ} (hp : 0 < p) (hq : 0 < q) (hk : 1 < k) :
    ε * ((k + 1) / (k - 1)) ∈ filmDesignError m ε ![(p, q), (k * p, k * q)] := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  have _hk1 : 0 < k - 1 := sub_pos.2 hk
  have key := mem_filmDesignError_of_weights (m := m) (ε := ε) (x := ![(p, q), (k * p, k * q)])
    (w := ![k / (k - 1), -1 / (k - 1)]) (by simp [Fin.forall_fin_two, hp, hq, hk0])
    (by simp only [Fin.sum_univ_two, Matrix.cons_val]; field_simp; ring)
    (by simp only [Fin.sum_univ_two, Matrix.cons_val]; field_simp; ring)
    (by simp only [Fin.sum_univ_two, Matrix.cons_val]; field_simp; ring)
  convert key using 2
  simp only [Fin.sum_univ_two, Matrix.cons_val]
  rw [neg_div, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  ring

/-- **Best film-thickness design.** Allow any finite number of runs with `x ∈ [p, r * p]` and
`y ∈ [q, s * q]`, and any estimator. The least worst-case error for the interfacial resistance is
`ε * ((k + 1) / (k - 1))` with `k = min r s`. -/
theorem isLeast_filmDesignError_box (hm : 0 < m) (hε : 0 ≤ ε) {p q r s : ℝ} (hp : 0 < p)
    (hq : 0 < q) (hr : 1 < r) (hs : 1 < s) :
    IsLeast {B | ∃ (n : ℕ) (x : Fin n → ℝ × ℝ),
        (∀ i, x i ∈ Set.Icc p (r * p) ×ˢ Set.Icc q (s * q)) ∧ B ∈ filmDesignError m ε x}
      (ε * ((min r s + 1) / (min r s - 1))) := by
  have hk : 1 < min r s := lt_min hr hs
  refine ⟨⟨2, _, ?_, mem_filmDesignError_pair hp hq hk⟩, ?_⟩
  · have hkp := mul_le_mul_of_nonneg_right (min_le_left r s) hp.le
    have hkq := mul_le_mul_of_nonneg_right (min_le_right r s) hq.le
    simp only [Fin.forall_fin_two, Matrix.cons_val, Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨⟨le_rfl, le_mul_of_one_le_left hp.le hr.le⟩,
        le_rfl, le_mul_of_one_le_left hq.le hs.le⟩,
      ⟨le_mul_of_one_le_left hp.le hk.le, hkp⟩, le_mul_of_one_le_left hq.le hk.le, hkq⟩
  · rintro B ⟨n, x, hx, hB⟩
    have hx0 : ∀ i, 0 < (x i).1 ∧ 0 < (x i).2 := fun i =>
      ⟨hp.trans_le (hx i).1.1, hq.trans_le (hx i).2.1⟩
    -- a function of one thickness alone, `1` at one end of its range and `-1` at the other
    have bound : ∀ {c k u : ℝ}, 0 < c → 1 < k → u ∈ Set.Icc c (k * c) →
        |-(2 / ((k - 1) * c)) * u + (k + 1) / (k - 1)| ≤ 1 := by
      intro c k u hc hk hu
      have hk1 : 0 < k - 1 := sub_pos.2 hk
      have : -(2 / ((k - 1) * c)) * u + (k + 1) / (k - 1) =
          ((k + 1) * c - 2 * u) / ((k - 1) * c) := by
        field_simp
        ring
      rw [this, abs_div, abs_of_pos (mul_pos hk1 hc), div_le_one (mul_pos hk1 hc), abs_le]
      constructor <;> linarith [hu.1, hu.2]
    rcases min_choice r s with hc | hc <;> rw [hc]
    · exact le_of_mem_filmDesignError hm hε hx0 (α := -(2 / ((r - 1) * p))) (β := 0)
        (fun i => by simpa using bound hp hr (hx i).1) hB
    · exact le_of_mem_filmDesignError hm hε hx0 (α := 0) (β := -(2 / ((s - 1) * q)))
        (fun i => by simpa using bound hq hs (hx i).2) hB

/-- **One film at a time.** From the settings `(p, q)`, `(r * p, q)` and `(p, s * q)`, the least
worst-case error over all estimators is `ε * (1 + 2 / (r - 1) + 2 / (s - 1))`. -/
theorem isLeast_filmDesignError_axis (hm : 0 < m) (hε : 0 ≤ ε) {p q r s : ℝ} (hp : 0 < p)
    (hq : 0 < q) (hr : 1 < r) (hs : 1 < s) :
    IsLeast (filmDesignError m ε ![(p, q), (r * p, q), (p, s * q)])
      (ε * (1 + 2 / (r - 1) + 2 / (s - 1))) := by
  have _hr1 : 0 < r - 1 := sub_pos.2 hr
  have _hs1 : 0 < s - 1 := sub_pos.2 hs
  have hx : ∀ i, 0 < (![(p, q), (r * p, q), (p, s * q)] i).1 ∧
      0 < (![(p, q), (r * p, q), (p, s * q)] i).2 := by
    simp [Fin.forall_fin_succ, hp, hq, zero_lt_one.trans hr, zero_lt_one.trans hs]
  constructor
  · have key := mem_filmDesignError_of_weights (m := m) (ε := ε) hx
      (w := ![1 + 1 / (r - 1) + 1 / (s - 1), -1 / (r - 1), -1 / (s - 1)])
      (by simp only [Fin.sum_univ_three, Matrix.cons_val]; ring)
      (by simp only [Fin.sum_univ_three, Matrix.cons_val]; field_simp; ring)
      (by simp only [Fin.sum_univ_three, Matrix.cons_val]; field_simp; ring)
    convert key using 2
    simp only [Fin.sum_univ_three, Matrix.cons_val]
    rw [neg_div, neg_div, abs_neg, abs_neg, abs_of_pos (by positivity),
      abs_of_pos (by positivity), abs_of_pos (by positivity)]
    ring
  · intro B hB
    refine le_of_mem_filmDesignError hm hε hx (α := -(2 / ((r - 1) * p)))
      (β := -(2 / ((s - 1) * q))) (fun i => ?_) hB
    have e₀ : -(2 / ((r - 1) * p)) * p + -(2 / ((s - 1) * q)) * q +
        (1 + 2 / (r - 1) + 2 / (s - 1)) = 1 := by field_simp; ring
    have e₁ : -(2 / ((r - 1) * p)) * (r * p) + -(2 / ((s - 1) * q)) * q +
        (1 + 2 / (r - 1) + 2 / (s - 1)) = -1 := by field_simp; ring
    have e₂ : -(2 / ((r - 1) * p)) * p + -(2 / ((s - 1) * q)) * (s * q) +
        (1 + 2 / (r - 1) + 2 / (s - 1)) = -1 := by field_simp; ring
    fin_cases i
    · exact (congrArg abs e₀).trans_le (by simp)
    · exact (congrArg abs e₁).trans_le (by simp)
    · exact (congrArg abs e₂).trans_le (by simp)

/-- The best two-run factor is strictly below the one-film-at-a-time factor. The excess over one
is `2 / (min r s - 1)` against `2 / (r - 1) + 2 / (s - 1)`, half as much when `r = s`. -/
theorem box_factor_lt_axis_factor {r s : ℝ} (hr : 1 < r) (hs : 1 < s) :
    (min r s + 1) / (min r s - 1) < 1 + 2 / (r - 1) + 2 / (s - 1) := by
  have h : ∀ k : ℝ, 0 < k - 1 → (k + 1) / (k - 1) = 1 + 2 / (k - 1) := fun k hk => by
    field_simp
    ring
  have h₁ : 0 < 2 / (r - 1) := div_pos two_pos (sub_pos.2 hr)
  have h₂ : 0 < 2 / (s - 1) := div_pos two_pos (sub_pos.2 hs)
  rcases min_choice r s with hc | hc <;> rw [hc, h _ (by linarith)] <;> linarith

end

end FormalChem.ChemicalEngineering.FilmTheory
