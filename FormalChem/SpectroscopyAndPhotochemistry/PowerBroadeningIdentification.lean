module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

/-!
# CHEM-026 — Two-drive Bloch linewidth identification

Registry row `CHEM-026` ("Steady Bloch power broadening × two-drive
identification", Chemistry Molecules registry, snapshot 2026-12-31) pins the
target: for exact positive linewidths `Wⱼ` at drives `ωⱼ`, with
`zⱼ = Wⱼ²/4` and `xⱼ = ωⱼ²`, the steady-state Bloch absorption relation reads

```
z = 1/T₂² + x · (T₁/T₂),
```

and for `x₁ ≠ x₂` the coefficients are recovered by
`v = (z₂ − z₁)/(x₂ − x₁)`, `u = (x₂z₁ − x₁z₂)/(x₂ − x₁)`, with
`T₂ = 1/√u` and `T₁ = v/√u`; realizability is `u, v > 0`.  This module proves
the inverse theory: identification, explicit recovery, realizability,
non-identification at equal drives, sharp coefficient error bounds with
endpoint-optimal design, and the zero-drive obstruction.

## Spec reconciliation (registry delta, recorded explicitly)

The registry row for CHEM-026 carries a **narrower target text** than the
statement certified here: the registry target is the affine identity
`z = 1/T₂² + x·(T₁/T₂)` with two-drive recovery and realizability iff
`a, b > 0`, one pinned source (`Photophysics.lean`,
`FormalChem/FormalChem@0f47d9e3`), and registry status `proposed`.  The
owner's statement (Sven, 2026-12-31, given directly) **governs**: it adds
the endpoint-spread error-bound optimality (§4) and the zero-drive clause
(§5), and reports the item written and exact-checked — the registry's
`proposed` status is stale against his `written` in the same way its
target text is narrower.  All four parts are proved below.

Exact-check provenance: no exact-check artifact for CHEM-026 was locatable
anywhere searchable (workspace, `Svyable/FormalChem`, GitHub code search),
so the owner's exact-check is treated as not independently locatable.  The
reproducible check accompanying this gate is `check_chem026.py` in the
gate packet (exact rational arithmetic: recovery formulas, both error
bounds with attainment, endpoint optimality with equality case, equal-drive
falsifier family, `ε = 0` and near-equal-drive boundary controls) — the
first reproducible check of the reported claims.

## Physical scope and modeling assumptions

Every physical assumption is an explicit hypothesis of the theorems below;
nothing is smuggled into definitions.

* Relaxation times `T₁, T₂ > 0`.
* Drive magnitudes `ω ≥ 0`, calibrated; the identification theorems use two
  distinct positive drives `0 < ω₁ < ω₂` inside an allowed range.
* The linewidth observable `W(ω)` satisfies, for `ω > 0`, the steady-state
  Bloch absorption relation `W(ω)²/4 = 1/T₂² + ω²·(T₁/T₂)`.  This relation is
  a **modeling assumption** (hypotheses `hrel₁`, `hrel₂` below), not a result
  derived here from the Bloch equations.  It is exactly the squared form of
  the native forward result `fwhmSat` / `blochV_saturated_fwhm` in
  `FormalChem.SpectroscopyAndPhotochemistry.Photophysics` (registry source
  pin `FormalChem/FormalChem@0f47d9e3`), since
  `fwhmSat T₁ T₂ ω = (2/T₂)·√(1 + ω²T₁T₂)` squares to
  `(fwhmSat T₁ T₂ ω)²/4 = 1/T₂² + ω²·(T₁/T₂)`; a thin instantiation corollary
  can be added when this leaf lands next to that module.
* Homogeneous linewidth; no diffusion or inhomogeneous broadening (registry
  hypotheses for CHEM-026).
* Zero drive: at `ω = 0` the model produces no measurable absorption, so
  `W(0)` is not an available measurement.  This is the named hypothesis
  `hzero` of `bloch_zero_drive_no_data`; §5 also proves the purely
  mathematical companion that the `ω = 0` relation, even if written down,
  does not involve `T₁` at all.

## Relation to existing carriers

The 2×2 recovery here is the rank-two case of the general design-matrix
determinant pattern of `FormalChem.ChemicalEngineering.FilmTheory`
(`design_criterion`: determination iff the design determinant is nonzero;
that packet is written, not yet compiled, so nothing certified is
duplicated — the present 2×2 algebra is proved directly).  The determinant
of the two-drive system is `ω₂² − ω₁²`, nonzero iff the drives differ.

## Status

Held leaf: prepared for the destination module
`FormalChem.SpectroscopyAndPhotochemistry.PowerBroadeningIdentification`.
This certifies the identification mathematics under the stated model
assumptions; the Bloch relation itself is assumed, not derived, and no
physical claim beyond the model is made.
-/

@[expose] public section

namespace FormalChem.SpectroscopyAndPhotochemistry

noncomputable section

/-- The recovered slope of the two-drive Bloch system: from squared-linewidth
data `z₁, z₂` at squared drives `x₁, x₂`, the slope is `T₁/T₂`.  This is the
`v` coefficient of `z = u + x·v`. -/
def blochSlope (x₁ z₁ x₂ z₂ : ℝ) : ℝ := (z₂ - z₁) / (x₂ - x₁)

/-- The recovered intercept of the two-drive Bloch system: from
squared-linewidth data `z₁, z₂` at squared drives `x₁, x₂`, the intercept is
`1/T₂²`.  This is the `u` coefficient of `z = u + x·v`. -/
def blochIntercept (x₁ z₁ x₂ z₂ : ℝ) : ℝ := (x₂ * z₁ - x₁ * z₂) / (x₂ - x₁)

/-- Auxiliary: the squared drives of two distinct positive drives differ,
in the right order. -/
private theorem sq_lt_sq_of_lt {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω : ω₁ < ω₂) :
    ω₁ ^ 2 < ω₂ ^ 2 := by
  have hprod : 0 < (ω₂ - ω₁) * (ω₂ + ω₁) :=
    mul_pos (sub_pos.mpr hω) (by linarith)
  nlinarith [hprod]

/-- Auxiliary: `√(1/T²) = 1/T` for `T > 0`. -/
private theorem sqrt_one_div_sq {T : ℝ} (hT : 0 < T) :
    Real.sqrt (1 / T ^ 2) = 1 / T := by
  have h : (1 / T) ^ 2 = 1 / T ^ 2 := by rw [div_pow, one_pow]
  rw [← h, Real.sqrt_sq (one_div_nonneg.mpr hT.le)]

/-! ## 1. Recovery formulas

The two model equations `zᵢ = u + xᵢ·v` (with `u = 1/T₂²`, `v = T₁/T₂`) are a
2×2 linear system in `(u, v)` with determinant `x₂ − x₁ ≠ 0`; the Cramer
solution is `blochSlope` / `blochIntercept`. -/

/-- The Cramer recovery formulas: the slope and intercept computed from two
linewidths at distinct positive drives equal `T₁/T₂` and `1/T₂²`.  The Bloch
relation enters only through the two named hypotheses `hrel₁`, `hrel₂`. -/
theorem bloch_recovery_formulas {T₁ T₂ : ℝ}
    {ω₁ ω₂ W₁ W₂ : ℝ} (hω₁ : 0 < ω₁) (hω : ω₁ < ω₂)
    (hrel₁ : W₁ ^ 2 / 4 = 1 / T₂ ^ 2 + ω₁ ^ 2 * (T₁ / T₂))
    (hrel₂ : W₂ ^ 2 / 4 = 1 / T₂ ^ 2 + ω₂ ^ 2 * (T₁ / T₂)) :
    blochSlope (ω₁ ^ 2) (W₁ ^ 2 / 4) (ω₂ ^ 2) (W₂ ^ 2 / 4) = T₁ / T₂ ∧
    blochIntercept (ω₁ ^ 2) (W₁ ^ 2 / 4) (ω₂ ^ 2) (W₂ ^ 2 / 4) = 1 / T₂ ^ 2 := by
  have hx : (ω₂ : ℝ) ^ 2 - ω₁ ^ 2 ≠ 0 :=
    ne_of_gt (sub_pos.mpr (sq_lt_sq_of_lt hω₁ hω))
  constructor
  · unfold blochSlope
    rw [div_eq_iff hx]
    linear_combination hrel₂ - hrel₁
  · unfold blochIntercept
    rw [div_eq_iff hx]
    linear_combination ω₂ ^ 2 * hrel₁ - ω₁ ^ 2 * hrel₂

/-- Realizability, forward direction: coefficients recovered from genuine
data of positive relaxation times are positive. -/
theorem bloch_recovery_pos {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    {ω₁ ω₂ W₁ W₂ : ℝ} (hω₁ : 0 < ω₁) (hω : ω₁ < ω₂)
    (hrel₁ : W₁ ^ 2 / 4 = 1 / T₂ ^ 2 + ω₁ ^ 2 * (T₁ / T₂))
    (hrel₂ : W₂ ^ 2 / 4 = 1 / T₂ ^ 2 + ω₂ ^ 2 * (T₁ / T₂)) :
    0 < blochIntercept (ω₁ ^ 2) (W₁ ^ 2 / 4) (ω₂ ^ 2) (W₂ ^ 2 / 4) ∧
    0 < blochSlope (ω₁ ^ 2) (W₁ ^ 2 / 4) (ω₂ ^ 2) (W₂ ^ 2 / 4) := by
  obtain ⟨hs, hi⟩ := bloch_recovery_formulas hω₁ hω hrel₁ hrel₂
  constructor
  · rw [hi]
    exact one_div_pos.mpr (pow_pos hT₂ 2)
  · rw [hs]
    exact div_pos hT₁ hT₂

/-- Realizability, converse direction: any two linewidth data whose
recovered intercept and slope are positive are realized by the explicit
positive pair `T₂ = 1/√u`, `T₁ = v/√u`.  Together with
`bloch_recovery_pos` this is the registry's "realizability iff `a, b > 0`". -/
theorem bloch_realization {ω₁ ω₂ W₁ W₂ : ℝ} (hω₁ : 0 < ω₁) (hω : ω₁ < ω₂)
    (hu : 0 < blochIntercept (ω₁ ^ 2) (W₁ ^ 2 / 4) (ω₂ ^ 2) (W₂ ^ 2 / 4))
    (hv : 0 < blochSlope (ω₁ ^ 2) (W₁ ^ 2 / 4) (ω₂ ^ 2) (W₂ ^ 2 / 4)) :
    ∃ T₁ T₂ : ℝ, 0 < T₁ ∧ 0 < T₂ ∧
      W₁ ^ 2 / 4 = 1 / T₂ ^ 2 + ω₁ ^ 2 * (T₁ / T₂) ∧
      W₂ ^ 2 / 4 = 1 / T₂ ^ 2 + ω₂ ^ 2 * (T₁ / T₂) ∧
      T₂ = 1 / Real.sqrt (blochIntercept (ω₁ ^ 2) (W₁ ^ 2 / 4) (ω₂ ^ 2) (W₂ ^ 2 / 4)) ∧
      T₁ = blochSlope (ω₁ ^ 2) (W₁ ^ 2 / 4) (ω₂ ^ 2) (W₂ ^ 2 / 4) /
        Real.sqrt (blochIntercept (ω₁ ^ 2) (W₁ ^ 2 / 4) (ω₂ ^ 2) (W₂ ^ 2 / 4)) := by
  set U := blochIntercept (ω₁ ^ 2) (W₁ ^ 2 / 4) (ω₂ ^ 2) (W₂ ^ 2 / 4) with hU
  set V := blochSlope (ω₁ ^ 2) (W₁ ^ 2 / 4) (ω₂ ^ 2) (W₂ ^ 2 / 4) with hV
  have hs : 0 < Real.sqrt U := Real.sqrt_pos.mpr hu
  have hsne : Real.sqrt U ≠ 0 := hs.ne'
  have hx : (ω₂ : ℝ) ^ 2 - ω₁ ^ 2 ≠ 0 :=
    ne_of_gt (sub_pos.mpr (sq_lt_sq_of_lt hω₁ hω))
  have hT2 : (1 / Real.sqrt U) ^ 2 = 1 / U := by
    rw [div_pow, one_pow, Real.sq_sqrt hu.le]
  have h1T : 1 / (1 / Real.sqrt U) ^ 2 = U := by
    rw [hT2, one_div_one_div]
  have hratio : (V / Real.sqrt U) / (1 / Real.sqrt U) = V := by
    field_simp
  have key₁ : U + ω₁ ^ 2 * V = W₁ ^ 2 / 4 := by
    rw [hU, hV]
    unfold blochIntercept blochSlope
    field_simp [hx]
    ring
  have key₂ : U + ω₂ ^ 2 * V = W₂ ^ 2 / 4 := by
    rw [hU, hV]
    unfold blochIntercept blochSlope
    field_simp [hx]
    ring
  refine ⟨V / Real.sqrt U, 1 / Real.sqrt U, div_pos hv hs,
    one_div_pos.mpr hs, ?_, ?_, rfl, rfl⟩
  · rw [← key₁, h1T, hratio]
  · rw [← key₂, h1T, hratio]

/-! ## 2. Identification -/

/-- Identification capstone, in recovered-coefficient form: the relaxation
times are exactly the explicit recovery `T₂ = 1/√u`, `T₁ = v/√u` of the two
linewidth data. -/
theorem bloch_identification_recovered {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    {ω₁ ω₂ W₁ W₂ : ℝ} (hω₁ : 0 < ω₁) (hω : ω₁ < ω₂)
    (hrel₁ : W₁ ^ 2 / 4 = 1 / T₂ ^ 2 + ω₁ ^ 2 * (T₁ / T₂))
    (hrel₂ : W₂ ^ 2 / 4 = 1 / T₂ ^ 2 + ω₂ ^ 2 * (T₁ / T₂)) :
    T₂ = 1 / Real.sqrt (blochIntercept (ω₁ ^ 2) (W₁ ^ 2 / 4) (ω₂ ^ 2) (W₂ ^ 2 / 4)) ∧
    T₁ = blochSlope (ω₁ ^ 2) (W₁ ^ 2 / 4) (ω₂ ^ 2) (W₂ ^ 2 / 4) /
      Real.sqrt (blochIntercept (ω₁ ^ 2) (W₁ ^ 2 / 4) (ω₂ ^ 2) (W₂ ^ 2 / 4)) := by
  obtain ⟨hs, hi⟩ := bloch_recovery_formulas hω₁ hω hrel₁ hrel₂
  have hsqrt : Real.sqrt (blochIntercept (ω₁ ^ 2) (W₁ ^ 2 / 4) (ω₂ ^ 2) (W₂ ^ 2 / 4))
      = 1 / T₂ := by
    rw [hi]
    exact sqrt_one_div_sq hT₂
  constructor
  · rw [hsqrt, one_div_one_div]
  · rw [hs, hsqrt]
    field_simp [hT₂.ne']

/-- The explicit recovery in displayed form: with `xᵢ = ωᵢ²`, `zᵢ = Wᵢ²/4`,
`v = (W₂² − W₁²)/(4(ω₂² − ω₁²))` and
`u = (ω₂²W₁² − ω₁²W₂²)/(4(ω₂² − ω₁²))`, one has `T₂ = 1/√u` and
`T₁ = v/√u`. -/
theorem bloch_recovered_parameters {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    {ω₁ ω₂ W₁ W₂ : ℝ} (hω₁ : 0 < ω₁) (hω : ω₁ < ω₂)
    (hrel₁ : W₁ ^ 2 / 4 = 1 / T₂ ^ 2 + ω₁ ^ 2 * (T₁ / T₂))
    (hrel₂ : W₂ ^ 2 / 4 = 1 / T₂ ^ 2 + ω₂ ^ 2 * (T₁ / T₂)) :
    T₂ = 1 / Real.sqrt ((ω₂ ^ 2 * W₁ ^ 2 - ω₁ ^ 2 * W₂ ^ 2) /
        (4 * (ω₂ ^ 2 - ω₁ ^ 2))) ∧
    T₁ = ((W₂ ^ 2 - W₁ ^ 2) / (4 * (ω₂ ^ 2 - ω₁ ^ 2))) /
      Real.sqrt ((ω₂ ^ 2 * W₁ ^ 2 - ω₁ ^ 2 * W₂ ^ 2) /
        (4 * (ω₂ ^ 2 - ω₁ ^ 2))) := by
  obtain ⟨hs, hi⟩ := bloch_recovery_formulas hω₁ hω hrel₁ hrel₂
  have hxd : (0:ℝ) < ω₂ ^ 2 - ω₁ ^ 2 := sub_pos.mpr (sq_lt_sq_of_lt hω₁ hω)
  have hu_eq : (ω₂ ^ 2 * W₁ ^ 2 - ω₁ ^ 2 * W₂ ^ 2) / (4 * (ω₂ ^ 2 - ω₁ ^ 2))
      = 1 / T₂ ^ 2 := by
    rw [← hi]
    unfold blochIntercept
    rw [div_eq_div_iff (mul_pos (by norm_num) hxd).ne' hxd.ne']
    ring
  have hv_eq : (W₂ ^ 2 - W₁ ^ 2) / (4 * (ω₂ ^ 2 - ω₁ ^ 2)) = T₁ / T₂ := by
    rw [← hs]
    unfold blochSlope
    rw [div_eq_div_iff (mul_pos (by norm_num) hxd).ne' hxd.ne']
    ring
  constructor
  · rw [hu_eq, sqrt_one_div_sq hT₂, one_div_one_div]
  · rw [hv_eq, hu_eq, sqrt_one_div_sq hT₂]
    field_simp [hT₂.ne']

/-- Identification: any two positive relaxation-time pairs producing the
same two linewidths at distinct positive drives are equal. -/
theorem bloch_two_drive_identification {T₁ T₂ T₁' T₂' : ℝ}
    (_hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (_hT₁' : 0 < T₁') (hT₂' : 0 < T₂')
    {ω₁ ω₂ W₁ W₂ : ℝ} (hω₁ : 0 < ω₁) (hω : ω₁ < ω₂)
    (hrel₁ : W₁ ^ 2 / 4 = 1 / T₂ ^ 2 + ω₁ ^ 2 * (T₁ / T₂))
    (hrel₂ : W₂ ^ 2 / 4 = 1 / T₂ ^ 2 + ω₂ ^ 2 * (T₁ / T₂))
    (hrel₁' : W₁ ^ 2 / 4 = 1 / T₂' ^ 2 + ω₁ ^ 2 * (T₁' / T₂'))
    (hrel₂' : W₂ ^ 2 / 4 = 1 / T₂' ^ 2 + ω₂ ^ 2 * (T₁' / T₂')) :
    T₁ = T₁' ∧ T₂ = T₂' := by
  obtain ⟨hs, hi⟩ := bloch_recovery_formulas hω₁ hω hrel₁ hrel₂
  obtain ⟨hs', hi'⟩ := bloch_recovery_formulas hω₁ hω hrel₁' hrel₂'
  have hu : (1:ℝ) / T₂ ^ 2 = 1 / T₂' ^ 2 := hi.symm.trans hi'
  have hT2sq : T₂ ^ 2 = T₂' ^ 2 := by
    have h := (div_eq_div_iff (pow_pos hT₂ 2).ne' (pow_pos hT₂' 2).ne').mp hu
    -- h : 1 * T₂' ^ 2 = 1 * T₂ ^ 2
    simpa using h.symm
  have hT2 : T₂ = T₂' := by
    have _hsum : (0:ℝ) < T₂ + T₂' := add_pos hT₂ hT₂'
    have hfact : (T₂ - T₂') * (T₂ + T₂') = 0 := by linear_combination hT2sq
    rcases mul_eq_zero.mp hfact with h | h
    · exact sub_eq_zero.mp h
    · linarith
  have hv : T₁ / T₂ = T₁' / T₂' := hs.symm.trans hs'
  have hT1 : T₁ = T₁' := by
    rw [hT2] at hv
    have h := (div_eq_div_iff hT₂'.ne' hT₂'.ne').mp hv
    -- h : T₁ * T₂' = T₁' * T₂'
    exact mul_right_cancel₀ hT₂'.ne' h
  exact ⟨hT1, hT2⟩

/-! ## 3. Non-identification at equal drives

At a single drive (in particular at equal drives `ω₁ = ω₂`) the datum
`z = W²/4` is one equation in the two unknowns `(u, v)`: for every
`u ∈ (0, z)` the pair `T₂ = 1/√u`, `T₁ = ((z − u)/ω²)/√u` is positive and
reproduces `z`.  This is the registry falsifier for CHEM-026: "Equal `|ω|`
gives same datum, continuum `T₁, T₂`." -/

/-- The one-parameter family at a single drive: every `u ∈ (0, z)` gives a
positive pair `(T₁, T₂)` with `1/T₂² = u` reproducing the datum `z`. -/
theorem bloch_equal_drive_family {ω z : ℝ} (hω : 0 < ω) (_hz : 0 < z)
    {u : ℝ} (hu : 0 < u) (huz : u < z) :
    ∃ T₁ T₂ : ℝ, 0 < T₁ ∧ 0 < T₂ ∧ 1 / T₂ ^ 2 = u ∧
      T₁ / T₂ = (z - u) / ω ^ 2 ∧
      z = 1 / T₂ ^ 2 + ω ^ 2 * (T₁ / T₂) := by
  have hs : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hT2 : (1 / Real.sqrt u) ^ 2 = 1 / u := by
    rw [div_pow, one_pow, Real.sq_sqrt hu.le]
  have h1T : 1 / (1 / Real.sqrt u) ^ 2 = u := by
    rw [hT2, one_div_one_div]
  have hratio : ((z - u) / ω ^ 2 / Real.sqrt u) / (1 / Real.sqrt u)
      = (z - u) / ω ^ 2 := by
    field_simp
  have hcan : ω ^ 2 * ((z - u) / ω ^ 2) = z - u := by
    rw [← mul_div_assoc]
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hω.ne')
  refine ⟨(z - u) / ω ^ 2 / Real.sqrt u, 1 / Real.sqrt u,
    div_pos (div_pos (sub_pos.mpr huz) (pow_pos hω 2)) hs,
    one_div_pos.mpr hs, h1T, hratio, ?_⟩
  rw [h1T, hratio, hcan]
  ring

/-- Non-identification at equal drives, headline form: a single positive
linewidth datum at one drive is produced by two distinct positive
relaxation-time pairs (indeed by the continuum of
`bloch_equal_drive_family`). -/
theorem bloch_equal_drive_not_identified {ω W : ℝ} (hω : 0 < ω) (hW : 0 < W) :
    ∃ T₁ T₂ T₁' T₂' : ℝ, 0 < T₁ ∧ 0 < T₂ ∧ 0 < T₁' ∧ 0 < T₂' ∧
      (T₁, T₂) ≠ (T₁', T₂') ∧
      W ^ 2 / 4 = 1 / T₂ ^ 2 + ω ^ 2 * (T₁ / T₂) ∧
      W ^ 2 / 4 = 1 / T₂' ^ 2 + ω ^ 2 * (T₁' / T₂') := by
  have hz : (0:ℝ) < W ^ 2 / 4 := div_pos (pow_pos hW 2) (by norm_num)
  obtain ⟨T₁, T₂, hT₁, hT₂, hu₁, -, heq₁⟩ :=
    bloch_equal_drive_family hω hz (u := (W ^ 2 / 4) / 2) (by linarith) (by linarith)
  obtain ⟨T₁', T₂', hT₁', hT₂', hu₂, -, heq₂⟩ :=
    bloch_equal_drive_family hω hz (u := (W ^ 2 / 4) / 4) (by linarith) (by linarith)
  refine ⟨T₁, T₂, T₁', T₂', hT₁, hT₂, hT₁', hT₂', ?_, heq₁, heq₂⟩
  intro hpair
  have hT : T₂ = T₂' := congrArg Prod.snd hpair
  rw [hT] at hu₁
  have _hzz : (W ^ 2 / 4) / 2 = (W ^ 2 / 4) / 4 := hu₁.symm.trans hu₂
  linarith

/-! ## 4. Error bounds and optimal design

With measured squared-linewidth data `ẑᵢ` (written `zhᵢ` in the code)
within `ε` of the true `zᵢ` (`|ẑᵢ − zᵢ| ≤ ε`), the recovered coefficients
move by at most the rows of
the inverse design matrix applied to `(ε, ε)`:
`|v̂ − v| ≤ 2ε/(x₂ − x₁)` and `|û − u| ≤ ε(x₁ + x₂)/(x₂ − x₁)`.
Both bounds decrease as the spread `x₂ − x₁` grows, and over an allowed
drive interval `[a, b]` both are minimized exactly at the endpoints. -/

/-- Sharp coefficient error bounds, in squared-drive coordinates
`xᵢ = ωᵢ²`, `zᵢ = Wᵢ²/4`. -/
theorem bloch_error_bounds {x₁ x₂ z₁ z₂ zh₁ zh₂ ε : ℝ}
    (hx₁ : 0 ≤ x₁) (hx : x₁ < x₂) (_hε : 0 ≤ ε)
    (he₁ : |zh₁ - z₁| ≤ ε) (he₂ : |zh₂ - z₂| ≤ ε) :
    |blochSlope x₁ zh₁ x₂ zh₂ - blochSlope x₁ z₁ x₂ z₂| ≤ 2 * ε / (x₂ - x₁) ∧
    |blochIntercept x₁ zh₁ x₂ zh₂ - blochIntercept x₁ z₁ x₂ z₂| ≤
      ε * (x₁ + x₂) / (x₂ - x₁) := by
  have hx₂ : 0 ≤ x₂ := le_trans hx₁ hx.le
  have hxd : (0:ℝ) < x₂ - x₁ := sub_pos.mpr hx
  have hslope : blochSlope x₁ zh₁ x₂ zh₂ - blochSlope x₁ z₁ x₂ z₂
      = ((zh₂ - z₂) - (zh₁ - z₁)) / (x₂ - x₁) := by
    unfold blochSlope
    field_simp
    ring
  have hinter : blochIntercept x₁ zh₁ x₂ zh₂ - blochIntercept x₁ z₁ x₂ z₂
      = (x₂ * (zh₁ - z₁) - x₁ * (zh₂ - z₂)) / (x₂ - x₁) := by
    unfold blochIntercept
    field_simp
    ring
  constructor
  · rw [hslope, abs_div, abs_of_pos hxd]
    refine (div_le_div_iff_of_pos_right hxd).mpr ?_
    calc |(zh₂ - z₂) - (zh₁ - z₁)|
        ≤ |zh₂ - z₂| + |zh₁ - z₁| := abs_sub _ _
      _ ≤ ε + ε := add_le_add he₂ he₁
      _ = 2 * ε := by ring
  · rw [hinter, abs_div, abs_of_pos hxd]
    refine (div_le_div_iff_of_pos_right hxd).mpr ?_
    calc |x₂ * (zh₁ - z₁) - x₁ * (zh₂ - z₂)|
        ≤ |x₂ * (zh₁ - z₁)| + |x₁ * (zh₂ - z₂)| := abs_sub _ _
      _ = x₂ * |zh₁ - z₁| + x₁ * |zh₂ - z₂| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hx₂, abs_of_nonneg hx₁]
      _ ≤ x₂ * ε + x₁ * ε :=
          add_le_add (mul_le_mul_of_nonneg_left he₁ hx₂)
            (mul_le_mul_of_nonneg_left he₂ hx₁)
      _ = ε * (x₁ + x₂) := by ring

/-- The error bounds in drive coordinates, exactly as reported for
CHEM-026: errors in `Ŵᵢ²/4` (written `Whᵢ` in the code) of at most `ε`
move the recovered slope by at
most `2ε/(ω₂² − ω₁²)` and the recovered intercept by at most
`ε(ω₁² + ω₂²)/(ω₂² − ω₁²)`. -/
theorem bloch_error_bounds_drive {ω₁ ω₂ W₁ W₂ Wh₁ Wh₂ ε : ℝ}
    (hω₁ : 0 < ω₁) (hω : ω₁ < ω₂) (hε : 0 ≤ ε)
    (he₁ : |Wh₁ ^ 2 / 4 - W₁ ^ 2 / 4| ≤ ε) (he₂ : |Wh₂ ^ 2 / 4 - W₂ ^ 2 / 4| ≤ ε) :
    |blochSlope (ω₁ ^ 2) (Wh₁ ^ 2 / 4) (ω₂ ^ 2) (Wh₂ ^ 2 / 4) -
        blochSlope (ω₁ ^ 2) (W₁ ^ 2 / 4) (ω₂ ^ 2) (W₂ ^ 2 / 4)| ≤
      2 * ε / (ω₂ ^ 2 - ω₁ ^ 2) ∧
    |blochIntercept (ω₁ ^ 2) (Wh₁ ^ 2 / 4) (ω₂ ^ 2) (Wh₂ ^ 2 / 4) -
        blochIntercept (ω₁ ^ 2) (W₁ ^ 2 / 4) (ω₂ ^ 2) (W₂ ^ 2 / 4)| ≤
      ε * (ω₁ ^ 2 + ω₂ ^ 2) / (ω₂ ^ 2 - ω₁ ^ 2) :=
  bloch_error_bounds (sq_nonneg ω₁) (sq_lt_sq_of_lt hω₁ hω) hε he₁ he₂

/-- Endpoint optimality: over all drive pairs `a ≤ ω₁ < ω₂ ≤ b` in the
allowed interval `[a, b]` (`0 < a < b`), both coefficient-error bounds are
minimized at the endpoints, and for `ε > 0` the pair of bounds attains the
endpoint values only for `(ω₁, ω₂) = (a, b)`: spreading the drives to
opposite ends of the allowed range is the unique optimal design. -/
theorem bloch_design_endpoints {a b ω₁ ω₂ ε : ℝ}
    (ha : 0 < a) (hab : a < b) (hε : 0 < ε)
    (h₁ : a ≤ ω₁) (h₂ : ω₁ < ω₂) (h₃ : ω₂ ≤ b) :
    2 * ε / (b ^ 2 - a ^ 2) ≤ 2 * ε / (ω₂ ^ 2 - ω₁ ^ 2) ∧
    ε * (a ^ 2 + b ^ 2) / (b ^ 2 - a ^ 2) ≤
      ε * (ω₁ ^ 2 + ω₂ ^ 2) / (ω₂ ^ 2 - ω₁ ^ 2) ∧
    ((2 * ε / (ω₂ ^ 2 - ω₁ ^ 2) = 2 * ε / (b ^ 2 - a ^ 2) ∧
        ε * (ω₁ ^ 2 + ω₂ ^ 2) / (ω₂ ^ 2 - ω₁ ^ 2) =
          ε * (a ^ 2 + b ^ 2) / (b ^ 2 - a ^ 2)) ↔
      ω₁ = a ∧ ω₂ = b) := by
  have hω₁ : 0 < ω₁ := lt_of_lt_of_le ha h₁
  have hA : (0:ℝ) < a ^ 2 := pow_pos ha 2
  have hAB : a ^ 2 < b ^ 2 := sq_lt_sq_of_lt ha hab
  have hAX : a ^ 2 ≤ ω₁ ^ 2 := pow_le_pow_left₀ ha.le h₁ 2
  have hXY : ω₁ ^ 2 < ω₂ ^ 2 := sq_lt_sq_of_lt hω₁ h₂
  have hYB : ω₂ ^ 2 ≤ b ^ 2 :=
    pow_le_pow_left₀ (le_trans ha.le (le_trans h₁ h₂.le)) h₃ 2
  have hD : (0:ℝ) < ω₂ ^ 2 - ω₁ ^ 2 := sub_pos.mpr hXY
  have hD' : (0:ℝ) < b ^ 2 - a ^ 2 := sub_pos.mpr hAB
  have hspread : ω₂ ^ 2 - ω₁ ^ 2 ≤ b ^ 2 - a ^ 2 := by linarith
  have hvbound : 2 * ε / (b ^ 2 - a ^ 2) ≤ 2 * ε / (ω₂ ^ 2 - ω₁ ^ 2) := by
    rw [div_le_div_iff₀ hD' hD]
    exact mul_le_mul_of_nonneg_left hspread (by linarith)
  have hubound : ε * (a ^ 2 + b ^ 2) / (b ^ 2 - a ^ 2) ≤
      ε * (ω₁ ^ 2 + ω₂ ^ 2) / (ω₂ ^ 2 - ω₁ ^ 2) := by
    rw [div_le_div_iff₀ hD' hD]
    have key : ε * (ω₁ ^ 2 + ω₂ ^ 2) * (b ^ 2 - a ^ 2)
        - ε * (a ^ 2 + b ^ 2) * (ω₂ ^ 2 - ω₁ ^ 2)
        = 2 * ε * (b ^ 2 * (ω₁ ^ 2 - a ^ 2) + a ^ 2 * (b ^ 2 - ω₂ ^ 2)) := by
      ring
    have hnn : (0:ℝ) ≤ 2 * ε * (b ^ 2 * (ω₁ ^ 2 - a ^ 2) + a ^ 2 * (b ^ 2 - ω₂ ^ 2)) := by
      refine mul_nonneg (by linarith) (add_nonneg ?_ ?_)
      · exact mul_nonneg (le_trans hA.le hAB.le) (sub_nonneg.mpr hAX)
      · exact mul_nonneg hA.le (sub_nonneg.mpr hYB)
    linarith [key, hnn]
  refine ⟨hvbound, hubound, ?_⟩
  constructor
  · intro hEq
    have h2ε : (2:ℝ) * ε ≠ 0 := mul_ne_zero (by norm_num) hε.ne'
    have hden : ω₂ ^ 2 - ω₁ ^ 2 = b ^ 2 - a ^ 2 := by
      have h := (div_eq_div_iff hD.ne' hD'.ne').mp hEq.1
      -- h : 2 * ε * (b ^ 2 - a ^ 2) = 2 * ε * (ω₂ ^ 2 - ω₁ ^ 2)
      have h' := mul_left_cancel₀ h2ε h
      linarith
    have hX : ω₁ ^ 2 = a ^ 2 := by
      have g1 : (0:ℝ) ≤ ω₁ ^ 2 - a ^ 2 := sub_nonneg.mpr hAX
      have g2 : (0:ℝ) ≤ b ^ 2 - ω₂ ^ 2 := sub_nonneg.mpr hYB
      have g3 : (ω₁ ^ 2 - a ^ 2) + (b ^ 2 - ω₂ ^ 2) = 0 := by linarith
      have h0 := (add_eq_zero_iff_of_nonneg g1 g2).mp g3
      linarith [h0.1]
    have hY : ω₂ ^ 2 = b ^ 2 := by
      have g1 : (0:ℝ) ≤ ω₁ ^ 2 - a ^ 2 := sub_nonneg.mpr hAX
      have g2 : (0:ℝ) ≤ b ^ 2 - ω₂ ^ 2 := sub_nonneg.mpr hYB
      have g3 : (ω₁ ^ 2 - a ^ 2) + (b ^ 2 - ω₂ ^ 2) = 0 := by linarith
      have h0 := (add_eq_zero_iff_of_nonneg g1 g2).mp g3
      linarith [h0.2]
    constructor
    · have hfac : (ω₁ - a) * (ω₁ + a) = 0 := by nlinarith [hX]
      rcases mul_eq_zero.mp hfac with h | h
      · linarith [sub_eq_zero.mp h]
      · linarith
    · have hfac : (ω₂ - b) * (ω₂ + b) = 0 := by nlinarith [hY]
      rcases mul_eq_zero.mp hfac with h | h
      · linarith [sub_eq_zero.mp h]
      · have _hω₂ : 0 < ω₂ := lt_trans hω₁ h₂
        linarith
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-! ## 5. Zero drive

The model hypothesis is that at `ω = 0` there is no measurable absorption,
so no linewidth datum exists at zero drive and nothing is recoverable from
it (`bloch_zero_drive_no_data`, `bloch_zero_drive_dataset_empty`).  The
purely mathematical companion `bloch_zero_drive_t1_free` records that even
the formal `ω = 0` relation `z = 1/T₂²` is independent of `T₁`: zero drive
carries no `T₁` information in any case. -/

/-- Zero drive, no data: under the model hypothesis `hzero` (no measurable
absorption at drive `0`, for any purported linewidth value), there is no
zero-drive measurement consistent with any relaxation times — the
identification data set at `ω = 0` is empty, so neither parameter is
recoverable from a zero-drive measurement. -/
theorem bloch_zero_drive_no_data
    (Available : ℝ → ℝ → Prop)
    (hzero : ∀ W : ℝ, ¬ Available 0 W)
    (T₁ T₂ W₀ : ℝ) :
    ¬ (Available 0 W₀ ∧
      W₀ ^ 2 / 4 = 1 / T₂ ^ 2 + (0:ℝ) ^ 2 * (T₁ / T₂)) :=
  fun h => hzero W₀ h.1

/-- Zero drive, dataset form: the set of available linewidth values at
drive `0` is empty. -/
theorem bloch_zero_drive_dataset_empty
    (Available : ℝ → ℝ → Prop)
    (hzero : ∀ W : ℝ, ¬ Available 0 W) :
    {W : ℝ | Available 0 W} = ∅ := by
  ext W
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  exact hzero W

/-- Zero drive, mathematical companion: the formal `ω = 0` relation
`z = 1/T₂² + 0²·(T₁/T₂)` does not involve `T₁` — the same `z > 0` and the
same `T₂` admit every `T₁`, e.g. `T₁ = 1` and `T₁ = 2`. -/
theorem bloch_zero_drive_t1_free {z : ℝ} (hz : 0 < z) :
    ∃ T₁ T₂ T₁' T₂' : ℝ, 0 < T₁ ∧ 0 < T₂ ∧ 0 < T₁' ∧ 0 < T₂' ∧ T₁ ≠ T₁' ∧
      z = 1 / T₂ ^ 2 + (0:ℝ) ^ 2 * (T₁ / T₂) ∧
      z = 1 / T₂' ^ 2 + (0:ℝ) ^ 2 * (T₁' / T₂') := by
  have hs : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
  have e1 : (1 / Real.sqrt z) ^ 2 = 1 / z := by
    rw [div_pow, one_pow, Real.sq_sqrt hz.le]
  have e2 : 1 / (1 / Real.sqrt z) ^ 2 = z := by
    rw [e1, one_div_one_div]
  refine ⟨1, 1 / Real.sqrt z, 2, 1 / Real.sqrt z, one_pos,
    one_div_pos.mpr hs, by norm_num, one_div_pos.mpr hs, by norm_num, ?_, ?_⟩
  · simp only [zero_pow (show (2:ℕ) ≠ 0 by norm_num), zero_mul, add_zero]
    exact e2.symm
  · simp only [zero_pow (show (2:ℕ) ≠ 0 by norm_num), zero_mul, add_zero]
    exact e2.symm

end

end FormalChem.SpectroscopyAndPhotochemistry
