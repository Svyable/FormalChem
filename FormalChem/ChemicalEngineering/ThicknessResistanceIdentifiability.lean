module

public import FormalChem.ChemicalEngineering.FilmInterfacialResistance

/-!
# Identification by controlled film thickness

For the existing passive two-film law, fix the diffusion coefficients,
Henry pressure slope, and kinetic resistance while varying film thickness.
For a nonzero flux the observed bulk driving force divided by flux equals
the total gas-basis resistance. Vary the two film thicknesses independently
from a baseline to recover the two resistance slopes and the interface
intercept, without observing either interface coordinate.

## Physical Scope

- Constant diffusion coefficients, Henry slope, and interface resistance
  across the trials; independent positive film thickness settings.
- Steady signed common flux and nonzero driving force in measurements.
- The error theorem concerns absolute error in the inferred total
  resistance, not absolute error in raw flux.
- Fixing one thickness can confound that film's resistance with the
  interface resistance. These claims are for the linear passive model,
  not reaction-enhanced or nonlinear interfacial kinetics.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.FilmTheory

noncomputable section

/-- Linear total resistance as a function of the controlled thicknesses. -/
def thicknessResistance (a b R lG lL : ℝ) : ℝ :=
  a * lG + b * lL + R

/-- Converting the existing conductances to diffusion coefficients divided
by thickness gives precisely the affine total-resistance model. -/
theorem resistiveTotal_thickness {DG DL m R lG lL : ℝ}
    (hDG : DG ≠ 0) (hDL : DL ≠ 0) (hG : lG ≠ 0) (hL : lL ≠ 0) :
    resistiveTotal (DG / lG) (DL / lL) m R =
      thicknessResistance (1 / DG) (m / DL) R lG lL := by
  unfold resistiveTotal gasResistance liquidResistance thicknessResistance
  field_simp [hDG, hDL, hG, hL]
  <;> ring

/-- The observed driving force divided by a nonzero flux equals the
controlled affine resistance, by the native signed balance law. -/
theorem ResistiveInterface.thickness_measurement
    {DG DL m R lG lL pG cL ci pi N : ℝ}
    (hDG : DG ≠ 0) (hDL : DL ≠ 0) (hG : lG ≠ 0) (hL : lL ≠ 0)
    (hN : N ≠ 0)
    (s : ResistiveInterface (DG / lG) (DL / lL) m R pG cL ci pi N) :
    (pG - m * cL) / N =
      thicknessResistance (1 / DG) (m / DL) R lG lL := by
  apply (div_eq_iff hN).2
  rw [← resistiveTotal_thickness hDG hDL hG hL]
  exact s.pressure_balance (div_ne_zero hDG hG) (div_ne_zero hDL hL)

/-- Three bulk experiments: baseline, vary the gas film alone, then vary
the liquid film alone. Their resistance differences recover all parameters. -/
theorem thickness_recovery {a b R x y u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (thicknessResistance a b R (x + u) y - thicknessResistance a b R x y) / u = a ∧
    (thicknessResistance a b R x (y + v) - thicknessResistance a b R x y) / v = b ∧
    thicknessResistance a b R x y - a * x - b * y = R := by
  constructor
  · apply (div_eq_iff hu).2
    unfold thicknessResistance
    ring
  · constructor
    · apply (div_eq_iff hv).2
      unfold thicknessResistance
      ring
    · unfold thicknessResistance
      ring

/-- Under independent nonzero thickness changes, three total-resistance
measurements distinguish every pair of slope/intercept triples. -/
theorem thickness_three_observations_injective
    {a b R a' b' R' x y u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h0 : thicknessResistance a b R x y = thicknessResistance a' b' R' x y)
    (hG : thicknessResistance a b R (x + u) y = thicknessResistance a' b' R' (x + u) y)
    (hL : thicknessResistance a b R x (y + v) = thicknessResistance a' b' R' x (y + v)) :
    a = a' ∧ b = b' ∧ R = R' := by
  have h := thickness_recovery (a := a) (b := b) (R := R) (x := x) (y := y) hu hv
  have h' := thickness_recovery (a := a') (b := b') (R := R') (x := x) (y := y) hu hv
  rw [h0, hG, hL] at h
  have ha := h.1.symm.trans h'.1
  have hb := h.2.1.symm.trans h'.2.1
  refine ⟨ha, hb, ?_⟩
  rw [ha, hb] at h0
  unfold thicknessResistance at h0
  linarith

/-- If the liquid thickness stays fixed, moving resistance between that
film and the interface is observationally invisible at all gas thicknesses. -/
theorem thickness_fixed_liquid (a b R y t : ℝ) (x : ℝ) :
    thicknessResistance a (b + t) (R - t * y) x y =
      thicknessResistance a b R x y := by
  unfold thicknessResistance
  ring

/-- Two settings have an explicit shared null direction
to both resistance measurements. No positivity is imposed on this direction. -/
theorem thickness_two_probe_direction (x₀ y₀ x₁ y₁ : ℝ) :
    thicknessResistance (y₁ - y₀) (x₀ - x₁)
      (-(y₁ - y₀) * x₀ - (x₀ - x₁) * y₀) x₀ y₀ = 0 ∧
    thicknessResistance (y₁ - y₀) (x₀ - x₁)
      (-(y₁ - y₀) * x₀ - (x₀ - x₁) * y₀) x₁ y₁ = 0 := by
  unfold thicknessResistance
  constructor <;> ring

/-- Distinct thickness pairs give a nonzero null direction. -/
theorem thickness_two_probe_direction_nonzero {x₀ y₀ x₁ y₁ : ℝ}
    (h : x₀ ≠ x₁ ∨ y₀ ≠ y₁) : y₁ - y₀ ≠ 0 ∨ x₀ - x₁ ≠ 0 := by
  rcases h with hx | hy
  · exact Or.inr (sub_ne_zero.mpr hx)
  · exact Or.inl (sub_ne_zero.mpr hy.symm)

/-- A physically passive ambiguity survives arbitrary variation of only
the gas thickness, at liquid thickness one. -/
theorem thickness_ambiguity (x : ℝ) :
    thicknessResistance 1 1 1 x 1 =
      thicknessResistance 1 (3 / 2) (1 / 2) x 1 := by
  unfold thicknessResistance
  ring

/-- The intercept error produced by the three measured resistance errors.
Here u and v are the signed changes in the controlled thicknesses. -/
def thicknessInterceptError (x y u v e₀ eG eL : ℝ) : ℝ :=
  e₀ - x * ((eG - e₀) / u) - y * ((eL - e₀) / v)

/-- An equivalent expression exhibiting the three exact error coefficients. -/
theorem thicknessInterceptError_eq {x y u v e₀ eG eL : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    thicknessInterceptError x y u v e₀ eG eL =
      (1 + x / u + y / v) * e₀ - (x / u) * eG - (y / v) * eL := by
  unfold thicknessInterceptError
  field_simp [hu, hv]
  <;> ring

/-- Sharp worst-case intercept error for bounded independent readout errors
in resistance units and positive thickness increments. -/
theorem thicknessInterceptError_bound {x y u v e₀ eG eL ε : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 < u) (hv : 0 < v)
    (h₀ : |e₀| ≤ ε) (hG : |eG| ≤ ε) (hL : |eL| ≤ ε) :
    |thicknessInterceptError x y u v e₀ eG eL| ≤
      (1 + 2 * (x / u + y / v)) * ε := by
  rw [thicknessInterceptError_eq hu.ne' hv.ne']
  have hu' := div_nonneg hx hu.le
  have hv' := div_nonneg hy hv.le
  have hc : 0 ≤ 1 + x / u + y / v := by linarith
  have h0 := abs_le.mp h₀
  have hG' := abs_le.mp hG
  have hL' := abs_le.mp hL
  apply abs_le.mpr
  constructor <;> nlinarith only [
    mul_le_mul_of_nonneg_left h0.1 hc,
    mul_le_mul_of_nonneg_left h0.2 hc,
    mul_le_mul_of_nonneg_left hG'.1 hu',
    mul_le_mul_of_nonneg_left hG'.2 hu',
    mul_le_mul_of_nonneg_left hL'.1 hv',
    mul_le_mul_of_nonneg_left hL'.2 hv']

/-- The bound is attained by opposite-signed baseline and perturbed errors. -/
theorem thicknessInterceptError_attains {x y u v ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 < u) (hv : 0 < v) (hε : 0 ≤ ε) :
    |thicknessInterceptError x y u v ε (-ε) (-ε)| =
      (1 + 2 * (x / u + y / v)) * ε := by
  rw [thicknessInterceptError_eq hu.ne' hv.ne']
  have h : 0 ≤ (1 + 2 * (x / u + y / v)) * ε := by
    exact mul_nonneg (by positivity) hε
  rw [show (1 + x / u + y / v) * ε - x / u * (-ε) - y / v * (-ε) =
    (1 + 2 * (x / u + y / v)) * ε by ring, abs_of_nonneg h]

end
end FormalChem.ChemicalEngineering.FilmTheory
