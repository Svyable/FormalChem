module

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

/-!
# Warburg impedance × selective concentration probes (CHEM-025)

Registry row (lightcone `docs/elements/chemistry/chemistry.json` @ `fd9f67b1`,
status `proposed`), target verbatim:

"The ideal Warburg spectrum across frequencies identifies only the positive
combination of 1/(cO√DO) and 1/(cR√DR) (with known common prefactor); two
experiments with linearly independent reciprocal-concentration pairs determine
both reciprocal square-root diffusivities."

Hypotheses (registry): positive known concentrations, positive constant
diffusivities unchanged across experiments, known Nernst/Faradaic prefactor,
semi-infinite planar ideal model.
Falsifier (registry): at fixed cO = cR = 1, reciprocal square-root pairs
(1, 2) and (2, 1) produce identical entire frequency response.
Destination: `FormalChem.Electrochemistry.WarburgIdentification`.
Consumer: distinguish oxidized/reduced species transport from impedance data.

## How the native forward law enters

The pinned native source (`FormalChem/FormalChem` @ `0f47d9e3`,
`FormalChem/Electrochemistry/WarburgImpedance.lean`) defines

* `coefficient m = (R·T)/(n²·F²·A·√2) * (1/(C·√D) + 1/(Cred·√Dred))`,
* `impedance m ω = (coefficient m / √ω) * (1 - I)`, with real part
  `coefficient m / √ω` and imaginary part `-(coefficient m / √ω)`.

Per the estate pattern, that physical law enters this leaf **only** through
its algebraic shape, with the instantiation

* `P := R·T/(n²·F²·A·√2)` — the known common prefactor,
* `a := 1/cO`, `b := 1/cR` — reciprocal concentrations,
* `u := 1/√DO`, `v := 1/√DR` — reciprocal square-root diffusivities,

under which `coefficient m = P * warburgCombination a b u v` is the ring
identity recorded in `coefficient_bracket_eq_combination` below, and
`impedance m ω = warburgSpectrum P (warburgCombination a b u v) ω` by the
native `impedance` definition. A thin instantiation corollary against the
native `ModelAssumptions` structure can be added at landing; no physical
claim beyond the ideal model is made here.
-/

@[expose] public section

namespace FormalChem.Electrochemistry

open Complex

/-- The single combination of reciprocal square-root diffusivities that the
ideal Warburg spectrum sees: `a * u + b * v`, where `a = 1/cO`, `b = 1/cR`
are reciprocal concentrations and `u = 1/√DO`, `v = 1/√DR`. -/
def warburgCombination (a b u v : ℝ) : ℝ := a * u + b * v

/-- The ideal Warburg spectrum at angular frequency `ω`, as a function of the
known common prefactor `P` and the combination `S`: the native shape
`(P * S / √ω) * (1 - I)`. -/
noncomputable def warburgSpectrum (P S ω : ℝ) : ℂ := ((P * S / √ω : ℝ) : ℂ) * (1 - I)

/-- The spectrum of one experiment with reciprocal concentrations `a, b` and
reciprocal square-root diffusivities `u, v`. -/
noncomputable def experimentSpectrum (P a b u v ω : ℝ) : ℂ :=
  warburgSpectrum P (warburgCombination a b u v) ω

/-- The native coefficient's bracket `1/(C·√D) + 1/(Cred·√Dred)` is exactly
the combination at reciprocal concentrations and reciprocal square-root
diffusivities. Pure algebra; no positivity needed. -/
theorem coefficient_bracket_eq_combination (C Cred D Dred : ℝ) :
    1 / (C * √D) + 1 / (Cred * √Dred)
      = warburgCombination (1 / C) (1 / Cred) (1 / √D) (1 / √Dred) := by
  simp only [warburgCombination, one_div, mul_inv]

/-- The combination is positive under the registry hypotheses. -/
theorem combination_pos {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hv : 0 < v) : 0 < warburgCombination a b u v :=
  add_pos (mul_pos ha hu) (mul_pos hb hv)

/-- Real part of the spectrum: `P * S / √ω`. -/
theorem spectrum_re (P S ω : ℝ) : (warburgSpectrum P S ω).re = P * S / √ω := by
  simp [warburgSpectrum, Complex.mul_re, Complex.mul_im]

/-- Factorization, forward direction: the entire frequency response depends
on the diffusivities only through the single combination. -/
theorem spectrum_eq_of_combination_eq {P a b u v u' v' : ℝ}
    (h : warburgCombination a b u v = warburgCombination a b u' v') (ω : ℝ) :
    experimentSpectrum P a b u v ω = experimentSpectrum P a b u' v' ω := by
  rw [experimentSpectrum, experimentSpectrum, h]

/-- Factorization, reverse direction: with known nonzero prefactor, the
spectrum at any single positive frequency already determines the
combination. -/
theorem combination_eq_of_spectrum_eq {P a b u v u' v' ω : ℝ}
    (hP : 0 < P) (hω : 0 < ω)
    (h : experimentSpectrum P a b u v ω = experimentSpectrum P a b u' v' ω) :
    warburgCombination a b u v = warburgCombination a b u' v' := by
  have hre : (experimentSpectrum P a b u v ω).re
      = (experimentSpectrum P a b u' v' ω).re := by rw [h]
  rw [experimentSpectrum, experimentSpectrum, spectrum_re, spectrum_re] at hre
  have hsqrt : (√ω : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hω).ne'
  field_simp at hre
  exact hre

/-- The spectrum identifies exactly the combination: for known positive
prefactor and any positive frequency, spectral equality is equivalent to
equality of the combinations. -/
theorem spectrum_eq_iff_combination_eq {P a b u v u' v' ω : ℝ}
    (hP : 0 < P) (hω : 0 < ω) :
    experimentSpectrum P a b u v ω = experimentSpectrum P a b u' v' ω ↔
      warburgCombination a b u v = warburgCombination a b u' v' :=
  ⟨combination_eq_of_spectrum_eq hP hω,
   fun h => spectrum_eq_of_combination_eq h ω⟩

/-- The registry falsifier: at `cO = cR = 1` (so `a = b = 1`), the
reciprocal square-root pairs `(1, 2)` and `(2, 1)` are distinct, both
positive, have the same combination `3`, and produce identical spectra at
every frequency and every prefactor. -/
theorem warburg_falsifier (P : ℝ) :
    warburgCombination 1 1 1 2 = warburgCombination 1 1 2 1 ∧
    ((1 : ℝ), (2 : ℝ)) ≠ (2, 1) ∧
    ∀ ω : ℝ, experimentSpectrum P 1 1 1 2 ω
      = experimentSpectrum P 1 1 2 1 ω := by
  refine ⟨by norm_num [warburgCombination],
    fun h => (by norm_num : (1 : ℝ) ≠ 2) (congrArg Prod.fst h), fun ω => ?_⟩
  exact spectrum_eq_of_combination_eq (by norm_num [warburgCombination]) ω

/-- One experiment never identifies the pair: for any positive reciprocal
concentrations and any positive pair `(u, v)`, the explicitly constructed
pair `(u + b·v/(2a), v/2)` is positive, distinct from `(u, v)`, and has the
same combination, hence the same entire spectrum. -/
theorem one_experiment_not_identified {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hv : 0 < v) :
    ∃ u' v', 0 < u' ∧ 0 < v' ∧ v' ≠ v ∧
      warburgCombination a b u' v' = warburgCombination a b u v := by
  have hterm : 0 < b * v / (2 * a) := by positivity
  refine ⟨u + b * v / (2 * a), v / 2, by linarith, by positivity, by linarith, ?_⟩
  unfold warburgCombination
  field_simp
  ring

/-- Two-experiment recovery of `u`: with `S₁, S₂` the combinations measured
in two experiments whose reciprocal-concentration pairs are linearly
independent (`a₁b₂ − a₂b₁ ≠ 0`), Cramer's rule gives
`u = (S₁b₂ − S₂b₁)/(a₁b₂ − a₂b₁)`. -/
theorem recovery_u {a₁ b₁ a₂ b₂ S₁ S₂ u v : ℝ}
    (hΔ : a₁ * b₂ - a₂ * b₁ ≠ 0)
    (h₁ : S₁ = a₁ * u + b₁ * v) (h₂ : S₂ = a₂ * u + b₂ * v) :
    u = (S₁ * b₂ - S₂ * b₁) / (a₁ * b₂ - a₂ * b₁) := by
  rw [eq_div_iff hΔ]
  linear_combination b₁ * h₂ - b₂ * h₁

/-- Two-experiment recovery of `v`: `v = (a₁S₂ − a₂S₁)/(a₁b₂ − a₂b₁)`. -/
theorem recovery_v {a₁ b₁ a₂ b₂ S₁ S₂ u v : ℝ}
    (hΔ : a₁ * b₂ - a₂ * b₁ ≠ 0)
    (h₁ : S₁ = a₁ * u + b₁ * v) (h₂ : S₂ = a₂ * u + b₂ * v) :
    v = (a₁ * S₂ - a₂ * S₁) / (a₁ * b₂ - a₂ * b₁) := by
  rw [eq_div_iff hΔ]
  linear_combination a₂ * h₁ - a₁ * h₂

/-- Two-experiment uniqueness: any pair matching both measured combinations
of a linearly independent probe pair equals the true pair. -/
theorem two_experiment_unique {a₁ b₁ a₂ b₂ u v u' v' : ℝ}
    (hΔ : a₁ * b₂ - a₂ * b₁ ≠ 0)
    (h₁ : a₁ * u' + b₁ * v' = a₁ * u + b₁ * v)
    (h₂ : a₂ * u' + b₂ * v' = a₂ * u + b₂ * v) :
    u' = u ∧ v' = v := by
  constructor
  · have h : (u' - u) * (a₁ * b₂ - a₂ * b₁) = 0 := by
      linear_combination b₂ * h₁ - b₁ * h₂
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · exact absurd h hΔ
  · have h : (v' - v) * (a₁ * b₂ - a₂ * b₁) = 0 := by
      linear_combination a₁ * h₂ - a₂ * h₁
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · exact absurd h hΔ

/-- The two-experiment recovery in concentration coordinates: reciprocal
concentrations `1/cOᵢ, 1/cRᵢ`, linear independence
`(1/cO₁)(1/cR₂) − (1/cO₂)(1/cR₁) ≠ 0`, and both reciprocal square-root
diffusivities are determined by the displayed formulas. -/
theorem two_experiment_recovery_conc {cO₁ cR₁ cO₂ cR₂ S₁ S₂ u v : ℝ}
    (hΔ : (1 / cO₁) * (1 / cR₂) - (1 / cO₂) * (1 / cR₁) ≠ 0)
    (h₁ : S₁ = (1 / cO₁) * u + (1 / cR₁) * v)
    (h₂ : S₂ = (1 / cO₂) * u + (1 / cR₂) * v) :
    u = (S₁ * (1 / cR₂) - S₂ * (1 / cR₁))
          / ((1 / cO₁) * (1 / cR₂) - (1 / cO₂) * (1 / cR₁)) ∧
    v = ((1 / cO₁) * S₂ - (1 / cO₂) * S₁)
          / ((1 / cO₁) * (1 / cR₂) - (1 / cO₂) * (1 / cR₁)) :=
  ⟨recovery_u hΔ h₁ h₂, recovery_v hΔ h₁ h₂⟩

end FormalChem.Electrochemistry
