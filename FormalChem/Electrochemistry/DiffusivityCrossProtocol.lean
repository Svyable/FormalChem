module

public import FormalChem.Electrochemistry.CottrellResponse
public import Chemlib.Electrochemistry.RotatingDisk
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
# CHEM-041 — Cottrell × Levich cross-protocol identification

Registry row `CHEM-041` ("Cottrell × Levich cross-protocol identification",
Chemistry Molecules registry, snapshot 2026-12-31, registry
`Svyable/lightcone` @ `fd9f67b1`, status `proposed`) pins the target:

> Normalize planar current coefficient A=cb·D^(1/2) and independent rotating
> disk coefficient B=cb·D^(2/3) by known positive geometry, viscosity and
> constants. D=(B/A)^6 and cb=A/√D, positive pair uniquely determined. If
> relative normalized ratio uncertainty δ gives a certified positive
> interval, exponent six propagates endpoint bounds exactly.

Hypotheses (registry): benign inert-tracer analytical electrochemistry, same
positive `D` and bulk concentration, ideal independent hydrodynamic/planar
models with calibrated prefactors.

Falsifier (registry): A alone invariant under D↦4D, cb↦cb/2; B alone under
D↦8D, cb↦cb/4. Unknown independent gains defeat joint identification.

## Spec reading (recorded explicitly)

The registry's δ clause is one sentence; it is formalized here as two exact
statements, which together are its content: (i) a certified ratio interval
`[rlo, rhi]` with `0 < rlo` propagates through the sixth power to the exact
diffusivity interval `[rlo^6, rhi^6]`, and the sixth-power map sends the
ratio interval *onto* the diffusivity interval (endpoint bounds are
attained, no slack); (ii) a relative ratio uncertainty δ (`0 ≤ δ < 1`)
propagates to the exact relative endpoint factors `(1−δ)^6` and `(1+δ)^6`
on `D`.  No other reading of the clause is used.

## Physical scope and modeling assumptions

Every physical assumption is an explicit hypothesis of the theorems below;
nothing is smuggled into definitions.

* `cb, D > 0` (same bulk concentration and diffusivity in both protocols).
* The two *normalized* coefficient relations are the named hypotheses
  `hA : A = cb * √D` (Cottrell, exponent 1/2) and
  `hB : B = cb * D ^ (2/3 : ℝ)` (Levich, exponent 2/3).  They are
  **modeling assumptions**, not derived here from the transport equations.
* The normalization itself is certified against the native forward
  definitions in §5: the native `cottrellCoefficient` is a known positive
  prefactor times `cb * √D`, and the native `levichSlope` is a known
  positive prefactor times `cb * D ^ (2/3 : ℝ)`, so dividing the measured
  coefficients by those known prefactors yields exactly the `A` and `B`
  of the identification theorems.

Pinned native sources: `FormalChem.Electrochemistry.CottrellResponse`
(`cottrellCoefficient`, FormalChem/FormalChem @ `0f47d9e3`) and
`Chemlib.Electrochemistry.RotatingDisk` (`levichSlope`, `levich_plot`,
FormalChem/chemlib @ `2ffd3133`).

Attribution: Bard and Faulkner; Levich rotating-disk model.  Consumer:
reconcile two independent measurement instruments for transport inference.
Overlap (registry): not Warburg selective concentration CHEM-025
(different experiments and exponents), not electrochemical process
optimization.  This module certifies CHEM-041's claim only; CHEM-039
(current–charge consistency in the same Cottrell source file) is a
distinct claim and is not touched.
-/

@[expose] public section

namespace FormalChem.Electrochemistry.DiffusivityCrossProtocol

open Real

/-! ## §0. Auxiliary exact-power facts -/

/-- Powers of a real power: `(x ^ a) ^ n = x ^ (a * n)` for `x ≥ 0`. -/
private theorem rpow_pow_nat {x : ℝ} (hx : 0 ≤ x) (a : ℝ) (n : ℕ) :
    (x ^ a) ^ n = x ^ (a * (n : ℝ)) := by
  rw [← Real.rpow_natCast (x ^ a) n, ← Real.rpow_mul hx]

/-- Equal natural powers of nonnegative reals have equal bases. -/
private theorem pow_inj_on_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) {n : ℕ}
    (hn : n ≠ 0) (h : u ^ n = v ^ n) : u = v := by
  rcases lt_trichotomy u v with hlt | heq | hgt
  · exact absurd h (ne_of_lt (pow_lt_pow_left₀ hlt hu hn))
  · exact heq
  · exact absurd h.symm (ne_of_lt (pow_lt_pow_left₀ hgt hv hn))

/-- The sixth root of a positive diffusivity, and its three exact powers:
`s ^ 6 = D`, `√D = s ^ 3`, `D ^ (2/3 : ℝ) = s ^ 4`.  With `s` in hand every
identification identity below is monoid-power algebra. -/
private theorem sixthRoot_pow_six {D : ℝ} (hD : 0 < D) :
    (D ^ (1 / 6 : ℝ)) ^ 6 = D := by
  have h16 : (1 / 6 : ℝ) = ((6 : ℕ) : ℝ)⁻¹ := by norm_num
  rw [h16]
  exact Real.rpow_inv_natCast_pow hD.le (by norm_num)

private theorem sqrt_eq_sixthRoot_cube {D : ℝ} (hD : 0 < D) :
    √D = (D ^ (1 / 6 : ℝ)) ^ 3 := by
  rw [Real.sqrt_eq_iff_mul_self_eq hD.le (pow_nonneg (Real.rpow_nonneg hD.le _) 3)]
  have h := sixthRoot_pow_six hD
  calc D = (D ^ (1 / 6 : ℝ)) ^ 6 := h.symm
    _ = (D ^ (1 / 6 : ℝ)) ^ 3 * (D ^ (1 / 6 : ℝ)) ^ 3 := by ring

private theorem rpow_two_thirds_eq_sixthRoot_four {D : ℝ} (hD : 0 < D) :
    D ^ (2 / 3 : ℝ) = (D ^ (1 / 6 : ℝ)) ^ 4 := by
  rw [rpow_pow_nat hD.le (1 / 6 : ℝ) 4]
  norm_num

/-! ## §1. Joint identification: recovery of `D` and `cb`

Throughout, `A` and `B` are the *normalized* coefficients and the two
physical relations enter only as the named hypotheses `hA` and `hB`. -/

/-- The ratio of the two normalized coefficients is the sixth root of the
diffusivity: the `cb` factors cancel and `D ^ (2/3) / D ^ (1/2) = D ^ (1/6)`. -/
theorem ratio_eq_sixthRoot {A B cb D : ℝ} (hcb : 0 < cb) (hD : 0 < D)
    (hA : A = cb * √D) (hB : B = cb * D ^ (2 / 3 : ℝ)) :
    B / A = D ^ (1 / 6 : ℝ) := by
  set s := D ^ (1 / 6 : ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos hD _
  have hA' : A = cb * s ^ 3 := by rw [hA, sqrt_eq_sixthRoot_cube hD]
  have hB' : B = cb * s ^ 4 := by rw [hB, rpow_two_thirds_eq_sixthRoot_four hD]
  have h4 : s ^ 4 = s ^ 3 * s := by ring
  rw [hA', hB', h4, show cb * (s ^ 3 * s) = (cb * s ^ 3) * s by ring,
    mul_div_cancel_left₀ _ (mul_ne_zero hcb.ne' (pow_ne_zero 3 hs.ne'))]

/-- **Diffusivity recovery (registry headline).** `D = (B / A) ^ 6`. -/
theorem diffusivity_recovery {A B cb D : ℝ} (hcb : 0 < cb) (hD : 0 < D)
    (hA : A = cb * √D) (hB : B = cb * D ^ (2 / 3 : ℝ)) :
    (B / A) ^ 6 = D := by
  rw [ratio_eq_sixthRoot hcb hD hA hB]
  exact sixthRoot_pow_six hD

/-- The square root of the diffusivity is the cube of the measured ratio. -/
theorem sqrt_eq_ratio_cube {A B cb D : ℝ} (hcb : 0 < cb) (hD : 0 < D)
    (hA : A = cb * √D) (hB : B = cb * D ^ (2 / 3 : ℝ)) :
    √D = (B / A) ^ 3 := by
  rw [ratio_eq_sixthRoot hcb hD hA hB]
  exact sqrt_eq_sixthRoot_cube hD

/-- **Concentration recovery (registry headline).** `cb = A / √D`, and
equivalently `cb = A / (B / A) ^ 3` in measured quantities only. -/
theorem concentration_recovery {A B cb D : ℝ} (hcb : 0 < cb) (hD : 0 < D)
    (hA : A = cb * √D) (hB : B = cb * D ^ (2 / 3 : ℝ)) :
    cb = A / √D ∧ cb = A / (B / A) ^ 3 := by
  have h1 : cb = A / √D := by
    rw [hA]
    exact (mul_div_cancel_right₀ cb (Real.sqrt_pos.mpr hD).ne').symm
  refine ⟨h1, ?_⟩
  rw [← sqrt_eq_ratio_cube hcb hD hA hB]
  exact h1

/-- **Uniqueness (registry: "positive pair uniquely determined").** Any
positive pair `(cb', D')` reproducing the same two normalized coefficients
equals `(cb, D)`. -/
theorem cross_protocol_unique {A B cb D : ℝ} (hcb : 0 < cb) (hD : 0 < D)
    (hA : A = cb * √D) (hB : B = cb * D ^ (2 / 3 : ℝ))
    {cb' D' : ℝ} (hcb' : 0 < cb') (hD' : 0 < D')
    (hA' : A = cb' * √D') (hB' : B = cb' * D' ^ (2 / 3 : ℝ)) :
    cb' = cb ∧ D' = D := by
  have hD'eq : D' = D := by
    have h1 := diffusivity_recovery hcb' hD' hA' hB'
    have h2 := diffusivity_recovery hcb hD hA hB
    rw [← h1, ← h2]
  have hcb'eq : cb' = cb := by
    have h1 := (concentration_recovery hcb' hD' hA' hB').1
    have h2 := (concentration_recovery hcb hD hA hB).1
    rw [h1, hD'eq, ← h2]
  exact ⟨hcb'eq, hD'eq⟩

/-! ## §2. Exact propagation of ratio uncertainty through the sixth power -/

/-- The sixth-power map sends a nonnegative ratio interval *onto* the
interval of sixth powers: endpoint bounds are attained, with no slack. -/
theorem sixth_power_image_Icc {rlo rhi : ℝ} (hrlo : 0 ≤ rlo) (h : rlo ≤ rhi) :
    (fun x : ℝ => x ^ 6) '' Set.Icc rlo rhi = Set.Icc (rlo ^ 6) (rhi ^ 6) := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact ⟨pow_le_pow_left₀ hrlo hx.1 6, pow_le_pow_left₀ (hrlo.trans hx.1) hx.2 6⟩
  · exact intermediate_value_Icc h (continuous_pow 6).continuousOn

/-- A certified positive ratio interval propagates exactly to a diffusivity
interval: `rlo ≤ B / A ≤ rhi` gives `rlo ^ 6 ≤ D ≤ rhi ^ 6`. -/
theorem diffusivity_mem_interval {A B cb D : ℝ} (hcb : 0 < cb) (hD : 0 < D)
    (hA : A = cb * √D) (hB : B = cb * D ^ (2 / 3 : ℝ))
    {rlo rhi : ℝ} (hrlo : 0 < rlo) (h1 : rlo ≤ B / A) (h2 : B / A ≤ rhi) :
    rlo ^ 6 ≤ D ∧ D ≤ rhi ^ 6 := by
  have hD_eq := diffusivity_recovery hcb hD hA hB
  refine ⟨?_, ?_⟩
  · rw [← hD_eq]; exact pow_le_pow_left₀ hrlo.le h1 6
  · rw [← hD_eq]; exact pow_le_pow_left₀ (hrlo.le.trans h1) h2 6

/-- **Relative endpoint propagation (the registry δ clause).** If a
measured ratio `r'` is certified within relative error `δ` (`0 ≤ δ < 1`) of
the true ratio `B / A`, then `r' ^ 6` lies between the exact relative
endpoint multiples `(1 − δ) ^ 6 * D` and `(1 + δ) ^ 6 * D`. -/
theorem diffusivity_relative_interval {A B cb D : ℝ} (hcb : 0 < cb) (hD : 0 < D)
    (hA : A = cb * √D) (hB : B = cb * D ^ (2 / 3 : ℝ))
    {r' δ : ℝ} (_hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (h1 : (1 - δ) * (B / A) ≤ r') (h2 : r' ≤ (1 + δ) * (B / A)) :
    (1 - δ) ^ 6 * D ≤ r' ^ 6 ∧ r' ^ 6 ≤ (1 + δ) ^ 6 * D := by
  have hratio : 0 < B / A := by
    rw [ratio_eq_sixthRoot hcb hD hA hB]
    exact Real.rpow_pos_of_pos hD _
  have hD_eq := diffusivity_recovery hcb hD hA hB
  have hsub : (0 : ℝ) ≤ 1 - δ := by linarith
  refine ⟨?_, ?_⟩
  · have h := pow_le_pow_left₀ (mul_nonneg hsub hratio.le) h1 6
    rw [mul_pow] at h
    exact hD_eq ▸ h
  · have hr' : 0 ≤ r' := le_trans (mul_nonneg hsub hratio.le) h1
    have h := pow_le_pow_left₀ hr' h2 6
    rw [mul_pow] at h
    exact hD_eq ▸ h

/-! ## §3. Falsifier controls: single protocols and unknown gains

Each registry falsifier clause is a theorem: the stated alternative pair is
positive, distinct, and reproduces the single coefficient exactly. -/

/-- The key exact value behind the Levich falsifier:
`(8 * D) ^ (2/3 : ℝ) = 4 * D ^ (2/3 : ℝ)`, proved by cubing both sides. -/
private theorem rpow_two_thirds_eight_mul {D : ℝ} (hD : 0 < D) :
    (8 * D) ^ (2 / 3 : ℝ) = 4 * D ^ (2 / 3 : ℝ) := by
  have h8D : 0 < 8 * D := by positivity
  apply pow_inj_on_nonneg (Real.rpow_nonneg h8D.le _) (by positivity)
    (show (3 : ℕ) ≠ 0 by norm_num)
  have e1 : ((8 * D) ^ (2 / 3 : ℝ)) ^ 3 = (8 * D) ^ 2 := by
    rw [rpow_pow_nat h8D.le (2 / 3 : ℝ) 3,
      show (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have e2 : (4 * D ^ (2 / 3 : ℝ)) ^ 3 = (8 * D) ^ 2 := by
    rw [mul_pow, rpow_pow_nat hD.le (2 / 3 : ℝ) 3,
      show (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    ring
  rw [e1, e2]

/-- **Falsifier, Cottrell alone.** The pair `(cb / 2, 4 * D)` is positive,
distinct from `(cb, D)`, and gives the same Cottrell coefficient `A`:
`A` alone does not identify the pair. -/
theorem cottrell_alone_ambiguous {A cb D : ℝ} (hcb : 0 < cb) (hD : 0 < D)
    (hA : A = cb * √D) :
    ∃ cb' D' : ℝ, cb' ≠ cb ∧ D' ≠ D ∧ 0 < cb' ∧ 0 < D' ∧ cb' * √D' = A := by
  have hsqrt4 : √(4 * D) = 2 * √D := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) D,
      show (4 : ℝ) = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨cb / 2, 4 * D, ?_, ?_, by positivity, by positivity, ?_⟩
  · intro h
    have h2 : cb = 0 := by linarith [hcb]
    exact hcb.ne' h2
  · intro h
    have h3 : (3 : ℝ) * D = 0 := by linarith
    exact hD.ne' (by linarith [mul_eq_zero.mp h3])
  · rw [hsqrt4, hA]; ring

/-- **Falsifier, Levich alone.** The pair `(cb / 4, 8 * D)` is positive,
distinct from `(cb, D)`, and gives the same Levich coefficient `B`:
`B` alone does not identify the pair. -/
theorem levich_alone_ambiguous {B cb D : ℝ} (hcb : 0 < cb) (hD : 0 < D)
    (hB : B = cb * D ^ (2 / 3 : ℝ)) :
    ∃ cb' D' : ℝ, cb' ≠ cb ∧ D' ≠ D ∧ 0 < cb' ∧ 0 < D' ∧
      cb' * D' ^ (2 / 3 : ℝ) = B := by
  refine ⟨cb / 4, 8 * D, ?_, ?_, by positivity, by positivity, ?_⟩
  · intro h
    have h2 : cb = 0 := by linarith [hcb]
    exact hcb.ne' h2
  · intro h
    have _h2 : (8 : ℝ) * D = D := h
    have h3 : (7 : ℝ) * D = 0 := by linarith
    exact hD.ne' (by linarith [mul_eq_zero.mp h3])
  · rw [rpow_two_thirds_eight_mul hD, hB]; ring

/-- **Falsifier, unknown independent gains.** If the two coefficients are
measured through unknown gains `p, q > 0` with `q ≠ p`, the naive recovery
`(q * B / (p * A)) ^ 6` equals `(q / p) ^ 6 * D`, not `D`: joint
identification is defeated. -/
theorem unknown_gains_defeat {A B cb D : ℝ} (hcb : 0 < cb) (hD : 0 < D)
    (hA : A = cb * √D) (hB : B = cb * D ^ (2 / 3 : ℝ))
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : q ≠ p) :
    (q * B / (p * A)) ^ 6 = (q / p) ^ 6 * D ∧ (q * B / (p * A)) ^ 6 ≠ D := by
  have hApos : 0 < A := hA ▸ mul_pos hcb (Real.sqrt_pos.mpr hD)
  have hBpos : 0 < B := hB ▸ mul_pos hcb (Real.rpow_pos_of_pos hD _)
  have e : q * B / (p * A) = (q / p) * (B / A) := by
    field_simp [hp.ne', hApos.ne']
  have hmain : (q * B / (p * A)) ^ 6 = (q / p) ^ 6 * D := by
    rw [e, mul_pow, diffusivity_recovery hcb hD hA hB]
  refine ⟨hmain, ?_⟩
  intro hbad
  rw [hmain] at hbad
  have hqp : (q / p) ^ 6 = 1 := by
    have h := mul_right_cancel₀ hD.ne' (show (q / p) ^ 6 * D = 1 * D by
      rw [one_mul]; exact hbad)
    exact h
  have hqp1 : q / p = 1 :=
    (pow_eq_one_iff_of_nonneg (div_pos hq hp).le (show (6 : ℕ) ≠ 0 by norm_num)).mp hqp
  exact hpq (by
    have h := (div_eq_one_iff_eq hp.ne').mp hqp1
    exact h)

/-! ## §4. Native normalization: the registry's "known positive prefactors"

The identification theorems consume *normalized* coefficients.  The two
native forward definitions differ from the normalized forms exactly by the
known positive prefactors the registry names (geometry, viscosity and
constants), so normalization is division by a known nonzero quantity. -/

/-- The native Cottrell coefficient is the known prefactor `n * F * Ae / √π`
times the normalized coefficient `cb * √D`. -/
theorem cottrellCoefficient_normalized (n F Ae cb D : ℝ) :
    CottrellResponse.cottrellCoefficient n F Ae cb D
      = (n * F * Ae / √π) * (cb * √D) := by
  unfold CottrellResponse.cottrellCoefficient
  ring

/-- The native Levich slope is the known prefactor
`(thicknessFactor a)⁻¹ * n * F * ν ^ (−1/6)` times the normalized
coefficient `cb * D ^ (2/3 : ℝ)`. -/
theorem levichSlope_normalized (a n F D nu bulk : ℝ) :
    Chemlib.Electrochemistry.RotatingDisk.levichSlope a n F D nu bulk
      = ((Chemlib.Electrochemistry.RotatingDisk.thicknessFactor a)⁻¹ * n * F
          * nu ^ (-1 / 6 : ℝ)) * (bulk * D ^ (2 / 3 : ℝ)) := by
  unfold Chemlib.Electrochemistry.RotatingDisk.levichSlope
  ring

/-- Positivity of the Levich thickness factor for positive shape parameter. -/
private theorem thicknessFactor_pos {a : ℝ} (ha : 0 < a) :
    0 < Chemlib.Electrochemistry.RotatingDisk.thicknessFactor a := by
  unfold Chemlib.Electrochemistry.RotatingDisk.thicknessFactor
    Chemlib.Electrochemistry.RotatingDisk.cubicIntegral
  exact mul_pos (Chemlib.Electrochemistry.RotatingDisk.thickness_pos one_pos)
    (Real.rpow_pos_of_pos (by positivity) _)

/-- **Native instantiation.** With the native coefficients divided by
their known positive prefactors, the recovered diffusivity is `D` and the
recovered concentration is `cb`: the identification theorems apply
verbatim to the native forward models. -/
theorem native_cross_protocol_recovery {n F Ae a nu cb D : ℝ}
    (hn : 0 < n) (hF : 0 < F) (hAe : 0 < Ae) (ha : 0 < a) (hnu : 0 < nu)
    (hcb : 0 < cb) (hD : 0 < D) :
    let A := CottrellResponse.cottrellCoefficient n F Ae cb D / (n * F * Ae / √π)
    let B := Chemlib.Electrochemistry.RotatingDisk.levichSlope a n F D nu cb
      / ((Chemlib.Electrochemistry.RotatingDisk.thicknessFactor a)⁻¹ * n * F
          * nu ^ (-1 / 6 : ℝ))
    (B / A) ^ 6 = D ∧ cb = A / √D := by
  have hK1 : (0 : ℝ) < n * F * Ae / √π :=
    div_pos (mul_pos (mul_pos hn hF) hAe) (Real.sqrt_pos.mpr Real.pi_pos)
  have hK2 : (0 : ℝ) < (Chemlib.Electrochemistry.RotatingDisk.thicknessFactor a)⁻¹
      * n * F * nu ^ (-1 / 6 : ℝ) :=
    mul_pos (mul_pos (mul_pos (inv_pos.mpr (thicknessFactor_pos ha)) hn) hF)
      (Real.rpow_pos_of_pos hnu _)
  have hA' : CottrellResponse.cottrellCoefficient n F Ae cb D / (n * F * Ae / √π)
      = cb * √D := by
    rw [cottrellCoefficient_normalized]
    exact mul_div_cancel_left₀ _ hK1.ne'
  have hB' : Chemlib.Electrochemistry.RotatingDisk.levichSlope a n F D nu cb
      / ((Chemlib.Electrochemistry.RotatingDisk.thicknessFactor a)⁻¹ * n * F
          * nu ^ (-1 / 6 : ℝ)) = cb * D ^ (2 / 3 : ℝ) := by
    rw [levichSlope_normalized]
    exact mul_div_cancel_left₀ _ hK2.ne'
  refine ⟨diffusivity_recovery hcb hD hA' hB', ?_⟩
  exact (concentration_recovery hcb hD hA' hB').1

end FormalChem.Electrochemistry.DiffusivityCrossProtocol
