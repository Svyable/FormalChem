module

public import FormalChem.AnalyticalChemistry.PhotometricErrorPropagation
public import Chemlib.Foundations.QuantityBridge
public import Chemlib.Foundations.DimensionalChemistry
public import Chemlib.Meta.Automation

/-!
# Dimensioned Beer–Lambert calibration and inversion

## Physical scope

The optical depth is the dimensionless natural logarithm of the incident-to-exit irradiance
ratio. The molar attenuation coefficient is in square metres per mole and the path length
in metres, with concentration in moles per cubic metre. The usual decadic absorbance differs
by the dimensionless factor `log 10`; a decadic molar absorptivity is multiplied by that factor
before use as a natural attenuation coefficient.

This module is an additive adapter to the homogeneous single-channel and finite spectral
models in `BeerLambert` and `PhotometricErrorPropagation`, using the existing coherent-unit
and quantity interfaces. See the reference to Ingle and Crouch, *Spectrochemical Analysis*
(1988), Ch. 2, in the photometric module.

## ModelAssumptions

- **Premises**: Positive path length and nonzero attenuation coefficient for single-channel
  inversion; positive incident irradiance and the existing homogeneous attenuation law
  for optical measurement; injective spectral matrix for multiple species.
- **Idealizations**: Constant coefficients within each path segment, linear absorption,
  additive species optical depths, no scattering, stray light or nonlinear response.
- **Validity regime**: Coherent multiplicative unit scales. The optical depth is dimensionless;
  physical passive attenuation has nonnegative concentration and coefficient.
- **Failure modes**: A zero path or zero coefficient yields no concentration information.
  Rank-deficient spectra need not identify the mixture, and total division at zero is not
  a physical inverse. Dimension typing alone does not correct incompatible units.
- **Algebraic results**: The forward quantity and scale identities hold even for signed
  real coordinates. No empirical calibration accuracy or noise model is asserted.
-/

@[expose] public section

namespace FormalChem.AnalyticalChemistry.BeerLambert

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.QuantityBridge
open Matrix
open scoped Matrix

noncomputable section

/-- Natural molar attenuation coefficient, with square-length per amount dimension. -/
abbrev MolarAttenuation : Dimension :=
  Chemlib.Foundations.DimensionalChemistry.MolarAbsorptivity

/-- The product of path length, molar attenuation and concentration is dimensionless. -/
theorem path_attenuation_concentration_dim :
    (base .length + MolarAttenuation) + Concentration = Dimensionless := by
  dim_eq

/-- Dividing optical depth by path length times molar attenuation gives concentration. -/
theorem opticalDepth_inverse_dim :
    Dimensionless - (base .length + MolarAttenuation) = Concentration := by
  dim_eq

/-- Natural optical depth from the upstream decadic primitive, with explicit conversion. -/
def opticalDepthQ (l : Quantity (base .length)) (e : Quantity MolarAttenuation)
    (c : Quantity Concentration) : Quantity Dimensionless :=
  (Real.log 10) • Chemlib.Foundations.DimensionalChemistry.beerLambert
    ((Real.log 10)⁻¹ • e) l c

/-- The numerical optical depth is exactly length times coefficient times concentration. -/
theorem opticalDepthQ_value (l : Quantity (base .length)) (e : Quantity MolarAttenuation)
    (c : Quantity Concentration) :
    (opticalDepthQ l e c).value = l.value * e.value * c.value := by
  have ht : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  change Real.log 10 * (((Real.log 10)⁻¹ * e.value) * l.value * c.value) = _
  calc
    _ = (Real.log 10 * (Real.log 10)⁻¹) * (l.value * e.value * c.value) := by ring
    _ = _ := by rw [mul_inv_cancel₀ ht, one_mul]

/-- The same optical depth is obtained in any common coherent unit system. -/
theorem opticalDepthQ_in_units (u : UnitScale) (l : Quantity (base .length))
    (e : Quantity MolarAttenuation) (c : Quantity Concentration) :
    (opticalDepthQ l e c).value = toUnits u l * toUnits u e * toUnits u c := by
  have ht : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [← toUnits_dimensionless u (opticalDepthQ l e c)]
  change toUnits u ((Real.log 10) • Quantity.cast (by dim_eq)
    (((Real.log 10)⁻¹ • e) * l * c) : Quantity Dimensionless) = _
  rw [toUnits_smul, toUnits_cast, toUnits_mul, toUnits_mul, toUnits_smul]
  calc
    _ = (Real.log 10 * (Real.log 10)⁻¹) * (toUnits u l * toUnits u e * toUnits u c) := by ring
    _ = _ := by rw [mul_inv_cancel₀ ht, one_mul]

/-- For two consecutive homogeneous segments, optical depths add. -/
theorem opticalDepthQ_add_path (l₁ l₂ : Quantity (base .length))
    (e : Quantity MolarAttenuation) (c : Quantity Concentration) :
    opticalDepthQ (l₁ + l₂) e c = opticalDepthQ l₁ e c + opticalDepthQ l₂ e c := by
  apply Quantity.ext
  simp only [opticalDepthQ_value, Quantity.add_value]
  ring

/-- Decadic absorbance from a natural optical depth, with a dimensionless conversion factor. -/
def decadicAbsorbanceQ (l : Quantity (base .length)) (e : Quantity MolarAttenuation)
    (c : Quantity Concentration) : Quantity Dimensionless :=
  (Real.log 10)⁻¹ • opticalDepthQ l e c

/-- The natural coefficient corresponding to a decadic coefficient gives the decadic law. -/
theorem decadicAbsorbanceQ_value (l : Quantity (base .length)) (e : Quantity MolarAttenuation)
    (c : Quantity Concentration) :
    (decadicAbsorbanceQ l (Real.log 10 • e) c).value = l.value * e.value * c.value := by
  have ht : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp only [decadicAbsorbanceQ, Quantity.smul_value, opticalDepthQ_value]
  field_simp

/-- Conversion back to decadic absorbance gives the existing native typed law exactly. -/
theorem decadicAbsorbanceQ_native (l : Quantity (base .length)) (e : Quantity MolarAttenuation)
    (c : Quantity Concentration) :
    decadicAbsorbanceQ l (Real.log 10 • e) c =
      Chemlib.Foundations.DimensionalChemistry.beerLambert e l c := by
  apply Quantity.ext
  rw [decadicAbsorbanceQ_value]
  change l.value * e.value * c.value = e.value * l.value * c.value
  ring

/-- Concentration inferred by dividing the dimensionless optical depth by the typed calibration. -/
def opticalDepthInverseQ (l : Quantity (base .length)) (e : Quantity MolarAttenuation)
    (A : Quantity Dimensionless) : Quantity Concentration :=
  Quantity.cast opticalDepth_inverse_dim (A / (l * e))

/-- The inversion is a left inverse of the physical single-channel law. -/
theorem opticalDepthInverseQ_opticalDepthQ (l : Quantity (base .length))
    (e : Quantity MolarAttenuation) (c : Quantity Concentration)
    (hl : l.value ≠ 0) (he : e.value ≠ 0) :
    opticalDepthInverseQ l e (opticalDepthQ l e c) = c := by
  apply Quantity.ext
  simp only [opticalDepthInverseQ, Quantity.cast_value, Quantity.div_value, Quantity.mul_value,
    opticalDepthQ_value, mul_div_cancel_left₀ _ (mul_ne_zero hl he)]

/-- The inversion also reproduces any supplied optical depth for a nonzero calibration. -/
theorem opticalDepthQ_opticalDepthInverseQ (l : Quantity (base .length))
    (e : Quantity MolarAttenuation) (A : Quantity Dimensionless)
    (hl : l.value ≠ 0) (he : e.value ≠ 0) :
    opticalDepthQ l e (opticalDepthInverseQ l e A) = A := by
  apply Quantity.ext
  simp only [opticalDepthQ_value, opticalDepthInverseQ, Quantity.cast_value,
    Quantity.div_value, Quantity.mul_value]
  field_simp [hl, he]

/-- Inversion is also scale-covariant in any common coherent system. -/
theorem opticalDepthInverseQ_in_units (u : UnitScale) (l : Quantity (base .length))
    (e : Quantity MolarAttenuation) (A : Quantity Dimensionless) :
    toUnits u (opticalDepthInverseQ l e A) =
      A.value / (toUnits u l * toUnits u e) := by
  rw [opticalDepthInverseQ, toUnits_cast, toUnits_div, toUnits_dimensionless, toUnits_mul]

/-- Typed transmittance is the exponential of negative optical depth. -/
def transmittanceQ (l : Quantity (base .length)) (e : Quantity MolarAttenuation)
    (c : Quantity Concentration) : Quantity Dimensionless :=
  Quantity.exp (-opticalDepthQ l e c)

/-- A measured dimensionless transmission fraction can be mapped back to concentration. -/
def transmissionInverseQ (l : Quantity (base .length)) (e : Quantity MolarAttenuation)
    (T : Quantity Dimensionless) : Quantity Concentration :=
  opticalDepthInverseQ l e (-Quantity.log T)

/-- Exact transmission calibration recovers the concentration, including zero concentration. -/
theorem transmissionInverseQ_transmittanceQ (l : Quantity (base .length))
    (e : Quantity MolarAttenuation) (c : Quantity Concentration)
    (hl : l.value ≠ 0) (he : e.value ≠ 0) :
    transmissionInverseQ l e (transmittanceQ l e c) = c := by
  have h : -Quantity.log (transmittanceQ l e c) = opticalDepthQ l e c := by
    apply Quantity.ext
    simp [transmittanceQ, Real.log_exp]
  rw [transmissionInverseQ, h, opticalDepthInverseQ_opticalDepthQ l e c hl he]

/-- Actual exit-to-incident intensity ratio in the existing homogeneous radiative model. -/
theorem transmittanceQ_of_radiativeAttenuation
    (l : Quantity (base .length)) (e : Quantity MolarAttenuation)
    (c : Quantity Concentration) {I : ℝ → ℝ}
    (hl : 0 ≤ l.value) (h₀ : 0 < I 0)
    (h : RadiativeAttenuation (e.value * c.value) I l.value) :
    sameDimRatio (⟨I l.value⟩ : Quantity (Power - Area)) ⟨I 0⟩ =
      transmittanceQ l e c := by
  apply Quantity.ext
  rw [sameDimRatio_value, radiativeAttenuation_unique hl h l.value ⟨hl, le_rfl⟩,
    mul_div_cancel_left₀ _ h₀.ne']
  simp only [transmittanceQ, Quantity.exp_value, Quantity.neg_value, opticalDepthQ_value]
  congr 1
  ring

/-- At zero path length every concentration gives identical optical depth. -/
theorem opticalDepthQ_zero_path (e : Quantity MolarAttenuation) (c : Quantity Concentration) :
    opticalDepthQ 0 e c = 0 := by
  apply Quantity.ext
  simp [opticalDepthQ_value]

/-- Without a positive path length the calibration is not injective. -/
theorem zero_path_not_injective (e : Quantity MolarAttenuation) :
    ¬ Function.Injective (opticalDepthQ 0 e) := by
  intro h
  have hq : (⟨1⟩ : Quantity Concentration) = 0 :=
    h (by rw [opticalDepthQ_zero_path, opticalDepthQ_zero_path])
  have hv := congrArg Quantity.value hq
  norm_num at hv

/-- Without a nonzero attenuation coefficient the calibration is not injective. -/
theorem zero_attenuation_not_injective (l : Quantity (base .length)) :
    ¬ Function.Injective (opticalDepthQ l 0) := by
  intro h
  have hq : (⟨1⟩ : Quantity Concentration) = 0 := h (by
    apply Quantity.ext
    simp [opticalDepthQ_value])
  have hv := congrArg Quantity.value hq
  norm_num at hv

variable {W S : Type*} [Fintype S]

/-- Typed spectrum is the sum of the optical depth contributions in each channel. -/
def absorbanceQ (l : Quantity (base .length)) (E : Matrix W S (Quantity MolarAttenuation))
    (c : S → Quantity Concentration) : W → Quantity Dimensionless :=
  fun w => ∑ s, opticalDepthQ l (E w s) (c s)

/-- The typed spectral matrix yields the same optical depth as the existing scalar model. -/
theorem absorbanceQ_value (l : Quantity (base .length))
    (E : Matrix W S (Quantity MolarAttenuation)) (c : S → Quantity Concentration) :
    (fun w => (absorbanceQ l E c w).value) =
      absorbance l.value (fun w s => (E w s).value) (fun s => (c s).value) := by
  let M : Matrix W S ℝ := fun w s => (E w s).value
  let v : S → ℝ := fun s => (c s).value
  funext w
  have hs : absorbance l.value M v w = l.value * (M *ᵥ v) w := by
    rw [absorbance, smul_mulVec, Pi.smul_apply, smul_eq_mul]
  change (Quantity.valueAddEquiv Dimensionless) (∑ s, opticalDepthQ l (E w s) (c s)) =
    absorbance l.value M v w
  rw [map_sum, hs]
  simp only [Quantity.valueAddEquiv_apply, opticalDepthQ_value]
  change ∑ s, l.value * (E w s).value * (c s).value =
    l.value * ∑ s, (E w s).value * (c s).value
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

variable [Fintype W] [DecidableEq S]

/-- The existing full-column-rank OLS yields physical concentration quantities. -/
def recoverConcQ (l : Quantity (base .length))
    (E : Matrix W S (Quantity MolarAttenuation))
    (A : W → Quantity Dimensionless) : S → Quantity Concentration :=
  fun s => ⟨recoverConc l.value (leftInvOLS (fun w s => (E w s).value))
    (fun w => (A w).value) s⟩

/-- Exact typed spectral data recover the typed concentrations at full column rank. -/
theorem recoverConcQ_absorbanceQ (l : Quantity (base .length))
    (E : Matrix W S (Quantity MolarAttenuation)) (c : S → Quantity Concentration)
    (hl : 0 < l.value) (hE : Function.Injective (Matrix.mulVec
      (fun w s => (E w s).value))) :
    recoverConcQ l E (absorbanceQ l E c) = c := by
  have hv := recoverConc_leftInvOLS hl (fun w s => (E w s).value) hE
    (fun s => (c s).value)
  funext s
  apply Quantity.ext
  change recoverConc l.value (leftInvOLS (fun w s => (E w s).value))
    (fun w => (absorbanceQ l E c w).value) s = _
  rw [absorbanceQ_value]
  exact congrFun hv s

end

end FormalChem.AnalyticalChemistry.BeerLambert
