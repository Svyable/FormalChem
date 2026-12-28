module

public import FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium
public import Chemlib.PolymerAndSoftMatter.OsmoticVirial
public import Chemlib.Foundations.DimensionalChemistry

/-!
# Dimensioned sedimentation, Stokes–Einstein and ideal osmotic pressure

## Physical scope

The existing sedimentation-diffusion equilibrium uses per-particle thermal energy and
buoyant mass. This adapter gives each factor its physical dimension, including the
distinction between particle number per volume and amount of substance per volume.
It connects the same dilute particle model to the ideal term of the osmotic virial
expansion, not the nonideal full virial pressure.

## ModelAssumptions

- **Premises**: The existing positive thermal bath supplies per-particle energy; positive
  gravitational acceleration and buoyant mass give a finite positive scale height.
  The Stokes sphere uses positive trap stiffness and passive viscous drag.
- **Idealizations**: Constant gravity and temperature, monodisperse dilute noninteracting
  particles, no convection; equal-volume cells for the finite lattice comparison.
- **Validity regime**: Coherent units, scalar buoyant mass may change sign; neutral buoyancy
  gives uniform concentration. The ideal osmotic bridge assumes consistent molecular and
  molar thermal and mass conversion by the Avogadro constant.
- **Failure modes**: Zero buoyant weight does not define a finite physical scale height;
  Lean's total division cannot encode infinite height. Interactions and nonideal virial
  terms need a different equilibrium model. A finite lattice of counts is not a continuum
  density unless a cell-volume convention is given.
- **Algebraic results**: Dimensioned products and ratios agree with scalar formulas;
  the existing fixed-total lattice minimization includes empty cells.
-/

@[expose] public section

namespace FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.QuantityBridge Chemlib.Foundations.DimensionalChemistry
open scoped BigOperators

noncomputable section

/-- Particle count per volume, distinct from moles per volume. -/
abbrev ParticleNumberDensity : Dimension := -Volume

/-- Dimension of gravitational acceleration. -/
abbrev GravitationalAcceleration : Dimension := Velocity - base .time

/-- Density contrast times particle volume gives the signed buoyant mass. -/
def buoyantMassQ (particle solvent : Quantity Density) (V : Quantity Volume) :
    Quantity (base .mass) :=
  Quantity.cast (by dim_eq) ((particle - solvent) * V)

/-- Magnitude of the buoyant mass in coherent units. -/
theorem buoyantMassQ_in_units (u : UnitScale) (particle solvent : Quantity Density)
    (V : Quantity Volume) :
    toUnits u (buoyantMassQ particle solvent V) =
      (toUnits u particle - toUnits u solvent) * toUnits u V := by
  rw [buoyantMassQ, toUnits_cast, toUnits_mul, toUnits_sub]

/-- Signed downward buoyant weight. -/
def buoyantForceQ (dm : Quantity (base .mass)) (g : Quantity GravitationalAcceleration) :
    Quantity Force :=
  Quantity.cast (by dim_eq) (dm * g)

/-- Gravitational potential energy per particle above the reference height. -/
def potentialQ (dm : Quantity (base .mass)) (g : Quantity GravitationalAcceleration)
    (z : Quantity Length) : Quantity Energy :=
  Quantity.cast (by dim_eq) (buoyantForceQ dm g * z)

/-- Typed thermal scale height, with total division interpreted physically only at nonzero force. -/
def scaleHeightQ (s : ModelAssumptions) (dm : Quantity (base .mass))
    (g : Quantity GravitationalAcceleration) : Quantity Length :=
  Quantity.cast (by dim_eq) (thermal s / buoyantForceQ dm g)

/-- The typed scale height is the existing scalar height. -/
theorem scaleHeightQ_value (s : ModelAssumptions) (dm : Quantity (base .mass))
    (g : Quantity GravitationalAcceleration) :
    (scaleHeightQ s dm g).value = scaleHeight (thermal s).value dm.value g.value := rfl

/-- The scale-height relation holds in every coherent unit system. -/
theorem scaleHeightQ_in_units (u : UnitScale) (s : ModelAssumptions)
    (dm : Quantity (base .mass)) (g : Quantity GravitationalAcceleration) :
    toUnits u (scaleHeightQ s dm g) =
      toUnits u (thermal s) / (toUnits u dm * toUnits u g) := by
  rw [scaleHeightQ, toUnits_cast, toUnits_div, buoyantForceQ, toUnits_cast, toUnits_mul]

/-- Boltzmann profile from a dimensionless ratio of two energies. -/
def profileQ (s : ModelAssumptions) (dm : Quantity (base .mass))
    (g : Quantity GravitationalAcceleration) (n0 : Quantity ParticleNumberDensity)
    (z : Quantity Length) : Quantity ParticleNumberDensity :=
  Real.exp (-(sameDimRatio (potentialQ dm g z) (thermal s)).value) • n0

/-- The typed concentration profile agrees with the existing scalar profile. -/
theorem profileQ_value (s : ModelAssumptions) (dm : Quantity (base .mass))
    (g : Quantity GravitationalAcceleration) (n0 : Quantity ParticleNumberDensity)
    (z : Quantity Length) :
    (profileQ s dm g n0 z).value =
      profile n0.value (thermal s).value dm.value g.value z.value := by
  simp only [profileQ, Quantity.smul_value, sameDimRatio_value, profile, potentialQ,
    buoyantForceQ, Quantity.cast_value, Quantity.mul_value, neg_div]
  ring

/-- The same Boltzmann law holds after conversion to a common coherent scale. -/
theorem profileQ_in_units (u : UnitScale) (s : ModelAssumptions) (dm : Quantity (base .mass))
    (g : Quantity GravitationalAcceleration) (n0 : Quantity ParticleNumberDensity)
    (z : Quantity Length) :
    toUnits u (profileQ s dm g n0 z) =
      profile (toUnits u n0) (toUnits u (thermal s)) (toUnits u dm) (toUnits u g)
        (toUnits u z) := by
  rw [profileQ, toUnits_smul, sameDimRatio_in_units u, potentialQ, toUnits_cast,
    toUnits_mul, buoyantForceQ, toUnits_cast, toUnits_mul]
  unfold profile
  rw [neg_div, mul_comm]

/-- At one positive scale height, the density is exactly one exponential e-fold smaller. -/
theorem profileQ_at_scaleHeight (s : ModelAssumptions) (dm : Quantity (base .mass))
    (g : Quantity GravitationalAcceleration) (n0 : Quantity ParticleNumberDensity)
    (hdm : 0 < dm.value) (hg : 0 < g.value) :
    profileQ s dm g n0 (scaleHeightQ s dm g) = Real.exp (-1) • n0 := by
  have hk : 0 < (thermal s).value := mul_pos s.kB_pos s.T_pos
  apply Quantity.ext
  rw [profileQ_value, scaleHeightQ_value, Quantity.smul_value,
    profile_at_scaleHeight n0.value (thermal s).value dm.value g.value hdm hg hk, mul_comm]

/-- Neutral buoyancy gives the same density at every height; the zero totalized height
is not a finite decay length. -/
theorem neutral_profileQ (s : ModelAssumptions) (g : Quantity GravitationalAcceleration)
    (n0 : Quantity ParticleNumberDensity) (z : Quantity Length) :
    profileQ s 0 g n0 z = n0 ∧ scaleHeightQ s 0 g = 0 := by
  constructor
  · apply Quantity.ext
    rw [profileQ_value, Quantity.zero_value, profile_uniform_of_neutral]
  · apply Quantity.ext
    simp [scaleHeightQ_value, scaleHeight]

/-- Stokes mobility is the reciprocal of the typed Stokes drag coefficient. -/
def stokesMobilityQ (η : Quantity Viscosity) (a : Quantity Length) :
    Quantity MechanicalMobility :=
  Quantity.cast (by dim_eq) (((6 * Real.pi : ℝ) • (η * a)).inv)

/-- The typed mobility agrees with the scalar hydrodynamic response. -/
theorem stokesMobilityQ_value (η : Quantity Viscosity) (a : Quantity Length) :
    (stokesMobilityQ η a).value = stokesMobility η.value a.value := by
  simp only [stokesMobilityQ, Quantity.cast_value, Quantity.inv_value, Quantity.smul_value,
    Quantity.mul_value, stokesMobility,
    Chemlib.PolymerAndSoftMatter.StokesEinstein.mobility,
    Chemlib.PolymerAndSoftMatter.StokesEinstein.dragCoefficient, one_div, mul_assoc]

/-- Diffusivity by reusing Chemlib's typed Einstein relation, without a new transport carrier. -/
def sedimentationDiffusivityQ (s : ModelAssumptions) (η : Quantity Viscosity)
    (a : Quantity Length) : Quantity Diffusivity :=
  Chemlib.PolymerAndSoftMatter.StokesEinstein.mobilityDiffusivity
    (thermal s) (stokesMobilityQ η a)

/-- The upstream trap-based Stokes measurement recovers the same scalar diffusivity. -/
theorem sedimentationDiffusivityQ_value (s : ModelAssumptions) (η : Quantity Viscosity)
    (a : Quantity Length) {κ : ℝ} (hκ : 0 < κ) :
    (sedimentationDiffusivityQ s η a).value =
      stokesDiffusion (thermal s).value η.value a.value κ := by
  rw [sedimentationDiffusivityQ,
    Chemlib.PolymerAndSoftMatter.StokesEinstein.mobilityDiffusivity_value,
    stokesMobilityQ_value, stokesDiffusion,
    Chemlib.PolymerAndSoftMatter.StokesEinstein.einstein_relation hκ, mul_one,
    stokesMobility, mul_comm]

/-- Convert particle number density to mass density using the mass of one particle. -/
def massDensityQ (n : Quantity ParticleNumberDensity)
    (mp : Quantity (base .mass)) : Quantity Density :=
  Quantity.cast (by dim_eq) (n * mp)

/-- Ideal pressure of independent particles, not the full nonideal virial expansion. -/
def particleOsmoticPressureQ (s : ModelAssumptions)
    (n : Quantity ParticleNumberDensity) : Quantity Pressure :=
  Quantity.cast (by dim_eq) (thermal s * n)

/-- The particle ideal pressure is exactly the existing ideal osmotic virial term
when the molar mass and gas constant use the same Avogadro conversion. -/
theorem idealPressureQ_eq_particle (s : ModelAssumptions)
    (m : Chemlib.PolymerAndSoftMatter.OsmoticVirial.OsmoticVirialModel)
    (n : Quantity ParticleNumberDensity) (mp : Quantity (base .mass))
    (hT : m.T = s.T) (hR : m.R = avogadroConstant.value * s.kB)
    (hm : m.Mn = avogadroConstant.value * mp.value) :
    Chemlib.PolymerAndSoftMatter.OsmoticVirial.idealPressureQuantity m
      (massDensityQ n mp) = particleOsmoticPressureQ s n := by
  have hmp : mp.value ≠ 0 := by
    intro he
    have hp := m.Mn_pos
    rw [hm, he, mul_zero] at hp
    exact lt_irrefl 0 hp
  apply Quantity.ext
  change m.R * m.T * (n.value * mp.value) / m.Mn = s.kB * s.T * n.value
  rw [hT, hR, hm]
  field_simp [avogadroConstant_pos.ne', hmp]

/-- Lattice free energy for particle counts in equal-volume cells, with reference
count and amplitude supplied by the existing model. The scalar energy in joules is
the same native fixed-total freeEnergy; no continuum discretization limit is asserted. -/
def latticeEnergyQ {ι : Type*} [Fintype ι] (s : ModelAssumptions)
    (dm : Quantity (base .mass)) (g : Quantity GravitationalAcceleration)
    (z : ι → Quantity Length) (n : ι → Quantity Dimensionless) : Quantity Energy :=
  ⟨freeEnergy ι (thermal s).value dm.value g.value s.nref
    (fun i => (z i).value) (fun i => (n i).value)⟩

/-- The equilibrium count in each equal-volume lattice cell. -/
def latticeEquilibriumQ {ι : Type*} [Fintype ι] (s : ModelAssumptions)
    (dm : Quantity (base .mass)) (g : Quantity GravitationalAcceleration)
    (z : ι → Quantity Length) : ι → Quantity Dimensionless :=
  fun i => ⟨eqProfile ι s.C (thermal s).value dm.value g.value (fun j => (z j).value) i⟩

/-- Typed lattice energy is uniquely minimized by the equilibrium counts, including
competitor distributions with empty cells. -/
theorem latticeEnergyQ_closed_minimum {ι : Type*} [Fintype ι] (s : ModelAssumptions)
    (dm : Quantity (base .mass)) (g : Quantity GravitationalAcceleration)
    (z : ι → Quantity Length) (n : ι → Quantity Dimensionless)
    (hn : ∀ i, 0 ≤ (n i).value)
    (hsum : ∑ i, (n i).value = ∑ i, (latticeEquilibriumQ s dm g z i).value) :
    let q := latticeEquilibriumQ s dm g z
    latticeEnergyQ s dm g z q ≤ latticeEnergyQ s dm g z n ∧
      (latticeEnergyQ s dm g z n = latticeEnergyQ s dm g z q ↔ n = q) := by
  intro q
  have h := closed_minimum (ι := ι) (dm := dm.value) (g := g.value)
    (z := fun i => (z i).value) (n := fun i => (n i).value) s hn hsum
  refine ⟨h.1, ?_⟩
  constructor
  · intro hEq
    have he := h.2.mp (congrArg Quantity.value hEq)
    funext i
    exact Quantity.ext (congrFun he i)
  · rintro rfl
    rfl

/-- The continuum chemical potential evaluated at the lattice equilibrium is constant
for every height cell, using the same scalar equilibrium convention. -/
theorem latticeEquilibriumQ_chemicalPotential_const {ι : Type*} [Fintype ι]
    (s : ModelAssumptions) (dm : Quantity (base .mass))
    (g : Quantity GravitationalAcceleration) (z : ι → Quantity Length)
    (μ₀ : Quantity Energy) (i : ι) :
    chemicalPotential μ₀.value (thermal s).value dm.value g.value s.nref
      (z i).value (latticeEquilibriumQ s dm g z i).value =
        μ₀.value + (thermal s).value * Real.log (s.C / s.nref) :=
  chemicalPotential_const _ _ _ _ _ _ _ s.amplitude_pos s.reference_pos
    (mul_pos s.kB_pos s.T_pos)

end
end FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium
