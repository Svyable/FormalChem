module

public import FormalChem.SpectroscopyAndPhotochemistry.SpinEcho
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Exact CPMG feasibility and four-observation compression

## ModelAssumptions

At fixed duration the negative log-amplitude has unknown common intercept b
and slope D against the calibrated unit-diffusivity exponent x. Each error
is bounded by ε in log units. The interval theorem requires distinct weights.
No probabilistic noise assumptions or averaging are used.

The forward law is SpinEcho.cpmgExponent_closed (ideal equal-spacing CPMG).
-/

@[expose] public section
noncomputable section

namespace FormalChem.SpectroscopyAndPhotochemistry.SpinEchoRobustness

open FormalChem.SpectroscopyAndPhotochemistry.SpinEcho

variable {ι : Type*} [DecidableEq ι]

/-- Compatibility with a nonnegative diffusivity and a shared intercept. -/
def Fits (s : Finset ι) (x y : ι → ℝ) (ε D : ℝ) : Prop :=
  0 ≤ D ∧ ∃ b : ℝ, ∀ i ∈ s, |y i - D * x i - b| ≤ ε

/-- Eliminate the intercept by taking the largest lower endpoint.
This step also handles repeated weights. -/
theorem fits_iff (s : Finset ι) (hs : s.Nonempty) (x y : ι → ℝ) (ε D : ℝ) :
    Fits s x y ε D ↔ 0 ≤ D ∧ ∀ i ∈ s, ∀ j ∈ s,
      y i - D * x i - (y j - D * x j) ≤ 2 * ε := by
  constructor
  · rintro ⟨hd, b, hb⟩
    refine ⟨hd, fun i hi j hj => ?_⟩
    linarith [(abs_le.mp (hb i hi)).2, (abs_le.mp (hb j hj)).1]
  · rintro ⟨hd, hp⟩
    obtain ⟨k, hk, hm⟩ := s.exists_max_image (fun i => y i - D * x i) hs
    refine ⟨hd, y k - D * x k - ε, fun i hi => abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith [hp k hk i hi]
    · have h : y i - D * x i ≤ y k - D * x k := hm i hi
      linarith

/-- Ordered observations with positive separation. -/
def pairs (s : Finset ι) (x : ι → ℝ) : Finset (ι × ι) :=
  (s ×ˢ s).filter fun p => x p.2 < x p.1

/-- Secant with an additive correction to the log difference. -/
def secant (x y : ι → ℝ) (δ : ℝ) (p : ι × ι) : ℝ :=
  (y p.1 - y p.2 + δ) / (x p.1 - x p.2)

/-- Each ordered pair supplies one lower and one upper bound. -/
theorem pair_iff (s : Finset ι) (hs : s.Nonempty) (x y : ι → ℝ)
    (hx : Set.InjOn x (↑s : Set ι)) {ε : ℝ} (he : 0 ≤ ε) (D : ℝ) :
    Fits s x y ε D ↔ 0 ≤ D ∧ ∀ p ∈ pairs s x,
      secant x y (-(2 * ε)) p ≤ D ∧ D ≤ secant x y (2 * ε) p := by
  rw [fits_iff s hs]
  constructor
  · rintro ⟨hd, h⟩
    refine ⟨hd, ?_⟩
    rintro ⟨i, j⟩ hp
    simp only [pairs, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hi, hj⟩, hlt⟩ := hp
    simp only [secant, div_le_iff₀ (sub_pos.mpr hlt), le_div_iff₀ (sub_pos.mpr hlt)]
    constructor <;> linarith [h i hi j hj, h j hj i hi]
  · rintro ⟨hd, h⟩
    refine ⟨hd, fun i hi j hj => ?_⟩
    rcases lt_trichotomy (x j) (x i) with hlt | heq | hgt
    · have hp : (i, j) ∈ pairs s x :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hlt⟩
      have hl := (h (i, j) hp).1
      simp only [secant, div_le_iff₀ (sub_pos.mpr hlt)] at hl
      linarith
    · have hij : j = i := hx hj hi heq
      subst j
      linarith
    · have hp : (j, i) ∈ pairs s x :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, hi⟩, hgt⟩
      have hu := (h (j, i) hp).2
      simp only [secant, le_div_iff₀ (sub_pos.mpr hgt)] at hu
      linarith

/-- Two extremal pairs determine the exact interval, even when empty.
Every subsample retaining those four (possibly overlapping) indices
preserves feasibility simultaneously for all nonnegative slopes. -/
theorem compress (s : Finset ι) (x y : ι → ℝ) (hx : Set.InjOn x (↑s : Set ι))
    {ε : ℝ} (he : 0 ≤ ε) (hp : (pairs s x).Nonempty) :
    ∃ p ∈ pairs s x, ∃ q ∈ pairs s x, ∀ t : Finset ι, t ⊆ s →
      p ∈ pairs t x → q ∈ pairs t x → ∀ D : ℝ,
      Fits t x y ε D ↔ max 0 (secant x y (-(2 * ε)) p) ≤ D ∧
        D ≤ secant x y (2 * ε) q := by
  obtain ⟨p, hps, hl⟩ := (pairs s x).exists_max_image (secant x y (-(2 * ε))) hp
  obtain ⟨q, hqs, hu⟩ := (pairs s x).exists_min_image (secant x y (2 * ε)) hp
  refine ⟨p, hps, q, hqs, fun t ht hpt hqt D => ?_⟩
  have htne : t.Nonempty := ⟨p.1, (Finset.mem_product.mp (Finset.mem_filter.mp hpt).1).1⟩
  have hxt : Set.InjOn x (↑t : Set ι) := fun _ hi _ hj h => hx (ht hi) (ht hj) h
  rw [pair_iff t htne x y hxt he, max_le_iff]
  constructor
  · rintro ⟨hd, h⟩
    exact ⟨⟨hd, (h p hpt).1⟩, (h q hqt).2⟩
  · rintro ⟨⟨hd, hlo⟩, hup⟩
    refine ⟨hd, fun r hr => ?_⟩
    obtain ⟨hrm, hrx⟩ := Finset.mem_filter.mp hr
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hrm
    have hrs : r ∈ pairs s x :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht hi, ht hj⟩, hrx⟩
    exact ⟨(hl r hrs).trans hlo, hup.trans (hu r hrs)⟩

/-- Four readings can be necessary. With C = 144 the weights correspond
to counts 12, 6, 2 and 1. The full data admit slope 27/28. Each deletion
admits a slope that violates one of the two binding pair constraints. -/
theorem four_necessary :
    ∃ x y : Bool × Bool → ℝ, Fits Finset.univ x y 2 (27 / 28) ∧
      ∀ k : Bool × Bool, ∃ D : ℝ, Fits (Finset.univ.erase k) x y 2 D ∧
        ¬ Fits Finset.univ x y 2 D := by
  let x : Bool × Bool → ℝ := fun i =>
    if i.1 then (if i.2 then 144 else 36) else (if i.2 then 4 else 1)
  let y : Bool × Bool → ℝ := fun i =>
    if i.1 then (if i.2 then 140 else 32) else (if i.2 then 1 else 2)
  refine ⟨x, y, ⟨by norm_num, -24 / 28, ?_⟩, ?_⟩
  · rintro ⟨a, b⟩ _
    cases a <;> cases b <;> norm_num [x, y, abs_le]
  rintro ⟨a, b⟩
  cases a <;> cases b
  · refine ⟨1, ⟨by norm_num, -5, ?_⟩, ?_⟩
    · rintro ⟨u, v⟩ hi
      cases u <;> cases v <;> norm_num [x, y, abs_le] at hi ⊢
    · intro h
      have hn := ((fits_iff Finset.univ Finset.univ_nonempty x y 2 _).mp h).2
        (false, false) (Finset.mem_univ _) (true, false) (Finset.mem_univ _)
      norm_num [x, y] at hn
  · refine ⟨26 / 27, ⟨by norm_num, -18 / 27, ?_⟩, ?_⟩
    · rintro ⟨u, v⟩ hi
      cases u <;> cases v <;> norm_num [x, y, abs_le] at hi ⊢
    · intro h
      have hn := ((fits_iff Finset.univ Finset.univ_nonempty x y 2 _).mp h).2
        (true, true) (Finset.mem_univ _) (false, true) (Finset.mem_univ _)
      norm_num [x, y] at hn
  · refine ⟨142 / 143, ⟨by norm_num, -142 / 143, ?_⟩, ?_⟩
    · rintro ⟨u, v⟩ hi
      cases u <;> cases v <;> norm_num [x, y, abs_le] at hi ⊢
    · intro h
      have hn := ((fits_iff Finset.univ Finset.univ_nonempty x y 2 _).mp h).2
        (false, false) (Finset.mem_univ _) (true, false) (Finset.mem_univ _)
      norm_num [x, y] at hn
  · refine ⟨9 / 10, ⟨by norm_num, -9 / 10, ?_⟩, ?_⟩
    · rintro ⟨u, v⟩ hi
      cases u <;> cases v <;> norm_num [x, y, abs_le] at hi ⊢
    · intro h
      have hn := ((fits_iff Finset.univ Finset.univ_nonempty x y 2 _).mp h).2
        (true, true) (Finset.mem_univ _) (false, true) (Finset.mem_univ _)
      norm_num [x, y] at hn

end FormalChem.SpectroscopyAndPhotochemistry.SpinEchoRobustness
