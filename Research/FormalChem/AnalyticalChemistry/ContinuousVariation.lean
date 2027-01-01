module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Tactic

/-! # Which continuous-variation peaks can be trusted?

In the method of continuous variation (Job, 1928) the total concentration is held fixed, the
mixing ratio is varied, and the composition at the peak of a signal is read as the stoichiometry
of a complex. This is classical when one complex forms. With several complexes the peak depends
on what is measured.

Components `i : ι` have free concentrations `a i`. Complex `j : κ` contains `n j i` units of
component `i` and has concentration `K j * ∏ i, a i ^ n j i` (ideal mass action).

* `peak_mem_convexHull`: if the signal is the number of particles lost on binding, which is what
  ideal osmotic pressure or freezing-point data report, every peak composition lies in the convex
  hull of the stoichiometries of the complexes that form. This holds for any finite number of
  components and complexes and for all binding constants.
* `exists_isPeak`: such a peak exists.
* `convexHull_subset_of_forall_peak`: no smaller convex set works for all binding constants.
* `single_complex_peak`: with one complex, the peak composition is its stoichiometry (Job).
* `selective_peak_gt_half`: if the signal is instead the complex `AB` alone while `AB₂` also
  forms, the peak always has more `A` than `B`. Both complexes have at most as much `A` as `B`,
  so this peak is outside their range for every pair of positive constants.
* `state_unique`: a composition has at most one equilibrium state.

Limits: ideal solutions, homogeneous equilibrium, exact data. Existence of an equilibrium for a
prescribed composition is not proved here; the results concern every equilibrium state.
The separation step is the finite-dimensional Hahn-Banach theorem.
-/

@[expose] public section

namespace FormalChem.AnalyticalChemistry.ContinuousVariation

noncomputable section

open Finset Filter Topology

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Number of units in complex `j`. -/
def size (n : κ → ι → ℕ) (j : κ) : ℕ := ∑ i, n j i

/-- Ideal mass-action concentration of complex `j`. -/
def complex (n : κ → ι → ℕ) (K : κ → ℝ) (a : ι → ℝ) (j : κ) : ℝ := K j * ∏ i, a i ^ n j i

/-- Total concentration of component `i`, free and bound. -/
def composition (n : κ → ι → ℕ) (K : κ → ℝ) (a : ι → ℝ) (i : ι) : ℝ :=
  a i + ∑ j, n j i * complex n K a j

/-- Total concentration of all components, held fixed in the experiment. -/
def total (n : κ → ι → ℕ) (K : κ → ℝ) (a : ι → ℝ) : ℝ := ∑ i, composition n K a i

/-- Concentration of dissolved particles, free components and complexes together. -/
def particles (n : κ → ι → ℕ) (K : κ → ℝ) (a : ι → ℝ) : ℝ := ∑ i, a i + ∑ j, complex n K a j

/-- Particles lost on binding. -/
def loss (n : κ → ι → ℕ) (K : κ → ℝ) (a : ι → ℝ) : ℝ := total n K a - particles n K a

/-- `a` maximizes `signal` among states with the same total concentration. -/
def IsPeak (n : κ → ι → ℕ) (K : κ → ℝ) (signal : (ι → ℝ) → ℝ) (a : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ a i) ∧ ∀ b : ι → ℝ, (∀ i, 0 ≤ b i) → total n K b = total n K a → signal b ≤ signal a

/-- Composition of complex `j` as fractions. -/
def stoichiometry (n : κ → ι → ℕ) (j : κ) (i : ι) : ℝ := n j i / size n j

/-- Overall composition of a state as fractions. -/
def fraction (n : κ → ι → ℕ) (K : κ → ℝ) (a : ι → ℝ) (i : ι) : ℝ :=
  composition n K a i / total n K a

variable {n : κ → ι → ℕ} {K : κ → ℝ} {a b : ι → ℝ}

omit [Fintype κ] in
lemma complex_nonneg (hK : ∀ j, 0 ≤ K j) (ha : ∀ i, 0 ≤ a i) (j : κ) : 0 ≤ complex n K a j :=
  mul_nonneg (hK j) (prod_nonneg fun i _ => pow_nonneg (ha i) _)

lemma sum_mul_composition (d : ι → ℝ) : ∑ i, d i * composition n K a i =
    ∑ i, d i * a i + ∑ j, (∑ i, d i * n j i) * complex n K a j := by
  simp only [composition, mul_add, sum_add_distrib, mul_sum, sum_mul]
  rw [sum_comm (s := univ (α := ι))]
  simp only [mul_assoc]

lemma total_eq : total n K a = ∑ i, a i + ∑ j, (size n j : ℝ) * complex n K a j := by
  have h := sum_mul_composition (n := n) (K := K) (a := a) (fun _ => 1)
  simpa [total, size] using h

lemma loss_eq : loss n K a = ∑ j, ((size n j : ℝ) - 1) * complex n K a j := by
  rw [loss, total_eq, particles]
  simp only [sub_mul, one_mul, sum_sub_distrib]
  ring

omit [Fintype κ] in
lemma complex_smul (s : ℝ) (j : κ) :
    complex n K (fun i => s * a i) j = s ^ size n j * complex n K a j := by
  simp only [complex, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, size]
  ring

omit [Fintype κ] in
lemma complex_tilt (d : ι → ℝ) (t : ℝ) (j : κ) :
    complex n K (fun i => a i * Real.exp (t * d i)) j =
      complex n K a j * Real.exp (t * ∑ i, d i * n j i) := by
  have h : ∏ i, Real.exp (t * d i) ^ n j i = Real.exp (t * ∑ i, d i * n j i) := by
    rw [mul_sum, Real.exp_sum]
    refine prod_congr rfl fun i _ => ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp only [complex, mul_pow, prod_mul_distrib, h]
  ring

omit [Fintype κ] in
lemma continuous_complex (j : κ) : Continuous fun a : ι → ℝ => complex n K a j := by
  unfold complex
  fun_prop

lemma continuous_total : Continuous fun a : ι → ℝ => total n K a := by
  simp only [total_eq]
  exact (continuous_finsetSum _ fun i _ => continuous_apply i).add
    (continuous_finsetSum _ fun j _ => (continuous_complex j).const_mul _)

lemma continuous_loss : Continuous fun a : ι → ℝ => loss n K a := by
  simp only [loss_eq]
  exact continuous_finsetSum _ fun j _ => (continuous_complex j).const_mul _

lemma sum_le_total (hK : ∀ j, 0 ≤ K j) (ha : ∀ i, 0 ≤ a i) : ∑ i, a i ≤ total n K a := by
  rw [total_eq]
  exact le_add_of_nonneg_right (sum_nonneg fun j _ =>
    mul_nonneg (Nat.cast_nonneg _) (complex_nonneg hK ha j))

/-- Dilution or concentration reaches any prescribed total. -/
lemma exists_scale (hK : ∀ j, 0 ≤ K j) (hn : ∀ j, 2 ≤ size n j) (ha : ∀ i, 0 ≤ a i)
    (hs : 0 < ∑ i, a i) {T : ℝ} (hT : 0 < T) :
    ∃ s, 0 < s ∧ total n K (fun i => s * a i) = T := by
  have hcont : Continuous fun s : ℝ => total n K (fun i => s * a i) :=
    continuous_total.comp (by fun_prop)
  have h0 : total n K (fun i => (0 : ℝ) * a i) = 0 := by
    rw [total_eq]
    simp only [complex_smul]
    simp only [zero_mul, sum_const_zero, zero_add]
    refine sum_eq_zero fun j _ => ?_
    rw [zero_pow (by have := hn j; omega)]
    ring
  have hM : T ≤ total n K (fun i => T / (∑ i, a i) * a i) := by
    refine le_trans (le_of_eq ?_)
      (sum_le_total hK fun i => mul_nonneg (div_nonneg hT.le hs.le) (ha i))
    rw [← mul_sum, div_mul_cancel₀ _ hs.ne']
  obtain ⟨s, hs', hsT⟩ := intermediate_value_Icc (div_nonneg hT.le hs.le) hcont.continuousOn
    (show T ∈ Set.Icc _ _ from ⟨by simpa only [h0] using hT.le, hM⟩)
  refine ⟨s, lt_of_le_of_ne hs'.1 ?_, hsT⟩
  rintro rfl
  simp only [h0] at hsT
  exact hT.ne hsT

lemma total_scale_le (hK : ∀ j, 0 ≤ K j) (ha : ∀ i, 0 ≤ a i) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    total n K (fun i => s * a i) ≤ total n K a := by
  simp only [total_eq, complex_smul]
  refine add_le_add (sum_le_sum fun i _ => mul_le_of_le_one_left (ha i) h1)
    (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (complex_nonneg hK ha j) (pow_le_one₀ h0 h1)) (Nat.cast_nonneg _))

lemma particles_scale_le (hK : ∀ j, 0 ≤ K j) (ha : ∀ i, 0 ≤ a i) {s : ℝ} (h0 : 0 ≤ s)
    (h1 : s ≤ 1) : particles n K (fun i => s * a i) ≤ particles n K a := by
  simp only [particles, complex_smul]
  exact add_le_add (sum_le_sum fun i _ => mul_le_of_le_one_left (ha i) h1)
    (sum_le_sum fun j _ => mul_le_of_le_one_left (complex_nonneg hK ha j) (pow_le_one₀ h0 h1))

lemma loss_scale_ge (hK : ∀ j, 0 ≤ K j) (hn : ∀ j, 2 ≤ size n j) (ha : ∀ i, 0 ≤ a i) {s : ℝ}
    (h1 : 1 ≤ s) : s * loss n K a ≤ loss n K (fun i => s * a i) := by
  simp only [loss_eq, complex_smul, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hj : (2 : ℝ) ≤ size n j := by exact_mod_cast hn j
  have hp : s ≤ s ^ size n j := le_self_pow₀ h1 (by have := hn j; omega)
  have := mul_le_mul_of_nonneg_right hp
    (mul_nonneg (by linarith : (0 : ℝ) ≤ size n j - 1) (complex_nonneg (n := n) hK ha j))
  linarith

/-- If a weighted composition exceeds every complex, tilting away from it loses particles. -/
lemma exists_tilt (e : ι → ℝ) (he : 0 < ∑ i, e i * composition n K a i) :
    ∃ t > 0, particles n K (fun i => a i * Real.exp (t * -e i)) < particles n K a := by
  set P : ℝ → ℝ := fun t => particles n K (fun i => a i * Real.exp (t * -e i)) with hP
  have hform : P = fun t => ∑ i, a i * Real.exp (t * -e i) +
      ∑ j, complex n K a j * Real.exp (t * ∑ i, -e i * n j i) := by
    funext t
    simp only [hP, particles, complex_tilt]
  have hlin (c r : ℝ) : HasDerivAt (fun t : ℝ => c * Real.exp (t * r)) (c * r) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const r).exp).const_mul c
  have hd : HasDerivAt P (-∑ i, e i * composition n K a i) 0 := by
    rw [hform, sum_mul_composition]
    convert (HasDerivAt.fun_sum fun i (_ : i ∈ univ) => hlin (a i) (-e i)).add
      (HasDerivAt.fun_sum fun j (_ : j ∈ univ) =>
        hlin (complex n K a j) (∑ i, -e i * n j i)) using 1
    simp only [sum_neg_distrib, mul_neg, neg_add, mul_comm]
  have hev := hd.tendsto_slope_zero_right.eventually_lt_const (neg_lt_zero.mpr he)
  obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
  have ht0 : 0 < t := ht0
  refine ⟨t, ht0, ?_⟩
  have h0 : P 0 = particles n K a := by simp [hP]
  rw [zero_add, smul_eq_mul, h0] at ht
  have := (mul_neg_iff.mp ht).resolve_right fun h => absurd h.1 (not_lt.mpr (inv_pos.mpr ht0).le)
  linarith [this.2]

/-- Linear form of the range law. If a linear score of every complex that forms is at most
`θ` per unit, so is the score of the whole mixture at a particle-loss peak. -/
theorem peak_score_le (hK : ∀ j, 0 ≤ K j) (hn : ∀ j, 2 ≤ size n j)
    (hpk : IsPeak n K (loss n K) a) (hl : 0 < loss n K a) (d : ι → ℝ) (θ : ℝ)
    (hd : ∀ j, 0 < K j → ∑ i, d i * n j i ≤ θ * size n j) :
    ∑ i, d i * composition n K a i ≤ θ * total n K a := by
  obtain ⟨ha, hmax⟩ := hpk
  by_contra hcon
  push Not at hcon
  have he : 0 < ∑ i, (d i - θ) * composition n K a i := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum]
    exact sub_pos.mpr hcon
  obtain ⟨t, ht, hlt⟩ := exists_tilt (fun i => d i - θ) he
  set b : ι → ℝ := fun i => a i * Real.exp (t * -(d i - θ)) with hbdef
  have hb : ∀ i, 0 ≤ b i := fun i => mul_nonneg (ha i) (Real.exp_pos _).le
  -- Tilting does not reduce the signal.
  have hbl : loss n K a ≤ loss n K b := by
    simp only [loss_eq]
    refine sum_le_sum fun j _ => ?_
    have hj : (2 : ℝ) ≤ size n j := by exact_mod_cast hn j
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [hbdef, complex_tilt]
    rcases (hK j).eq_or_lt with h0 | h0
    · simp [complex, ← h0]
    · refine le_mul_of_one_le_right (complex_nonneg hK ha j) (Real.one_le_exp ?_)
      have hs : ∑ i, -(d i - θ) * (n j i : ℝ) = θ * size n j - ∑ i, d i * n j i := by
        simp only [size, Nat.cast_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
      rw [hs]
      exact mul_nonneg ht.le (sub_nonneg.mpr (hd j h0))
  have hTa : 0 < total n K a := by
    have hp : 0 ≤ particles n K a :=
      add_nonneg (sum_nonneg fun i _ => ha i) (sum_nonneg fun j _ => complex_nonneg hK ha j)
    have : loss n K a = total n K a - particles n K a := rfl
    linarith
  have hsb : 0 < ∑ i, b i := by
    refine lt_of_le_of_ne (sum_nonneg fun i _ => hb i) fun h => ?_
    have hz : ∀ i, b i = 0 := fun i => (sum_eq_zero_iff_of_nonneg fun i _ => hb i).mp h.symm i
      (mem_univ i)
    have hz' : b = fun i => (0 : ℝ) * b i := by funext i; rw [hz i]; ring
    have : loss n K b = 0 := by
      rw [hz', loss_eq]
      refine sum_eq_zero fun j _ => ?_
      rw [complex_smul, zero_pow (by have := hn j; omega)]
      ring
    linarith
  obtain ⟨s, hs, hsT⟩ := exists_scale hK hn hb hsb hTa
  have hle := hmax _ (fun i => mul_nonneg hs.le (hb i)) hsT
  rcases le_or_gt s 1 with h1 | h1
  · have hp := particles_scale_le (n := n) hK hb hs.le h1
    have e1 : loss n K (fun i => s * b i) =
      total n K (fun i => s * b i) - particles n K (fun i => s * b i) := rfl
    have e2 : loss n K a = total n K a - particles n K a := rfl
    linarith
  · have hq := loss_scale_ge hK hn hb h1.le
    have : loss n K b < s * loss n K b := lt_mul_of_one_lt_left (by linarith) h1
    linarith

/-- **Range law for particle-loss continuous variation.** The composition at any peak is a
weighted average of the stoichiometries of the complexes that form. -/
theorem peak_mem_convexHull (hK : ∀ j, 0 ≤ K j) (hn : ∀ j, 2 ≤ size n j)
    (hpk : IsPeak n K (loss n K) a) (hl : 0 < loss n K a) :
    fraction n K a ∈ convexHull ℝ (stoichiometry n '' {j | 0 < K j}) := by
  have hTa : 0 < total n K a := by
    have hp : 0 ≤ particles n K a := add_nonneg (sum_nonneg fun i _ => hpk.1 i)
      (sum_nonneg fun j _ => complex_nonneg hK hpk.1 j)
    have : loss n K a = total n K a - particles n K a := rfl
    linarith
  by_contra hx
  obtain ⟨f, u, hfu, hux⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((Set.toFinite (stoichiometry n '' {j | 0 < K j})).isClosed_convexHull ℝ) hx
  classical
  have hf (v : ι → ℝ) : f v = ∑ i, f (Pi.single i 1) * v i := by
    have := LinearMap.pi_apply_eq_sum_univ f.toLinearMap v
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at this
    rw [this]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    congr 2
    funext k
    simp [Pi.single_apply, eq_comm]
  have hmain := peak_score_le hK hn hpk hl (fun i => f (Pi.single i 1)) u fun j hj => by
    have hpos : (0 : ℝ) < size n j := by exact_mod_cast (by have := hn j; omega : 0 < size n j)
    have h1 := hfu _ (subset_convexHull ℝ _ ⟨j, hj, rfl⟩)
    rw [hf] at h1
    simp only [stoichiometry, mul_div_assoc', ← sum_div] at h1
    exact ((div_lt_iff₀ hpos).mp h1).le
  rw [hf] at hux
  simp only [fraction, mul_div_assoc', ← sum_div] at hux
  exact absurd hmain (not_le.mpr ((lt_div_iff₀ hTa).mp hux))

/-- A peak outside the range of a declared list of complexes shows that another one forms. -/
theorem exists_undeclared_complex (hK : ∀ j, 0 ≤ K j) (hn : ∀ j, 2 ≤ size n j)
    (hpk : IsPeak n K (loss n K) a) (hl : 0 < loss n K a) (D : Set κ)
    (hout : fraction n K a ∉ convexHull ℝ (stoichiometry n '' D)) : ∃ j ∉ D, 0 < K j := by
  by_contra hcon
  push Not at hcon
  refine hout (convexHull_mono (Set.image_mono fun j hj => ?_) (peak_mem_convexHull hK hn hpk hl))
  by_contra hjD
  exact absurd hj (not_lt.mpr (hcon j hjD))

/-- Every continuous signal has a peak at each positive total concentration. -/
theorem exists_isPeak [Nonempty ι] (hK : ∀ j, 0 ≤ K j) (hn : ∀ j, 2 ≤ size n j)
    {signal : (ι → ℝ) → ℝ} (hs : Continuous signal) {T : ℝ} (hT : 0 < T) :
    ∃ a, IsPeak n K signal a ∧ total n K a = T := by
  set S : Set (ι → ℝ) := {a | (∀ i, 0 ≤ a i) ∧ total n K a = T} with hS
  have hclosed : IsClosed S := by
    have h1 : IsClosed {a : ι → ℝ | ∀ i, 0 ≤ a i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    exact h1.inter (isClosed_eq continuous_total continuous_const)
  have hsub : S ⊆ Set.Icc (fun _ => (0 : ℝ)) (fun _ => T) := fun a ha =>
    ⟨fun i => ha.1 i, fun i => (single_le_sum (fun i _ => ha.1 i) (mem_univ i)).trans
      ((sum_le_total hK ha.1).trans ha.2.le)⟩
  have hcomp : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed hsub
  obtain ⟨s, hs0, hsT⟩ := exists_scale (a := fun _ : ι => (1 : ℝ)) hK hn (fun _ => zero_le_one)
    (by simp [Fintype.card_pos]) hT
  obtain ⟨a, ha, hmax⟩ := hcomp.exists_isMaxOn
    ⟨_, fun i => mul_nonneg hs0.le zero_le_one, hsT⟩ hs.continuousOn
  exact ⟨a, ⟨ha.1, fun b hb hT' => hmax ⟨hb, hT'.trans ha.2⟩⟩, ha.2⟩

/-- At a peak the signal is positive as soon as some complex can form. -/
lemma loss_pos_of_isPeak (hK : ∀ j, 0 ≤ K j) (hn : ∀ j, 2 ≤ size n j) {j : κ} (hj : 0 < K j)
    (hpk : IsPeak n K (loss n K) a) (hT : 0 < total n K a) : 0 < loss n K a := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hn j
    simp [size] at this
  obtain ⟨s, hs0, hsT⟩ := exists_scale (a := fun _ : ι => (1 : ℝ)) hK hn (fun _ => zero_le_one)
    (by simp [Fintype.card_pos]) hT
  refine lt_of_lt_of_le ?_ (hpk.2 _ (fun i => mul_nonneg hs0.le zero_le_one) hsT)
  rw [loss_eq]
  have hsz (k : κ) : (0 : ℝ) < size n k - 1 := by
    have : (2 : ℝ) ≤ size n k := by exact_mod_cast hn k
    linarith
  refine sum_pos' (fun k _ => mul_nonneg (hsz k).le
    (complex_nonneg hK (fun i => mul_nonneg hs0.le zero_le_one) k)) ⟨j, mem_univ j, ?_⟩
  exact mul_pos (hsz j) (mul_pos hj (prod_pos fun i _ => pow_pos (by simpa using hs0) _))

/-- Job's rule, for any number of components. If only complex `j` forms, the peak composition is
its stoichiometry, for every binding constant and every total concentration. -/
theorem single_complex_peak (hK : ∀ j, 0 ≤ K j) (hn : ∀ j, 2 ≤ size n j) {j : κ} (hj : 0 < K j)
    (honly : ∀ k, 0 < K k → k = j) (hpk : IsPeak n K (loss n K) a) (hT : 0 < total n K a) :
    fraction n K a = stoichiometry n j := by
  have h := peak_mem_convexHull hK hn hpk (loss_pos_of_isPeak hK hn hj hpk hT)
  have hset : {k | 0 < K k} = {j} := Set.ext fun k =>
    ⟨fun hk => honly k hk, fun hk => by rw [Set.mem_singleton_iff.mp hk]; exact hj⟩
  simpa [hset] using h

/-- The range in `peak_mem_convexHull` is the best possible. Any convex set containing the peak
compositions for all binding constants contains every stoichiometry, and so their hull. -/
theorem convexHull_subset_of_forall_peak (hn : ∀ j, 2 ≤ size n j) {C : Set (ι → ℝ)}
    (hC : Convex ℝ C) {T : ℝ} (hT : 0 < T)
    (hall : ∀ K : κ → ℝ, (∀ j, 0 ≤ K j) → ∀ a, IsPeak n K (loss n K) a → total n K a = T →
      0 < loss n K a → fraction n K a ∈ C) :
    convexHull ℝ (Set.range (stoichiometry n)) ⊆ C := by
  classical
  refine convexHull_min ?_ hC
  rintro _ ⟨j, rfl⟩
  have hK : ∀ k, 0 ≤ (Pi.single j 1 : κ → ℝ) k := fun k => by
    by_cases h : k = j
    · subst h; simp
    · simp [h]
  have hj : 0 < (Pi.single j 1 : κ → ℝ) j := by simp
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hn j
    simp [size] at this
  obtain ⟨a, hpk, haT⟩ := exists_isPeak hK hn (continuous_loss (n := n)) hT
  have hT' : 0 < total n (Pi.single j 1) a := haT ▸ hT
  rw [← single_complex_peak hK hn hj (fun k hk => by
    by_contra h
    simp [h] at hk) hpk hT']
  exact hall _ hK a hpk haT (loss_pos_of_isPeak hK hn hj hpk hT')

/-- A composition determines the equilibrium state. -/
theorem state_unique (hK : ∀ j, 0 ≤ K j) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h : composition n K a = composition n K b) : a = b := by
  have hzero {x y : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
      (hxy : composition n K x = composition n K y) {i : ι} (hi : x i = 0) : y i = 0 := by
    have h0 : composition n K x i = 0 := by
      rw [composition, hi, zero_add]
      refine sum_eq_zero fun j _ => ?_
      rcases Nat.eq_zero_or_pos (n j i) with h | h
      · simp [h]
      · rw [complex, prod_eq_zero (mem_univ i) (by rw [hi, zero_pow h.ne']), mul_zero, mul_zero]
    have h1 : y i ≤ composition n K y i := le_add_of_nonneg_right
      (sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (complex_nonneg hK hy j))
    rw [← hxy, h0] at h1
    exact le_antisymm h1 (hy i)
  set l : ι → ℝ := fun i => Real.log (a i) - Real.log (b i) with hl
  have hab : a = fun i => b i * Real.exp (1 * l i) := by
    funext i
    rcases (hb i).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
      exact hzero hb ha h.symm h0.symm
    · have ha' : 0 < a i := lt_of_le_of_ne (ha i) fun h' => h0.ne' (hzero ha hb h h'.symm)
      rw [one_mul, hl]
      simp only
      rw [Real.exp_sub, Real.exp_log ha', Real.exp_log h0]
      field_simp
  have hterm (c r : ℝ) (hc : 0 ≤ c) : 0 ≤ r * (c * Real.exp (1 * r)) - r * c := by
    rw [one_mul]
    rcases le_total 0 r with hr | hr
    · nlinarith [mul_nonneg (mul_nonneg hr hc) (sub_nonneg.mpr (Real.one_le_exp hr))]
    · nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.mpr hr) hc)
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hr))]
  have hsum : ∑ i, (l i * a i - l i * b i) +
      ∑ j, ((∑ i, l i * n j i) * complex n K a j - (∑ i, l i * n j i) * complex n K b j) = 0 := by
    have e1 := sum_mul_composition (n := n) (K := K) (a := a) l
    have e2 := sum_mul_composition (n := n) (K := K) (a := b) l
    rw [h] at e1
    simp only [sum_sub_distrib]
    linarith
  have hA : ∀ i ∈ univ, 0 ≤ l i * a i - l i * b i := fun i _ => by
    rw [congrFun hab i]
    exact hterm _ _ (hb i)
  have hB : 0 ≤ ∑ j, ((∑ i, l i * n j i) * complex n K a j -
      (∑ i, l i * n j i) * complex n K b j) := sum_nonneg fun j _ => by
    have e : complex n K a j = complex n K b j * Real.exp (1 * ∑ i, l i * n j i) := by
      conv_lhs => rw [hab]
      exact complex_tilt l 1 j
    rw [e]
    exact hterm _ _ (complex_nonneg hK hb j)
  have hA0 := (sum_eq_zero_iff_of_nonneg hA).mp (le_antisymm (by linarith) (sum_nonneg hA))
  funext i
  have hi : l i * (a i - b i) = 0 := by linarith [hA0 i (mem_univ i)]
  rcases mul_eq_zero.mp hi with h0 | h0
  · rw [congrFun hab i, h0]
    simp
  · linarith

/-- Components `A = 0`, `B = 1`; complexes `AB = 0` and `AB₂ = 1`. -/
def pairAndTriple : Fin 2 → Fin 2 → ℕ := ![![1, 1], ![1, 2]]

/-- **A selective signal can leave the range.** Follow only `AB` while `AB₂` also forms. At every
peak the mixture has strictly more `A` than `B`, although `AB` has equal amounts and `AB₂` has
less `A`. This holds for all positive constants and every total concentration. -/
theorem selective_peak_gt_half {K : Fin 2 → ℝ} (hK : ∀ j, 0 < K j) {a : Fin 2 → ℝ}
    (hpk : IsPeak pairAndTriple K (fun x => complex pairAndTriple K x 0) a)
    (hT : 0 < total pairAndTriple K a) : 1 / 2 < fraction pairAndTriple K a 0 := by
  have hn : ∀ j, 2 ≤ size pairAndTriple j := by decide
  have hK' : ∀ j, 0 ≤ K j := fun j => (hK j).le
  have hc0 (x : Fin 2 → ℝ) : complex pairAndTriple K x 0 = K 0 * (x 0 * x 1) := by
    simp [complex, pairAndTriple]
  have hc1 (x : Fin 2 → ℝ) : complex pairAndTriple K x 1 = K 1 * (x 0 * x 1 ^ 2) := by
    simp [complex, pairAndTriple]
  have e00 : pairAndTriple 0 0 = 1 := rfl
  have e01 : pairAndTriple 0 1 = 1 := rfl
  have e10 : pairAndTriple 1 0 = 1 := rfl
  have e11 : pairAndTriple 1 1 = 2 := rfl
  have hX0 (x : Fin 2 → ℝ) : composition pairAndTriple K x 0 =
      x 0 + (K 0 * (x 0 * x 1) + K 1 * (x 0 * x 1 ^ 2)) := by
    simp only [composition, Fin.sum_univ_two, hc0, hc1, e00, e10, Nat.cast_one, one_mul]
  have hX1 (x : Fin 2 → ℝ) : composition pairAndTriple K x 1 =
      x 1 + (K 0 * (x 0 * x 1) + 2 * (K 1 * (x 0 * x 1 ^ 2))) := by
    simp only [composition, Fin.sum_univ_two, hc0, hc1, e01, e11, Nat.cast_one, one_mul,
      Nat.cast_ofNat]
  have htot (x : Fin 2 → ℝ) : total pairAndTriple K x =
      composition pairAndTriple K x 0 + composition pairAndTriple K x 1 := by
    simp [total, Fin.sum_univ_two]
  obtain ⟨ha, hmax⟩ := hpk
  -- The peak signal is positive, so both free concentrations are.
  have hprod : 0 < a 0 * a 1 := by
    obtain ⟨s, hs0, hsT⟩ := exists_scale (n := pairAndTriple) (a := fun _ => (1 : ℝ)) hK' hn
      (fun _ => zero_le_one) (by simp) hT
    have := hmax _ (fun i => mul_nonneg hs0.le zero_le_one) hsT
    simp only [hc0] at this
    have h2 : 0 < K 0 * (s * 1 * (s * 1)) := mul_pos (hK 0) (by positivity)
    exact (mul_pos_iff_of_pos_left (hK 0)).mp (h2.trans_le this)
  have h0 : 0 < a 0 := lt_of_le_of_ne (ha 0) fun h => by simp [← h] at hprod
  have h1 : 0 < a 1 := lt_of_le_of_ne (ha 1) fun h => by simp [← h] at hprod
  rw [fraction, lt_div_iff₀ hT, htot]
  by_contra hcon
  push Not at hcon
  have hAB : composition pairAndTriple K a 0 ≤ composition pairAndTriple K a 1 := by linarith
  rw [hX0, hX1] at hAB
  set w := K 1 * (a 0 * a 1 ^ 2) with hw
  have hw0 : 0 < w := mul_pos (hK 1) (by positivity)
  set q := a 1 + 3 * w with hq
  have haq : a 0 < q := by linarith
  -- Trade free `B` for free `A` at constant signal; the total falls.
  set u := (1 + q / a 0) / 2 with hu
  have hqa : 1 < q / a 0 := (one_lt_div h0).mpr haq
  have hu1 : 1 < u := by linarith
  have hu0 : 0 < u := by linarith
  have hua : a 0 * u < q := by
    have : u < q / a 0 := by linarith
    have := (lt_div_iff₀ h0).mp this
    linarith
  set b : Fin 2 → ℝ := ![a 0 * u, a 1 / u] with hb
  have hb0 : b 0 = a 0 * u := rfl
  have hb1 : b 1 = a 1 / u := rfl
  have hbn : ∀ i, 0 ≤ b i := fun i => by
    fin_cases i
    · exact (mul_pos h0 hu0).le
    · exact (div_pos h1 hu0).le
  have hbb : b 0 * b 1 = a 0 * a 1 := by rw [hb0, hb1]; field_simp
  have hlt : total pairAndTriple K b < total pairAndTriple K a := by
    have hb2 : K 1 * (b 0 * b 1 ^ 2) = w / u := by rw [hb0, hb1, hw]; field_simp
    rw [htot, htot, hX0, hX1, hX0, hX1, hbb, hb2, hb0, hb1, ← hw]
    have key : a 0 * u + q / u < a 0 + q := by
      have : a 0 + q - (a 0 * u + q / u) = (u - 1) * (q - a 0 * u) / u := by field_simp; ring
      have := div_pos (mul_pos (sub_pos.mpr hu1) (sub_pos.mpr hua)) hu0
      linarith
    have hsplit : q / u = a 1 / u + 3 * (w / u) := by rw [hq]; ring
    linarith
  obtain ⟨s, hs, hsT⟩ := exists_scale hK' hn hbn
    (by rw [Fin.sum_univ_two, hb0, hb1]; positivity) hT
  have hs1 : 1 < s := by
    by_contra h
    have := total_scale_le (n := pairAndTriple) hK' hbn hs.le (not_lt.mp h)
    linarith
  have hle := hmax _ (fun i => mul_nonneg hs.le (hbn i)) hsT
  simp only [hc0] at hle
  have hle' := le_of_mul_le_mul_left hle (hK 0)
  have : s * b 0 * (s * b 1) = s ^ 2 * (a 0 * a 1) := by rw [← hbb]; ring
  rw [this] at hle'
  have : 1 < s ^ 2 := one_lt_pow₀ hs1 two_ne_zero
  nlinarith

/-- For the same two complexes a particle-loss peak has between one third and one half `A`. -/
theorem particle_peak_mem_Icc {K : Fin 2 → ℝ} (hK : ∀ j, 0 < K j) {a : Fin 2 → ℝ}
    (hpk : IsPeak pairAndTriple K (loss pairAndTriple K) a)
    (hT : 0 < total pairAndTriple K a) :
    fraction pairAndTriple K a 0 ∈ Set.Icc (1 / 3 : ℝ) (1 / 2) := by
  have hn : ∀ j, 2 ≤ size pairAndTriple j := by decide
  have hK' : ∀ j, 0 ≤ K j := fun j => (hK j).le
  have hl := loss_pos_of_isPeak hK' hn (hK 0) hpk hT
  have e00 : pairAndTriple 0 0 = 1 := rfl
  have e10 : pairAndTriple 1 0 = 1 := rfl
  have hs0 : size pairAndTriple 0 = 2 := by decide
  have hs1 : size pairAndTriple 1 = 3 := by decide
  have hup := peak_score_le hK' hn hpk hl ![1, 0] (1 / 2) fun j _ => by
    fin_cases j <;> norm_num [hs0, hs1, Fin.sum_univ_two, e00, e10]
  have hlo := peak_score_le hK' hn hpk hl ![-1, 0] (-(1 / 3)) fun j _ => by
    fin_cases j <;> norm_num [hs0, hs1, Fin.sum_univ_two, e00, e10]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
    add_zero, neg_mul] at hup hlo
  rw [fraction, Set.mem_Icc, le_div_iff₀ hT, div_le_iff₀ hT]
  constructor <;> linarith

end

end FormalChem.AnalyticalChemistry.ContinuousVariation
