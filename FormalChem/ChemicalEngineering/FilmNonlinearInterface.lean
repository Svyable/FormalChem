module

public import FormalChem.ChemicalEngineering.FilmInterfacialResistance
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Nonlinear interfacial kinetics in two-film transfer

The pressure drop between the two interface coordinates is a function of signed flux.
Eliminating the two film coordinates gives one scalar balance. Its exact finite-difference
identity controls the change in flux, including when the direction of transfer reverses.

For the illustrative symmetric law `N = k sinh (β Δ)`, the linearized interface and
the zero-resistance interface give strict bounds on the flux magnitude away from equilibrium.
The former also gives the exact derivative of the coupled response at zero drive.

## Physical Scope

- **Premise structure**. `NonlinearInterface` couples the two film laws of `FilmTheory`
  to a prescribed pressure jump `Φ N`. A linear jump recovers `ResistiveInterface`.
- **Physical idealizations**. Planar, steady, nonreacting films, no interface storage,
  constant transfer coefficients, fixed positive Henry slope and one common flux.
- **Validity regime**. The jump is continuous and nondecreasing for existence, and vanishes
  at zero for sign consistency. For the symmetric law, the flux scale k and inverse pressure
  scale β are positive and β times the pressure jump is dimensionless.
- **Failure modes**. A decreasing jump can cancel the film resistance. A discontinuous
  jump can leave unattainable drives. The symmetric law is a constitutive assumption,
  with no claim of a microscopic derivation or a universal kinetic law.
- **Regime-independent results**. The secant identity holds for any nondecreasing jump
  and nonnegative series resistance, even without continuity or normalization at zero.

Film convention and background as in `FilmTheory`, Treybal, *Mass-Transfer Operations*,
3rd ed. (1980), Ch. 3. The nonlinear law here is an explicit model extension.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.FilmTheory

open Filter Set Topology

noncomputable section

variable {a x D : ℝ} {Φ : ℝ → ℝ}

/-- The drop increments in the films and at the interface have the same sign.
Thus the two absolute increments account for the *entire* change in drive. -/
theorem series_secant_identity (ha : 0 ≤ a) (hΦ : Monotone Φ) (x y : ℝ) :
    |a * x + Φ x - (a * y + Φ y)| = a * |x - y| + |Φ x - Φ y| := by
  rcases le_total x y with h | h
  · have hf := hΦ h
    rw [abs_of_nonpos (sub_nonpos.mpr (add_le_add (mul_le_mul_of_nonneg_left h ha) hf)),
      abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr hf)]
    ring
  · have hf := hΦ h
    rw [abs_of_nonneg (sub_nonneg.mpr (add_le_add (mul_le_mul_of_nonneg_left h ha) hf)),
      abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr hf)]
    ring

/-- Strict ordering comes from the films, even if the interface law has plateaus. -/
theorem series_strictMono (ha : 0 < a) (hΦ : Monotone Φ) :
    StrictMono (fun n => a * n + Φ n) :=
  fun _ _ h => add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha) (hΦ h.le)

/-- Every signed drive has exactly one flux. The bracket uses the actual zero-flux jump,
so no assumption on its value is needed. -/
theorem series_existsUnique (ha : 0 < a) (hΦ : Monotone Φ) (hc : Continuous Φ) (D : ℝ) :
    ∃! n : ℝ, a * n + Φ n = D := by
  let u := (D - Φ 0) / a
  have hu : a * u + Φ 0 = D := by
    rw [show a * u = D - Φ 0 from mul_div_cancel₀ _ ha.ne', sub_add_cancel]
  have hf : Continuous (fun n => a * n + Φ n) := (continuous_const.mul continuous_id).add hc
  have hl : a * min 0 u + Φ (min 0 u) ≤ D :=
    (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le)
      (hΦ (min_le_left _ _))).trans_eq hu
  have hr : D ≤ a * max 0 u + Φ (max 0 u) :=
    hu.symm.trans_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha.le)
      (hΦ (le_max_left _ _)))
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc
    ((min_le_left 0 u).trans (le_max_left 0 u)) hf.continuousOn
    (show D ∈ Icc (a * min 0 u + Φ (min 0 u)) (a * max 0 u + Φ (max 0 u)) from ⟨hl, hr⟩)
  exact ⟨x, hx, fun _ hy => (series_strictMono ha hΦ).injective (hy.trans hx.symm)⟩

/-- Inverse of the total pressure-drop map, used under the hypotheses of
`series_existsUnique`. -/
def seriesResponse (a : ℝ) (Φ : ℝ → ℝ) : ℝ → ℝ :=
  Function.invFun fun n => a * n + Φ n

/-- The inverse selects the physical balance for every drive. -/
theorem seriesResponse_balance (ha : 0 < a) (hΦ : Monotone Φ) (hc : Continuous Φ) (D : ℝ) :
    a * seriesResponse a Φ D + Φ (seriesResponse a Φ D) = D :=
  Function.rightInverse_invFun (f := fun n => a * n + Φ n)
    (fun d => (series_existsUnique ha hΦ hc d).exists) D

/-- With a passive zero point, the response vanishes at zero drive. -/
theorem seriesResponse_zero (ha : 0 < a) (hΦ : Monotone Φ) (h0 : Φ 0 = 0) :
    seriesResponse a Φ 0 = 0 := by
  have h := Function.leftInverse_invFun (series_strictMono ha hΦ).injective 0
  simpa only [seriesResponse, mul_zero, h0, add_zero] using h

/-- Every local slope of the response is controlled by the films alone.
For zero jump this estimate is an equality at every pair of drives. -/
theorem seriesResponse_bound (ha : 0 < a) (hΦ : Monotone Φ) (hc : Continuous Φ) (d e : ℝ) :
    |seriesResponse a Φ d - seriesResponse a Φ e| ≤ |d - e| / a := by
  have h := series_secant_identity ha.le hΦ (seriesResponse a Φ d) (seriesResponse a Φ e)
  rw [seriesResponse_balance ha hΦ hc, seriesResponse_balance ha hΦ hc] at h
  rw [le_div_iff₀ ha, mul_comm, h]
  exact le_add_of_nonneg_right (abs_nonneg _)

/-- Differentiation through the coupled problem only requires the derivative of the
jump at the operating flux and a nonzero total differential resistance. -/
theorem seriesResponse_hasDerivAt (ha : 0 < a) (hΦ : Monotone Φ) (hc : Continuous Φ)
    {r : ℝ} (hr : HasDerivAt Φ r (seriesResponse a Φ D)) (hn : a + r ≠ 0) :
    HasDerivAt (seriesResponse a Φ) (a + r)⁻¹ D := by
  have hg : ContinuousAt (seriesResponse a Φ) D := by
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨ε * a, mul_pos hε ha, fun {d} hd => ?_⟩
    rw [Real.dist_eq] at hd ⊢
    exact (seriesResponse_bound ha hΦ hc d D).trans_lt ((div_lt_iff₀ ha).mpr hd)
  have hf : HasDerivAt (fun n => a * n + Φ n) (a + r) (seriesResponse a Φ D) := by
    simpa only [mul_one] using! ((hasDerivAt_id' _).const_mul a).fun_add hr
  exact HasDerivAt.of_local_left_inverse hg hf hn
    (Eventually.of_forall (seriesResponse_balance ha hΦ hc))

/-- Gas and liquid film laws, with a kinetic jump on the pressure basis. -/
structure NonlinearInterface (kG kL m : ℝ) (Φ : ℝ → ℝ) (pG cL ci pi N : ℝ) : Prop where
  gas : N = kG * (pG - pi)
  liquid : N = kL * (ci - cL)
  kinetic : pi - m * ci = Φ N

variable {kG kL m R pG cL ci pi N : ℝ}

/-- The earlier linear model is embedded without positivity or nonzero-flux conditions. -/
theorem nonlinearInterface_linear_iff :
    NonlinearInterface kG kL m (fun n => R * n) pG cL ci pi N ↔
      ResistiveInterface kG kL m R pG cL ci pi N :=
  ⟨fun h => ⟨h.gas, h.liquid, h.kinetic⟩, fun h => ⟨h.gas, h.liquid, h.kinetic⟩⟩

/-- Eliminate and reconstruct both interface coordinates without dividing by the flux. -/
theorem nonlinearInterface_iff (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m) :
    NonlinearInterface kG kL m Φ pG cL ci pi N ↔
      totalResistance kG kL m * N + Φ N = pG - m * cL ∧
      ci = cL + N / kL ∧ pi = pG - N / kG := by
  have he : N = kG * (pG - pi) ↔ pi = pG - N / kG := by
    rw [mul_comm, ← div_eq_iff hg.ne']
    constructor <;> intro h <;> linarith only [h]
  have hf : N = kL * (ci - cL) ↔ ci = cL + N / kL := by
    rw [mul_comm, ← div_eq_iff hl.ne']
    constructor <;> intro h <;> linarith only [h]
  have heq : pG - N / kG - m * (cL + N / kL) =
      pG - m * cL - totalResistance kG kL m * N := by
    rw [(resistances_in_series hg hl hm).1, gasResistance, liquidResistance]
    ring
  constructor
  · intro h
    have hc := hf.mp h.liquid
    have hp := he.mp h.gas
    refine ⟨?_, hc, hp⟩
    have hk := h.kinetic
    rw [hc, hp, heq] at hk
    linarith only [hk]
  · rintro ⟨h, hc, hp⟩
    refine ⟨he.mpr hp, hf.mpr hc, ?_⟩
    rw [hc, hp, heq]
    linarith only [h]

private theorem films_pos (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m) :
    0 < totalResistance kG kL m := by
  rw [← resistiveTotal_zero hg hl hm]
  exact resistiveTotal_pos hg hl hm le_rfl

/-- There is exactly one full flux, liquid coordinate and pressure triple.
The kinetic law need not be strictly increasing. -/
theorem nonlinearInterface_existsUnique (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m)
    (hΦ : Monotone Φ) (hc : Continuous Φ) :
    ∃! z : ℝ × ℝ × ℝ, NonlinearInterface kG kL m Φ pG cL z.2.1 z.2.2 z.1 := by
  obtain ⟨n, hn, hu⟩ := series_existsUnique (films_pos hg hl hm) hΦ hc (pG - m * cL)
  refine ⟨(n, cL + n / kL, pG - n / kG), (nonlinearInterface_iff hg hl hm).mpr
    ⟨hn, rfl, rfl⟩, ?_⟩
  intro z hz
  obtain ⟨hN, hC, hP⟩ := (nonlinearInterface_iff hg hl hm).mp hz
  have he := hu _ hN
  exact Prod.ext he (Prod.ext (hC.trans (congrArg (fun t => cL + t / kL) he))
    (hP.trans (congrArg (fun t => pG - t / kG) he)))

/-- Any physical solution realizes the inverse response at its actual bulk drive.
Uniqueness at an attained drive only uses monotonicity. -/
theorem NonlinearInterface.flux_eq (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m)
    (hΦ : Monotone Φ) (s : NonlinearInterface kG kL m Φ pG cL ci pi N) :
    N = seriesResponse (totalResistance kG kL m) Φ (pG - m * cL) := by
  rw [← ((nonlinearInterface_iff hg hl hm).mp s).1]
  exact (Function.leftInverse_invFun (series_strictMono (films_pos hg hl hm) hΦ).injective N).symm

/-- The bulk drive has exactly the sign of the flux, including equilibrium. -/
theorem NonlinearInterface.sign_iff (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m)
    (hΦ : Monotone Φ) (h0 : Φ 0 = 0) (s : NonlinearInterface kG kL m Φ pG cL ci pi N) :
    (0 < N ↔ m * cL < pG) ∧ (N = 0 ↔ pG = m * cL) ∧ (N < 0 ↔ pG < m * cL) := by
  have hb := ((nonlinearInterface_iff hg hl hm).mp s).1
  have hf := series_strictMono (films_pos hg hl hm) hΦ
  have hz : N = 0 ↔ totalResistance kG kL m * N + Φ N =
      totalResistance kG kL m * 0 + Φ 0 := hf.injective.eq_iff.symm
  have hp := (hf.lt_iff_lt (a := 0) (b := N)).symm
  have hn := (hf.lt_iff_lt (a := N) (b := 0)).symm
  simpa only [mul_zero, h0, add_zero, hb, sub_pos, sub_eq_zero, sub_neg] using
    And.intro hp (And.intro hz hn)

/-- A cubic pressure jump with nonzero flux witnesses the nonlinear premises. -/
theorem nonlinearInterface_nonempty :
    NonlinearInterface 2 4 2 (fun n => n ^ 3 / 4) 6 1 (3 / 2) 5 2 := by
  constructor <;> norm_num

private theorem totalResistance_add (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m) (R : ℝ) :
    totalResistance kG kL m + R = resistiveTotal kG kL m R := by
  rw [(resistances_in_series hg hl hm).1, resistiveTotal]

/-- Exact errors of *both* linear comparators in signed transfer. The zero-jump model
overpredicts flux magnitude by the kinetic drop divided by film resistance. The model
with resistance R underpredicts precisely when the actual jump is smaller in magnitude
than its linear substitute evaluated at the actual flux. -/
theorem NonlinearInterface.comparison_gaps (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m)
    (hR : 0 ≤ R) (hΦ : Monotone Φ) (h0 : Φ 0 = 0)
    (s : NonlinearInterface kG kL m Φ pG cL ci pi N) :
    resistiveTotal kG kL m R * (|N| - |resistiveFlux kG kL m R pG cL|) =
      R * |N| - |Φ N| ∧
    totalResistance kG kL m * (|resistiveFlux kG kL m 0 pG cL| - |N|) = |Φ N| := by
  have hb := series_secant_identity (films_pos hg hl hm).le hΦ N 0
  rw [((nonlinearInterface_iff hg hl hm).mp s).1, mul_zero, h0, add_zero,
    sub_zero, sub_zero, sub_zero] at hb
  have he (r : ℝ) (hr : 0 ≤ r) :
      resistiveTotal kG kL m r * |resistiveFlux kG kL m r pG cL| = |pG - m * cL| := by
    have ht := resistiveTotal_pos hg hl hm hr
    rw [resistiveFlux, abs_div, abs_of_pos ht, mul_div_cancel₀ _ ht.ne']
  constructor
  · rw [mul_sub, he R hR, hb, ← totalResistance_add hg hl hm]
    ring
  · rw [mul_sub, ← resistiveTotal_zero hg hl hm, he 0 le_rfl, resistiveTotal_zero hg hl hm, hb]
    ring

/-- A passive jump dominated at the observed flux by a linear law gives sharp bounds.
The two bounding laws themselves realize the respective endpoints. -/
theorem NonlinearInterface.flux_bounds (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m)
    (hR : 0 ≤ R) (hΦ : Monotone Φ) (h0 : Φ 0 = 0)
    (s : NonlinearInterface kG kL m Φ pG cL ci pi N) (hb : |Φ N| ≤ R * |N|) :
    |resistiveFlux kG kL m R pG cL| ≤ |N| ∧ |N| ≤ |resistiveFlux kG kL m 0 pG cL| := by
  obtain ⟨h, h'⟩ := s.comparison_gaps hg hl hm hR hΦ h0
  constructor
  · apply sub_nonneg.mp
    refine nonneg_of_mul_nonneg_right ?_ (resistiveTotal_pos hg hl hm hR)
    rw [h]
    exact sub_nonneg.mpr hb
  · apply sub_nonneg.mp
    refine nonneg_of_mul_nonneg_right ?_ (films_pos hg hl hm)
    rw [h']
    exact abs_nonneg _

variable {k β Δ : ℝ}

/-- The pressure jump corresponding to the symmetric, bidirectional sinh response. -/
def sinhJump (k β N : ℝ) : ℝ := Real.arsinh (N / k) / β

/-- The inverse law is exact for positive kinetic and inverse pressure scales. -/
theorem sinhJump_iff (hk : 0 < k) (hβ : 0 < β) :
    Δ = sinhJump k β N ↔ N = k * Real.sinh (β * Δ) := by
  rw [sinhJump, eq_div_iff hβ.ne', mul_comm Δ, ← Real.sinh_inj, Real.sinh_arsinh,
    eq_comm, div_eq_iff hk.ne', mul_comm]

private theorem sinhJump_mono (hk : 0 < k) (hβ : 0 < β) : Monotone (sinhJump k β) :=
  fun _ _ h => div_le_div_of_nonneg_right
    (Real.arsinh_le_arsinh.mpr (div_le_div_of_nonneg_right h hk.le)) hβ.le

private theorem sinhJump_cont (k β : ℝ) : Continuous (sinhJump k β) :=
  (continuous_id.div_const k).arsinh.div_const β

/-- The original three physical equations determine one triple in both directions
of transfer. The last equation is the given forward kinetic relation. -/
theorem sinhInterface_existsUnique (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m)
    (hk : 0 < k) (hβ : 0 < β) (pG cL : ℝ) :
    ∃! z : ℝ × ℝ × ℝ, z.1 = kG * (pG - z.2.2) ∧ z.1 = kL * (z.2.1 - cL) ∧
      z.1 = k * Real.sinh (β * (z.2.2 - m * z.2.1)) := by
  have he (z : ℝ × ℝ × ℝ) :
      NonlinearInterface kG kL m (sinhJump k β) pG cL z.2.1 z.2.2 z.1 ↔
        z.1 = kG * (pG - z.2.2) ∧ z.1 = kL * (z.2.1 - cL) ∧
        z.1 = k * Real.sinh (β * (z.2.2 - m * z.2.1)) :=
    ⟨fun h => ⟨h.gas, h.liquid, (sinhJump_iff hk hβ).mp h.kinetic⟩,
      fun h => ⟨h.1, h.2.1, (sinhJump_iff hk hβ).mpr h.2.2⟩⟩
  simpa only [he] using nonlinearInterface_existsUnique (pG := pG) (cL := cL)
    hg hl hm (sinhJump_mono hk hβ) (sinhJump_cont k β)

private theorem sinhJump_deriv_zero (k β : ℝ) :
    HasDerivAt (sinhJump k β) (1 / (k * β)) 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).div_const k).arsinh.div_const β
  change HasDerivAt (fun n => Real.arsinh (n / k) / β) (1 / (k * β)) 0
  simpa [div_eq_mul_inv, mul_comm] using h

/-- The small-flux kinetic resistance is a positive two-sided limit at equilibrium. -/
theorem sinhJump_resistance_limit (hk : 0 < k) (hβ : 0 < β) :
    0 < 1 / (k * β) ∧
      Tendsto (fun n => sinhJump k β n / n) (𝓝[≠] 0) (𝓝 (1 / (k * β))) := by
  refine ⟨one_div_pos.mpr (mul_pos hk hβ), ?_⟩
  have hz : sinhJump k β 0 = 0 := by simp [sinhJump]
  simpa only [zero_add, hz, sub_zero, smul_eq_mul, div_eq_inv_mul] using
    (sinhJump_deriv_zero k β).tendsto_slope_zero

/-- The *coupled* conductance at zero drive equals the earlier linear conductance
with exactly the limiting kinetic resistance, including both film contributions. -/
theorem sinhResponse_deriv_zero (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m)
    (hk : 0 < k) (hβ : 0 < β) :
    HasDerivAt (seriesResponse (totalResistance kG kL m) (sinhJump k β))
      (resistiveTotal kG kL m (1 / (k * β)))⁻¹ 0 := by
  have ha := films_pos hg hl hm
  have hΦ := sinhJump_mono hk hβ
  rw [← totalResistance_add hg hl hm]
  apply seriesResponse_hasDerivAt ha hΦ (sinhJump_cont k β)
  · rw [seriesResponse_zero ha hΦ (by simp [sinhJump])]
    exact sinhJump_deriv_zero k β
  · exact (add_pos ha (one_div_pos.mpr (mul_pos hk hβ))).ne'

private theorem arsinh_abs_lt (hx : x ≠ 0) : |Real.arsinh x| < |x| := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [abs_of_neg (Real.arsinh_neg_iff.mpr h), abs_of_neg h, neg_lt_neg_iff,
      ← Real.sinh_lt_sinh, Real.sinh_arsinh]
    exact Real.sinh_lt_self_iff.mpr h
  · rw [abs_of_pos (Real.arsinh_pos_iff.mpr h), abs_of_pos h,
      ← Real.sinh_lt_sinh, Real.sinh_arsinh]
    exact Real.self_lt_sinh_iff.mpr h

/-- The tangent law strictly overestimates the magnitude of every nonzero kinetic drop. -/
theorem sinhJump_strict_bounds (hk : 0 < k) (hβ : 0 < β) (hn : N ≠ 0) :
    0 < |sinhJump k β N| ∧ |sinhJump k β N| < 1 / (k * β) * |N| := by
  have hx := div_ne_zero hn hk.ne'
  constructor
  · exact abs_pos.mpr (div_ne_zero (mt Real.arsinh_eq_zero_iff.mp hx) hβ.ne')
  · rw [sinhJump, abs_div, abs_of_pos hβ]
    calc
      _ < |N / k| / β := div_lt_div_of_pos_right (arsinh_abs_lt hx) hβ
      _ = _ := by rw [abs_div, abs_of_pos hk]; ring

/-- At every nonzero flux the tangent model strictly underpredicts transfer magnitude
and the ideal interface strictly overpredicts it. -/
theorem sinhInterface_strict_flux_bounds (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m)
    (hk : 0 < k) (hβ : 0 < β)
    (s : NonlinearInterface kG kL m (sinhJump k β) pG cL ci pi N) (hn : N ≠ 0) :
    |resistiveFlux kG kL m (1 / (k * β)) pG cL| < |N| ∧
    |N| < |resistiveFlux kG kL m 0 pG cL| := by
  have hr := (one_div_pos.mpr (mul_pos hk hβ)).le
  obtain ⟨h, h'⟩ := s.comparison_gaps hg hl hm hr (sinhJump_mono hk hβ) (by simp [sinhJump])
  obtain ⟨hlow, hhigh⟩ := sinhJump_strict_bounds hk hβ hn
  constructor
  · apply sub_pos.mp
    refine pos_of_mul_pos_right ?_ (resistiveTotal_pos hg hl hm hr).le
    rw [h]
    exact sub_pos.mpr hhigh
  · apply sub_pos.mp
    refine pos_of_mul_pos_right ?_ (films_pos hg hl hm).le
    rw [h']
    exact hlow

end
end FormalChem.ChemicalEngineering.FilmTheory
