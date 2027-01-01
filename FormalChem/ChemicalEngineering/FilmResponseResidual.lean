module

public import FormalChem.ChemicalEngineering.FilmNonlinearInterface

/-!
# Sharp flux certificates from a pressure residual

An approximate flux can be checked by evaluating the forward pressure balance once.
A lower bound on every kinetic secant gives an improved error coefficient. Conversely,
that improved bound over all pairs of drives forces exactly the same kinetic restriction.
A linear jump attains the least uniform coefficient even if the class allows nonlinear laws.

For the fixed symmetric hyperbolic-sine law the film-only estimate is strict for
each distinct pair of finite drives. Its uniform coefficient is nevertheless optimal.
A family of explicit large fluxes rules out any fixed positive improvement.

## Physical Scope

- **Premise structure**. The existing `NonlinearInterface` supplies both film balances
  and the kinetic jump in the pressure convention of `FilmNonlinearInterface`.
- **Physical idealizations**. Two planar, steady, nonreacting films have fixed positive
  conductances, a positive Henry slope and a common signed flux.
- **Validity regime**. The residual bound uses a nondecreasing jump at an attained drive.
  The all-drive results assume continuity. The lower secant resistance is nonnegative.
  The symmetric law assumes positive flux and inverse-pressure scales with unrestricted
  signed drive. No claim is made that the empirical law holds at arbitrarily high flux.
- **Failure modes**. A tangent resistance at one point need not bound secants elsewhere.
  A pressure residual alone cannot control flux if the kinetic jump cancels the film drop.
- **Regime-independent results**. The scalar certificates use only pressure balance,
  positive series resistance and monotonicity. The residual is deterministic.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.FilmTheory

noncomputable section

variable {a r N D : ℝ} {Φ : ℝ → ℝ}

/-- One evaluation at a trial flux bounds its error against any solution.
Equality holds exactly when the kinetic jump is unchanged. -/
theorem series_residual_bound (ha : 0 < a) (hΦ : Monotone Φ) (hb : a * N + Φ N = D)
    (x : ℝ) :
    |x - N| ≤ |a * x + Φ x - D| / a ∧
      (|x - N| = |a * x + Φ x - D| / a ↔ Φ x = Φ N) := by
  have h := series_secant_identity ha.le hΦ x N
  rw [hb] at h
  rw [le_div_iff₀ ha, eq_div_iff ha.ne', h, mul_comm _ a]
  exact ⟨le_add_of_nonneg_right (abs_nonneg _), by simp [sub_eq_zero]⟩

/-- A larger effective resistance is valid for all inverse increments precisely when
the interface provides that additional resistance on every secant. -/
theorem seriesResponse_secant_iff (ha : 0 < a) (hr : 0 ≤ r) (hΦ : Monotone Φ)
    (hc : Continuous Φ) :
    (∀ d e, |seriesResponse a Φ d - seriesResponse a Φ e| ≤ |d - e| / (a + r)) ↔
      ∀ x y, r * |x - y| ≤ |Φ x - Φ y| := by
  have ht := add_pos_of_pos_of_nonneg ha hr
  have test (x y : ℝ) :
      |x - y| ≤ |a * x + Φ x - (a * y + Φ y)| / (a + r) ↔
        r * |x - y| ≤ |Φ x - Φ y| := by
    rw [le_div_iff₀ ht, series_secant_identity ha.le hΦ, mul_comm _ (a + r),
      add_mul, add_le_add_iff_left]
  constructor
  · intro h x y
    have hleft (t : ℝ) : seriesResponse a Φ (a * t + Φ t) = t :=
      Function.leftInverse_invFun (series_strictMono ha hΦ).injective t
    have hp := h (a * x + Φ x) (a * y + Φ y)
    rw [hleft, hleft] at hp
    exact (test x y).mp hp
  · intro h d e
    have hp := (test (seriesResponse a Φ d) (seriesResponse a Φ e)).mpr (h _ _)
    rwa [seriesResponse_balance ha hΦ hc, seriesResponse_balance ha hΦ hc] at hp

/-- Among all passive laws with lower secant resistance `r`, the best universal response
coefficient is exactly `1 / (a + r)`. Taking `r = 0` gives the film-only optimum. -/
theorem seriesResponse_uniform_bound_iff (ha : 0 < a) (hr : 0 ≤ r) (C : ℝ) :
    (∀ Ψ : ℝ → ℝ, Monotone Ψ → Continuous Ψ → Ψ 0 = 0 →
      (∀ x y, r * |x - y| ≤ |Ψ x - Ψ y|) →
        ∀ d e, |seriesResponse a Ψ d - seriesResponse a Ψ e| ≤ C * |d - e|) ↔
      1 / (a + r) ≤ C := by
  constructor
  · intro h
    let Ψ : ℝ → ℝ := fun t => r * t
    have hm : Monotone Ψ := fun _ _ hxy => mul_le_mul_of_nonneg_left hxy hr
    have hc : Continuous Ψ := continuous_const.mul continuous_id
    have hz : Ψ 0 = 0 := mul_zero _
    have hs (x y : ℝ) : r * |x - y| ≤ |Ψ x - Ψ y| := by
      unfold Ψ
      rw [← mul_sub, abs_mul, abs_of_nonneg hr]
    have hp := h Ψ hm hc hz hs (a * 1 + Ψ 1) 0
    have h1 : seriesResponse a Ψ (a * 1 + Ψ 1) = 1 :=
      Function.leftInverse_invFun (series_strictMono ha hm).injective 1
    rw [h1, seriesResponse_zero ha hm hz] at hp
    have ht := add_pos_of_pos_of_nonneg ha hr
    apply (div_le_iff₀ ht).mpr
    simpa [Ψ, abs_of_pos ht] using hp
  · intro h Ψ hm hc _ hs d e
    have hp := (seriesResponse_secant_iff ha hr hm hc).mpr hs d e
    rw [div_eq_inv_mul] at hp
    rw [one_div] at h
    exact hp.trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))

variable {kG kL m pG cL ci pi : ℝ}

/-- Test a trial flux using the bulk coordinates. No surface data or continuity
assumption is required once a physical solution is given. -/
theorem NonlinearInterface.residual_bound (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m)
    (hΦ : Monotone Φ) (s : NonlinearInterface kG kL m Φ pG cL ci pi N) (x : ℝ) :
    let A := totalResistance kG kL m
    let err := |A * x + Φ x - (pG - m * cL)| / A
    |x - N| ≤ err ∧ (|x - N| = err ↔ Φ x = Φ N) := by
  have ha : 0 < totalResistance kG kL m := by
    rw [← resistiveTotal_zero hg hl hm]
    exact resistiveTotal_pos hg hl hm le_rfl
  exact series_residual_bound ha hΦ ((nonlinearInterface_iff hg hl hm).mp s).1 x

/-- Nonnegative bulk coordinates imply nonnegative surface coordinates in both directions. -/
theorem NonlinearInterface.surface_nonneg (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m)
    (hΦ : Monotone Φ) (h0 : Φ 0 = 0) (hp : 0 ≤ pG) (hc : 0 ≤ cL)
    (s : NonlinearInterface kG kL m Φ pG cL ci pi N) : 0 ≤ ci ∧ 0 ≤ pi := by
  obtain ⟨_, hci, hpi⟩ := (nonlinearInterface_iff hg hl hm).mp s
  have hk := s.kinetic
  rcases le_total 0 N with h | h
  · have hdrop := hΦ h
    rw [h0] at hdrop
    have hi : 0 ≤ ci := by
      rw [hci]
      exact add_nonneg hc (div_nonneg h hl.le)
    exact ⟨hi, by linarith only [mul_nonneg hm.le hi, hk, hdrop]⟩
  · have hdrop := hΦ h
    rw [h0] at hdrop
    have hi : 0 ≤ pi := by
      rw [hpi]
      exact sub_nonneg.mpr ((div_nonpos_of_nonpos_of_nonneg h hg.le).trans hp)
    exact ⟨nonneg_of_mul_nonneg_right (by linarith only [hi, hk, hdrop]) hm, hi⟩

variable {k β : ℝ}

private theorem sinhJump_regular (hk : 0 < k) (hβ : 0 < β) :
    StrictMono (sinhJump k β) ∧ Continuous (sinhJump k β) := by
  refine ⟨?_, (continuous_id.div_const k).arsinh.div_const β⟩
  intro x y h
  exact div_lt_div_of_pos_right (Real.arsinh_lt_arsinh.mpr (div_lt_div_of_pos_right h hk)) hβ

/-- For the symmetric law every pair of distinct finite drives gives a strict improvement
on the film-only estimate. -/
theorem sinhResponse_strict_bound (ha : 0 < a) (hk : 0 < k) (hβ : 0 < β)
    {d e : ℝ} (hne : d ≠ e) :
    |seriesResponse a (sinhJump k β) d - seriesResponse a (sinhJump k β) e| < |d - e| / a := by
  obtain ⟨hs, hc⟩ := sinhJump_regular hk hβ
  have hd := seriesResponse_balance ha hs.monotone hc d
  have he := seriesResponse_balance ha hs.monotone hc e
  have hp := series_residual_bound ha hs.monotone he (seriesResponse a (sinhJump k β) d)
  rw [hd] at hp
  refine lt_of_le_of_ne hp.1 (fun heq => hne ?_)
  rw [hs.injective (hp.2.mp heq)] at hd
  exact hd.symm.trans he

/-- A positive differential resistance at zero does not yield a positive global lower
secant resistance. The drive interval can be chosen with one endpoint at equilibrium. -/
theorem sinhJump_small_secant (hk : 0 < k) (hβ : 0 < β) (hr : 0 < r) :
    ∃ x : ℝ, 0 < x ∧ |sinhJump k β x - sinhJump k β 0| < r * |x - 0| := by
  let u := 1 / (r * k * β)
  have hu : 0 < u := one_div_pos.mpr (mul_pos (mul_pos hr hk) hβ)
  have hs := Real.self_lt_sinh_iff.mpr hu
  have hsc : Real.sinh u < Real.cosh u := by
    rw [← sub_pos, Real.cosh_sub_sinh]
    exact Real.exp_pos _
  have h2 : 0 < 2 * u := mul_pos two_pos hu
  have hbig : 2 * u * u < Real.sinh (2 * u) := by
    rw [Real.sinh_two_mul]
    exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hs two_pos) hu).trans
      (mul_lt_mul_of_pos_left (hs.trans hsc) (mul_pos two_pos (hu.trans hs)))
  have hx := mul_pos hk (Real.sinh_pos_iff.mpr h2)
  refine ⟨k * Real.sinh (2 * u), hx, ?_⟩
  have hz : sinhJump k β 0 = 0 := by simp [sinhJump]
  rw [hz, sub_zero, sub_zero, abs_of_pos hx, sinhJump, mul_div_cancel_left₀ _ hk.ne',
    Real.arsinh_sinh, abs_of_pos (div_pos h2 hβ)]
  calc
    2 * u / β = r * k * (2 * u * u) := by
      have hu' : r * k * β * u = 1 := mul_div_cancel₀ 1 (mul_pos (mul_pos hr hk) hβ).ne'
      apply (div_eq_iff hβ.ne').mpr
      calc
        2 * u = 2 * u * (r * k * β * u) := by rw [hu', mul_one]
        _ = _ := by ring
    _ < r * k * Real.sinh (2 * u) := mul_lt_mul_of_pos_left hbig (mul_pos hr hk)
    _ = _ := mul_assoc _ _ _

/-- Despite strict improvement at every distinct pair, no positive extra resistance
works uniformly over all signed drives for the same fixed symmetric interface. -/
theorem sinhResponse_global_bound_iff (ha : 0 < a) (hk : 0 < k) (hβ : 0 < β)
    (hr : 0 ≤ r) :
    (∀ d e, |seriesResponse a (sinhJump k β) d - seriesResponse a (sinhJump k β) e| ≤
      |d - e| / (a + r)) ↔ r = 0 := by
  obtain ⟨hs, hc⟩ := sinhJump_regular hk hβ
  rw [seriesResponse_secant_iff ha hr hs.monotone hc]
  constructor
  · intro h
    by_contra hn
    obtain ⟨x, _, hx⟩ := sinhJump_small_secant hk hβ (lt_of_le_of_ne hr (Ne.symm hn))
    exact hx.not_ge (h x 0)
  · rintro rfl x y
    rw [zero_mul]
    exact abs_nonneg _


end
end FormalChem.ChemicalEngineering.FilmTheory
