import OscillationResearch
import Zeta23.RvM.MainTerm
import Zeta23.GammaFacts.Complete
import Zeta23.FromPNTPlus.ZetaBounds

/-!
The legacy import syntax is intentional: the pinned Zeta23 port uses
ordinary imports rather than Lean's new module system. This adapter
keeps those dependencies out of the module-based arithmetic development.
-/

namespace TruncatedSieveFlux

/-! ## Unconditional zero-count input from the verified Zeta23 port -/

/-- The archived Zeta23 count and our classical count use exactly the same
zero window and multiplicity. -/
theorem energyZetaClassicalCount_eq_zeta23 (L U : ℝ) :
    energyZetaClassicalCount L U = Zeta23.Ncount L U := by
  have hw : Zeta23.zerosIn L U =
      {z : ℂ | riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧
        L < z.im ∧ z.im ≤ U} := by
    ext z
    simp only [Zeta23.zerosIn, Zeta23.IsNontrivialZero, Set.mem_setOf_eq, and_assoc]
  simp only [energyZetaClassicalCount_eq_finsum, Zeta23.Ncount, hw, Zeta23.zeroMult]

/-- The classical dyadic Riemann--von Mangoldt estimate, supplied by
Zeta23.RvM.rvM_main and the unconditional Zeta23.gammaFacts proof.
See Zeta23/LICENSE and Zeta23/NOTICE for provenance and attribution. -/
theorem energyZetaClassical_RvM :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(energyZetaClassicalCount T (2*T) : ℝ) -
        T / (2*Real.pi) * (Real.log (T/(2*Real.pi)) + 2*Real.log 2 - 1)| ≤
        C*Real.log T := by
  obtain ⟨C, T₀, hest⟩ := Zeta23.RvM.rvM_main Zeta23.gammaFacts
  refine ⟨C, T₀, ?_⟩
  intro T hT
  simpa only [Zeta23.zetaZeroConfig_N, ← energyZetaClassicalCount_eq_zeta23,
    Zeta23.ell1, Zeta23.l] using hest T hT

theorem energyZetaDyadicAsymptotic_proved : energyZetaDyadicAsymptotic :=
  energyZetaDyadicAsymptotic_of_classical_RvM energyZetaClassical_RvM

/-- Unconditionally, the continued energy Dirichlet series has genuine
poles of arbitrarily large positive ordinate in the target strip. -/
theorem energyZetaContinuation_unbounded_poles :
    ∀ H : ℝ, ∃ z : ℂ, (1/4 : ℝ) ≤ z.re ∧ z.re < 1/2 ∧ H < z.im ∧
      meromorphicOrderAt energyZetaContinuation z < 0 :=
  energyZetaContinuation_unbounded_poles_of_count energyZetaDyadicAsymptotic_proved


/-! ## Real-axis regularity and the surviving centered poles -/

open MeasureTheory Set Complex

/-- On the real interval (0,1) the Euler--Maclaurin representation
at N = 1 bounds the correction in absolute value by one half.
In particular the real part of zeta is strictly negative. -/
theorem energyZeta_real_re_neg (u : ℝ) (hu : 0 < u) (hu1 : u < 1) :
    (riemannZeta (u : ℂ)).re < 0 := by
  let f : ℝ → ℂ := fun t =>
    ((⌊t⌋ : ℂ) + 1 / 2 - (t : ℂ)) * (t : ℂ) ^ (-(u : ℂ) - 1)
  have huC : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
  have huC1 : (u : ℂ) ≠ 1 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have hexp : -((u : ℂ) + 1) = -(u : ℂ) - 1 := by ring
  have hf : IntegrableOn f (Ioi (1 : ℝ)) := by
    simpa only [f, Nat.cast_one, hexp] using
      (integrableOn_of_Zeta0_fun (N := 1) (s := (u : ℂ)) (by norm_num)
        (by simpa using hu))
  have hp : -u - 1 < -1 := by linarith
  have hg : IntegrableOn (fun t : ℝ => (1 / 2 : ℝ) * t ^ (-u - 1))
      (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt hp (by norm_num : (0 : ℝ) < 1)).const_mul _
  have hpoint : ∀ t ∈ Ioi (1 : ℝ),
      ‖f t‖ ≤ (1 / 2 : ℝ) * t ^ (-u - 1) := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hcast : ((⌊t⌋ : ℂ) + 1 / 2 - (t : ℂ)) =
        (( (⌊t⌋ : ℝ) + 1 / 2 - t : ℝ) : ℂ) := by
      push_cast
      norm_num
    change ‖((⌊t⌋ : ℂ) + 1 / 2 - (t : ℂ)) * (t : ℂ) ^ (-(u : ℂ) - 1)‖ ≤ _
    rw [norm_mul, hcast, Complex.norm_real,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.neg_re,
      Complex.ofReal_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_right (ZetaSum_aux1_3 t)
      (Real.rpow_nonneg ht0.le _)
  have hi := setIntegral_mono_on hf.norm hg measurableSet_Ioi hpoint
  rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt hp
    (by norm_num : (0 : ℝ) < 1), Real.one_rpow,
    show -u - 1 + 1 = -u by ring, neg_div_neg_eq] at hi
  have hb : ‖∫ t in Ioi (1 : ℝ), f t‖ ≤ (1 / 2 : ℝ) * (1 / u) :=
    (norm_integral_le_integral_norm _).trans hi
  have hc : ‖(u : ℂ) * ∫ t in Ioi (1 : ℝ), f t‖ ≤ 1 / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
    calc
      _ ≤ u * ((1 / 2 : ℝ) * (1 / u)) := mul_le_mul_of_nonneg_left hb hu.le
      _ = _ := by field_simp [hu.ne']
  have he := Zeta0EqZeta (N := 1) (s := (u : ℂ)) (by norm_num)
    (by simpa using hu) huC1
  rw [riemannZeta0_apply, hexp] at he
  have he' : riemannZeta (u : ℂ) =
      1 / 2 - 1 / (1 - (u : ℂ)) + (u : ℂ) * ∫ t in Ioi (1 : ℝ), f t := by
    rw [← he]
    simp [Finset.sum_range_succ, Complex.zero_cpow huC, f]
    <;> ring
  have hreal : (1 / (1 - (u : ℂ))).re = 1 / (1 - u) := by
    norm_cast
  have hgt : 1 < 1 / (1 - u) := (lt_div_iff₀ (by linarith)).2 (by linarith)
  have hr := (Complex.abs_re_le_norm ((u : ℂ) * ∫ t in Ioi (1 : ℝ), f t)).trans hc
  rw [he', Complex.add_re, Complex.sub_re, hreal]
  have hhalf : (1 / 2 : ℂ).re = (1 / 2 : ℝ) := by norm_num
  rw [hhalf]
  linarith [le_abs_self (((u : ℂ) * ∫ t in Ioi (1 : ℝ), f t).re)]

/-- No positive real argument other than the pole can be a zero. -/
theorem energyZeta_real_ne_zero (u : ℝ) (hu : 0 < u) (hu1 : u ≠ 1) :
    riemannZeta (u : ℂ) ≠ 0 := by
  rcases lt_or_gt_of_ne hu1 with h | h
  · intro hz
    have hn := energyZeta_real_re_neg u hu h
    rw [hz, Complex.zero_re] at hn
    linarith
  · exact riemannZeta_ne_zero_of_one_lt_re (by simpa using h)

/-- The centered continuation has no poles anywhere on the positive
real axis, including its two removable exceptional points. -/
theorem energyRemainderContinuation_real_order_nonneg (u : ℝ) (hu : 0 < u) :
    0 ≤ meromorphicOrderAt energyRemainderContinuation (u : ℂ) := by
  by_cases hu2 : u = 1 / 2
  · subst u
    simpa using energyRemainderContinuation_half_removable
  by_cases hu1 : u = 1
  · subst u
    simpa using energyRemainderContinuation_principal_removable
  have h1 : (u : ℂ) ≠ 1 := by exact_mod_cast hu1
  have h2 : (2 : ℂ) * (u : ℂ) ≠ 1 := by
    intro h
    apply hu2
    have hh := congrArg Complex.re h
    simp [Complex.mul_re] at hh
    linarith
  have hn : riemannZeta (2 * (u : ℂ)) ≠ 0 := by
    have h := energyZeta_real_ne_zero (2*u) (by linarith) (by
      intro h; apply hu2; linarith)
    exact_mod_cast h
  exact (energyRemainderContinuation_analyticAt_regular (u : ℂ)
    (by simpa using hu) h1 h2 hn).meromorphicOrderAt_nonneg

/-- The nonreal poles survive in the centered Mellin continuation at
arbitrarily large positive ordinates in the target strip. -/
theorem energyRemainderContinuation_unbounded_poles :
    ∀ H : ℝ, ∃ z : ℂ, (1/4 : ℝ) ≤ z.re ∧ z.re < 1/2 ∧ H < z.im ∧
      meromorphicOrderAt energyRemainderContinuation z < 0 := by
  intro H
  obtain ⟨z, hr, hr', hi, hp⟩ :=
    energyZetaContinuation_unbounded_poles (max H 0)
  have him : 0 < z.im := (le_max_right H 0).trans_lt hi
  refine ⟨z, hr, hr', (le_max_left H 0).trans_lt hi, ?_⟩
  rw [energyRemainderContinuation_order_of_pole z (by linarith) him hp]
  exact hp

end TruncatedSieveFlux
