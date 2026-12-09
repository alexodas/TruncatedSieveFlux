module

public import OscillationResearch
public import Zeta23.RvM.MainTerm
public import Zeta23.GammaFacts.Complete
public import Zeta23.FromPNTPlus.ZetaBounds
import all OscillationResearch

/-!
This adapter uses the module-based Zeta23 port. Its internal access to
OscillationResearch permits reduction of the existing project definitions
without exposing private declarations through the public interface.
-/

public section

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

/-! ## Applying Landau to the positive modified remainder -/

open Filter ProbabilityTheory
open scoped Topology

private theorem energyLandau_reflected_meromorphicAt (w : ℂ) (hw : w.re < 0) :
    MeromorphicAt (fun z : ℂ => energyRemainderContinuation (-z)) w := by
  have hn : 0 < (-w).re := by rw [Complex.neg_re]; linarith
  exact (energyRemainderContinuation_meromorphicAt (-w) hn).comp_analyticAt
    (by fun_prop)

private noncomputable def energyLandauCorrection (c a d : ℝ) (w : ℂ) : ℂ :=
  (c : ℂ) / (-w - (a : ℂ)) + (d : ℂ) / (-w)

private theorem energyLandauContinuation_eq_add (e c a d : ℝ) :
    energyLandauContinuation e c a d =
      (fun _ : ℂ => (e : ℂ)) * (fun w : ℂ => energyRemainderContinuation (-w)) +
        energyLandauCorrection c a d := by
  funext w
  simp only [energyLandauContinuation, energyLandauCorrection, Pi.add_apply, Pi.mul_apply]
  ring

private theorem energyLandauCorrection_analyticAt (c a d : ℝ) (w : ℂ)
    (h₁ : -w - (a : ℂ) ≠ 0) (h₂ : -w ≠ 0) :
    AnalyticAt ℂ (energyLandauCorrection c a d) w := by
  have hc : AnalyticAt ℂ (fun _ : ℂ => (c : ℂ)) w := analyticAt_const
  have hd : AnalyticAt ℂ (fun _ : ℂ => (d : ℂ)) w := analyticAt_const
  have h₃ : AnalyticAt ℂ (fun z : ℂ => -z - (a : ℂ)) w := by fun_prop
  have h₄ : AnalyticAt ℂ (fun z : ℂ => -z) w := by fun_prop
  exact (hc.div h₃ h₁).add (hd.div h₄ h₂)

private theorem energyLandau_sign_ne_zero (e : ℝ) (he : |e| = 1) :
    (e : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  intro h
  simp [h] at he

/-- The modified continuation is regular on the real axis strictly
before its power-correction threshold. -/
theorem energyLandauContinuation_real_order_nonneg (e c a d u : ℝ)
    (ha : 0 < a) (he : |e| = 1) (hu : u < -a) :
    0 ≤ meromorphicOrderAt (energyLandauContinuation e c a d) (u : ℂ) := by
  have hu0 : u < 0 := by linarith
  have h₁ : -(u : ℂ) - (a : ℂ) ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.zero_re] at hh
    linarith
  have h₂ : -(u : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hu0.ne)
  have hC := energyLandauCorrection_analyticAt c a d (u : ℂ) h₁ h₂
  have hF := energyLandau_reflected_meromorphicAt (u : ℂ) (by simpa using hu0)
  have heA : AnalyticAt ℂ (fun _ : ℂ => (e : ℂ)) (u : ℂ) := analyticAt_const
  have hmul : 0 ≤ meromorphicOrderAt
      ((fun _ : ℂ => (e : ℂ)) * (fun w : ℂ => energyRemainderContinuation (-w))) (u : ℂ) := by
    rw [meromorphicOrderAt_mul_of_ne_zero heA (energyLandau_sign_ne_zero e he),
      energyLandau_reflected_order]
    simpa only [Complex.ofReal_neg] using
      energyRemainderContinuation_real_order_nonneg (-u) (by linarith)
  rw [energyLandauContinuation_eq_add]
  exact (le_min hmul hC.meromorphicOrderAt_nonneg).trans
    (meromorphicOrderAt_add (heA.meromorphicAt.mul hF) hC.meromorphicAt)

/-- A positive modified remainder has a genuinely convergent exponential
transform on the whole left half-plane; agreement is stated as a germ. -/
theorem energyLandau_convergence_and_agreement (e c a d : ℝ)
    (ha : 0 < a) (he : |e| = 1)
    (hW : ∀ t : ℝ, 1 < t → 0 ≤ energyLandauWeight e c a d t) :
    (∀ v : ℝ, v < -a → v ∈ integrableExpSet Real.log (energyLandauMeasure e c a d)) ∧
    (∀ w : ℂ, w.re < -a →
      energyLandauContinuation e c a d =ᶠ[𝓝[≠] w]
        complexMGF Real.log (energyLandauMeasure e c a d)) := by
  have hX : AEMeasurable Real.log (energyLandauMeasure e c a d) :=
    Real.measurable_log.aemeasurable
  have hpos := energyLandauMeasure_log_nonneg e c a d
  let b : ℝ := min (-2) (-a - 1)
  have hb₁ : b < -1 := by
    dsimp [b]
    linarith [min_le_left (-2 : ℝ) (-a - 1)]
  have hb₂ : b < -a := by
    dsimp [b]
    linarith [min_le_right (-2 : ℝ) (-a - 1)]
  have hb := energyLandau_initial_real e c a d b hW hb₁ (by linarith)
  have hG : ∀ w : ℂ, w.re < -a → MeromorphicAt (energyLandauContinuation e c a d) w :=
    fun w hw => energyLandauContinuation_meromorphicAt e c a d w (by linarith)
  have hreg : ∀ u : ℝ, u < -a →
      0 ≤ meromorphicOrderAt (energyLandauContinuation e c a d) (u : ℂ) :=
    fun u hu => energyLandauContinuation_real_order_nonneg e c a d u ha he hu
  let w₀ : ℂ := ((b - 1 : ℝ) : ℂ)
  have hw₀ : w₀.re < b := by simp [w₀]
  have hN : ∀ᶠ w : ℂ in 𝓝 w₀, w.re < b :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds hw₀
  have hinit : energyLandauContinuation e c a d =ᶠ[𝓝[≠] w₀]
      complexMGF Real.log (energyLandauMeasure e c a d) := by
    filter_upwards [hN.filter_mono nhdsWithin_le_nhds] with w hw
    exact (energyLandau_initial e c a d hW w (hw.trans hb₁) (by linarith)).2.symm
  have hbelow := energyLandau_convergent_below_of_regular hX hpos hb₂ hb hG
    hreg w₀ hw₀ hinit
  refine ⟨hbelow, ?_⟩
  intro w hw
  exact energyLandau_eventuallyEq_on_left hX hpos hbelow hG w₀
    (hw₀.trans hb₂) hinit w hw

/-- Equality of germs yields pointwise equality at analytic points;
no assertion about totalized values at removable singularities is needed. -/
theorem energyLandau_pointwise_of_analytic (e c a d : ℝ)
    (hbelow : ∀ v : ℝ, v < -a → v ∈ integrableExpSet Real.log (energyLandauMeasure e c a d))
    (w : ℂ) (hw : w.re < -a)
    (hEq : energyLandauContinuation e c a d =ᶠ[𝓝[≠] w]
      complexMGF Real.log (energyLandauMeasure e c a d))
    (hA : AnalyticAt ℂ (energyLandauContinuation e c a d) w) :
    energyLandauContinuation e c a d w =
      complexMGF Real.log (energyLandauMeasure e c a d) w := by
  let b : ℝ := (w.re - a) / 2
  have hb : b < -a := by dsimp [b]; linarith
  have hwb : w.re < b := by dsimp [b]; linarith
  have hX : AEMeasurable Real.log (energyLandauMeasure e c a d) :=
    Real.measurable_log.aemeasurable
  have hM := energyLandau_complexMGF_analyticAt hX
    (energyLandauMeasure_log_nonneg e c a d) (hbelow b hb) w hwb
  exact tendsto_nhds_unique (hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hM.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hEq.symm)

/-- Positivity bounds the continuation at an analytic point by the
real exponential integral at its real part. -/
theorem energyLandau_norm_le_real_mgf (e c a d : ℝ)
    (ha : 0 < a) (he : |e| = 1)
    (hW : ∀ t : ℝ, 1 < t → 0 ≤ energyLandauWeight e c a d t)
    (w : ℂ) (hw : w.re < -a)
    (hA : AnalyticAt ℂ (energyLandauContinuation e c a d) w) :
    ‖energyLandauContinuation e c a d w‖ ≤
      mgf Real.log (energyLandauMeasure e c a d) w.re := by
  obtain ⟨hbelow, hEq⟩ := energyLandau_convergence_and_agreement e c a d ha he hW
  rw [energyLandau_pointwise_of_analytic e c a d hbelow w hw (hEq w hw) hA]
  exact norm_complexMGF_le_mgf

/-- Any genuine nonreal pole of the centered continuation remains a pole
after reflection, multiplication by the sign, and the rational corrections. -/
theorem energyLandauContinuation_order_of_nonreal_pole (e c a d : ℝ) (w : ℂ)
    (hw : w.re < 0) (hi : w.im ≠ 0) (he : |e| = 1)
    (hp : meromorphicOrderAt energyRemainderContinuation (-w) < 0) :
    meromorphicOrderAt (energyLandauContinuation e c a d) w =
      meromorphicOrderAt energyRemainderContinuation (-w) := by
  have h₁ : -w - (a : ℂ) ≠ 0 := by
    intro h
    apply hi
    have hh := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.neg_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at hh
    exact neg_eq_zero.mp hh
  have h₂ : -w ≠ 0 := by
    intro h
    apply hi
    have hh := congrArg Complex.im h
    simp only [Complex.neg_im, Complex.zero_im] at hh
    exact neg_eq_zero.mp hh
  have hC := energyLandauCorrection_analyticAt c a d w h₁ h₂
  have heA : AnalyticAt ℂ (fun _ : ℂ => (e : ℂ)) w := analyticAt_const
  have hmul : meromorphicOrderAt
      ((fun _ : ℂ => (e : ℂ)) * (fun z : ℂ => energyRemainderContinuation (-z))) w =
      meromorphicOrderAt energyRemainderContinuation (-w) := by
    rw [meromorphicOrderAt_mul_of_ne_zero heA (energyLandau_sign_ne_zero e he),
      energyLandau_reflected_order]
  rw [energyLandauContinuation_eq_add,
    meromorphicOrderAt_add_eq_left_of_lt hC.meromorphicAt, hmul]
  rw [hmul]
  exact hp.trans_le hC.meromorphicOrderAt_nonneg

/-- An eventual one-sided bound excludes every nonreal pole strictly
to the right of its power exponent in the Mellin variable. -/
theorem energyLandau_no_interior_pole (e c a T : ℝ)
    (ha : 0 < a) (hc : 0 ≤ c) (hT : 1 ≤ T) (he : |e| = 1)
    (h : ∀ t : ℝ, T ≤ t → 0 ≤ e * averagedEnergyRemainder t + c * t ^ a)
    (z : ℂ) (hz : a < z.re) (hi : z.im ≠ 0) :
    0 ≤ meromorphicOrderAt energyRemainderContinuation z := by
  obtain ⟨d, _, hd⟩ := energyLandau_exists_global_shift e c a T hc hT he h
  have hW : ∀ t : ℝ, 1 < t → 0 ≤ energyLandauWeight e c a d t := hd
  obtain ⟨hbelow, hEq⟩ := energyLandau_convergence_and_agreement e c a d ha he hW
  by_contra! hp
  let w : ℂ := -z
  have hw : w.re < -a := by dsimp [w]; linarith
  have hw0 : w.re < 0 := by linarith
  have hwi : w.im ≠ 0 := by simpa [w] using hi
  have hwp : meromorphicOrderAt energyRemainderContinuation (-w) < 0 := by
    simpa [w] using hp
  have ho := energyLandauContinuation_order_of_nonreal_pole e c a d w hw0 hwi he hwp
  let b : ℝ := (w.re - a) / 2
  have hb : b < -a := by dsimp [b]; linarith
  have hwb : w.re < b := by dsimp [b]; linarith
  have hX : AEMeasurable Real.log (energyLandauMeasure e c a d) :=
    Real.measurable_log.aemeasurable
  have hM := energyLandau_complexMGF_analyticAt hX
    (energyLandauMeasure_log_nonneg e c a d) (hbelow b hb) w hwb
  have hn : 0 ≤ meromorphicOrderAt (energyLandauContinuation e c a d) w := by
    rw [meromorphicOrderAt_congr (hEq w hw)]
    exact hM.meromorphicOrderAt_nonneg
  exact (not_lt_of_ge hn) (ho.trans_lt hwp)

/-! ## Quantitative comparison at a critical-boundary pole -/

/-- Approaching a complex point horizontally from the left gives a
punctured-neighborhood limit. -/
private theorem energyLandau_left_path (p : ℂ) :
    Tendsto (fun r : ℝ => p - (r : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] p) := by
  apply tendsto_nhdsWithin_iff.2
  refine ⟨?_, ?_⟩
  · have h : ContinuousAt (fun r : ℝ => p - (r : ℂ)) (0 : ℝ) := by fun_prop
    have ht : Tendsto (fun r : ℝ => p - (r : ℂ)) (𝓝 (0 : ℝ)) (𝓝 p) := by
      simpa using h.tendsto
    exact ht.mono_left nhdsWithin_le_nhds
  · filter_upwards [show ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin]
      with r hr
    change p - (r : ℂ) ≠ p
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.ofReal_re] at hh
    linarith

/-- At every pole, the modulus after multiplication by one factor of
the distance from the pole is bounded below on a punctured neighborhood.
This applies to arbitrary pole order: the product either has a
nonzero regular germ or still has a pole. -/
private theorem energyLandau_pole_scaled_lower (F : ℂ → ℂ) (p : ℂ)
    (hF : MeromorphicAt F p) (hp : meromorphicOrderAt F p < 0) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ w in 𝓝[≠] p, k ≤ ‖(w - p) * F w‖ := by
  let f : ℂ → ℂ := (fun w : ℂ => w - p) * F
  have hlin : AnalyticAt ℂ (fun w : ℂ => w - p) p := by fun_prop
  have hf : MeromorphicAt f p := hlin.meromorphicAt.mul hF
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hp.ne_top
  have hmneg : m < 0 := by simpa [← hm] using hp
  have ho : meromorphicOrderAt f p ≤ 0 := by
    change meromorphicOrderAt ((fun w : ℂ => w - p) * F) p ≤ 0
    rw [meromorphicOrderAt_mul hlin.meromorphicAt hF,
      meromorphicOrderAt_id_sub_const, ← hm]
    exact_mod_cast (show (1 : ℤ) + m ≤ 0 by omega)
  rcases lt_or_eq_of_le ho with h | h
  · have ht := tendsto_cobounded_of_meromorphicOrderAt_neg h
    rw [← tendsto_norm_atTop_iff_cobounded] at ht
    exact ⟨1, zero_lt_one, (tendsto_atTop.1 ht) 1⟩
  · obtain ⟨q, hq, ht⟩ := tendsto_ne_zero_of_meromorphicOrderAt_eq_zero hf h
    have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr hq
    refine ⟨‖q‖ / 2, by positivity, ?_⟩
    exact (ht.norm.eventually (Ioi_mem_nhds (show ‖q‖ / 2 < ‖q‖ by linarith))).mono
      (fun _ hx => le_of_lt hx)

/-- The coefficient of any eventual one-sided bound at a nonreal
boundary pole must exceed a fixed positive lower bound independent
of the sign, the cutoff and the auxiliary constant shift. -/
theorem energyLandau_boundary_coefficient_lower (a : ℝ) (ha : 0 < a) (p : ℂ)
    (hp : p.re = -a) (hi : p.im ≠ 0)
    (hpole : meromorphicOrderAt energyRemainderContinuation (-p) < 0) :
    ∃ k : ℝ, 0 < k ∧ ∀ e c T : ℝ, |e| = 1 → 0 ≤ c → 1 ≤ T →
      (∀ t : ℝ, T ≤ t → 0 ≤ e * averagedEnergyRemainder t + c * t ^ a) →
      k ≤ c := by
  let F : ℂ → ℂ := fun z => energyRemainderContinuation (-z)
  let q : ℂ := ((-a : ℝ) : ℂ)
  have hp0 : p.re < 0 := by linarith
  have hq0 : q.re < 0 := by simpa [q] using neg_neg_of_pos ha
  have hFp : MeromorphicAt F p := energyLandau_reflected_meromorphicAt p hp0
  have hpo : meromorphicOrderAt F p < 0 := by
    change meromorphicOrderAt (fun z : ℂ => energyRemainderContinuation (-z)) p < 0
    rw [energyLandau_reflected_order]
    exact hpole
  obtain ⟨k, hk, hlow⟩ := energyLandau_pole_scaled_lower F p hFp hpo
  refine ⟨k, hk, ?_⟩
  intro e c T he hc hT h
  obtain ⟨d, _, hd⟩ := energyLandau_exists_global_shift e c a T hc hT he h
  have hW : ∀ t : ℝ, 1 < t → 0 ≤ energyLandauWeight e c a d t := hd
  obtain ⟨hbelow, hEq⟩ := energyLandau_convergence_and_agreement e c a d ha he hW
  let G := energyLandauContinuation e c a d
  let D := energyLandauCorrection c a d
  let w₁ : ℝ → ℂ := fun r => p - (r : ℂ)
  let w₂ : ℝ → ℂ := fun r => q - (r : ℂ)
  have hpath₁ : Tendsto w₁ (𝓝[>] (0 : ℝ)) (𝓝[≠] p) := energyLandau_left_path p
  have hpath₂ : Tendsto w₂ (𝓝[>] (0 : ℝ)) (𝓝[≠] q) := energyLandau_left_path q
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hlow' : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), k ≤ ‖(w₁ r - p) * F (w₁ r)‖ :=
    hpath₁.eventually hlow
  have hA₁ : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), AnalyticAt ℂ G (w₁ r) :=
    hpath₁.eventually (energyLandauContinuation_meromorphicAt e c a d p hp0).eventually_analyticAt
  have hA₂ : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), AnalyticAt ℂ G (w₂ r) :=
    hpath₂.eventually (energyLandauContinuation_meromorphicAt e c a d q hq0).eventually_analyticAt
  have hFq : MeromorphicAt F q := energyLandau_reflected_meromorphicAt q hq0
  have hFqord : 0 ≤ meromorphicOrderAt F q := by
    change 0 ≤ meromorphicOrderAt (fun z : ℂ => energyRemainderContinuation (-z)) q
    rw [energyLandau_reflected_order]
    simpa [q] using energyRemainderContinuation_real_order_nonneg a ha
  obtain ⟨l, hl⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hFq hFqord
  have hD₁ : -p - (a : ℂ) ≠ 0 := by
    intro h
    apply hi
    have hh := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.neg_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at hh
    exact neg_eq_zero.mp hh
  have hD₂ : -p ≠ 0 := by
    intro h
    apply hi
    have hh := congrArg Complex.im h
    simp only [Complex.neg_im, Complex.zero_im] at hh
    exact neg_eq_zero.mp hh
  have hD : AnalyticAt ℂ D p := energyLandauCorrection_analyticAt c a d p hD₁ hD₂
  have hqne : -q ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.zero_re] at hh
    linarith
  have hK₁ : AnalyticAt ℂ (fun _ : ℂ => (d : ℂ)) q := analyticAt_const
  have hK₂ : AnalyticAt ℂ (fun w : ℂ => -w) q := by fun_prop
  have hK := hK₁.div hK₂ hqne
  have hlim₁ : Tendsto (fun r => ‖F (w₂ r)‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖l‖) :=
    (hl.comp hpath₂).norm
  have hlim₂ : Tendsto (fun r => ‖D (w₁ r)‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖D p‖) :=
    (hD.continuousAt.tendsto.comp (hpath₁.mono_right nhdsWithin_le_nhds)).norm
  have hlim₃ : Tendsto (fun r => ‖(d : ℂ) / (-w₂ r)‖) (𝓝[>] (0 : ℝ))
      (𝓝 ‖(d : ℂ) / (-q)‖) :=
    (hK.continuousAt.tendsto.comp (hpath₂.mono_right nhdsWithin_le_nhds)).norm
  have hr0 : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun r : ℝ => c + r *
      (‖F (w₂ r)‖ + ‖(d : ℂ) / (-w₂ r)‖ + ‖D (w₁ r)‖))
      (𝓝[>] (0 : ℝ)) (𝓝 c) := by
    simpa using tendsto_const_nhds.add (hr0.mul ((hlim₁.add hlim₃).add hlim₂))
  apply ge_of_tendsto hlim
  filter_upwards [hpos, hlow', hA₁, hA₂] with r hr hkr hAn₁ hAn₂
  have hwr₁ : (w₁ r).re = -a - r := by simp [w₁, hp]
  have hwr₂ : (w₂ r).re = -a - r := by simp [w₂, q]
  have hwr₁' : (w₁ r).re < -a := by linarith
  have hwr₂' : (w₂ r).re < -a := by linarith
  have hwreal : ((w₁ r).re : ℂ) = w₂ r := by
    apply Complex.ext
    · simp [hwr₁, hwr₂]
    · simp [w₂, q]
  have hg₁ := energyLandau_pointwise_of_analytic e c a d hbelow (w₁ r) hwr₁'
    (hEq (w₁ r) hwr₁') hAn₁
  have hg₂ := energyLandau_pointwise_of_analytic e c a d hbelow (w₂ r) hwr₂'
    (hEq (w₂ r) hwr₂') hAn₂
  have hcomp : ‖G (w₁ r)‖ ≤ ‖G (w₂ r)‖ := by
    change ‖energyLandauContinuation e c a d (w₁ r)‖ ≤
      ‖energyLandauContinuation e c a d (w₂ r)‖
    rw [hg₁]
    have hm := norm_complexMGF_le_mgf (X := Real.log)
      (μ := energyLandauMeasure e c a d) (z := w₁ r)
    rw [← re_complexMGF_ofReal, hwreal, ← hg₂] at hm
    exact hm.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have heN : ‖(e : ℂ)‖ = 1 := by rw [Complex.norm_real, Real.norm_eq_abs, he]
  have hF₁ : ‖F (w₁ r)‖ ≤ ‖G (w₁ r)‖ + ‖D (w₁ r)‖ := by
    have hsub : (e : ℂ) * F (w₁ r) = G (w₁ r) - D (w₁ r) := by
      dsimp [F, G, D, energyLandauContinuation, energyLandauCorrection]
      ring
    calc
      ‖F (w₁ r)‖ = ‖(e : ℂ) * F (w₁ r)‖ := by rw [norm_mul, heN, one_mul]
      _ = ‖G (w₁ r) - D (w₁ r)‖ := by rw [hsub]
      _ ≤ _ := norm_sub_le _ _
  have hden : -(w₂ r) - (a : ℂ) = (r : ℂ) := by
    dsimp [w₂, q]
    push_cast
    ring
  have hG₂ : ‖G (w₂ r)‖ ≤ ‖F (w₂ r)‖ + c / r + ‖(d : ℂ) / (-w₂ r)‖ := by
    change ‖(e : ℂ) * F (w₂ r) + (c : ℂ) / (-(w₂ r) - (a : ℂ)) +
      (d : ℂ) / (-w₂ r)‖ ≤ _
    calc
      _ ≤ ‖(e : ℂ) * F (w₂ r) + (c : ℂ) / (-(w₂ r) - (a : ℂ))‖ +
          ‖(d : ℂ) / (-w₂ r)‖ := norm_add_le _ _
      _ ≤ (‖(e : ℂ) * F (w₂ r)‖ + ‖(c : ℂ) / (-(w₂ r) - (a : ℂ))‖) +
          ‖(d : ℂ) / (-w₂ r)‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = _ := by
        rw [norm_mul, heN, one_mul, hden, norm_div]
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc, abs_of_pos hr]
  have hdiff : w₁ r - p = -(r : ℂ) := by dsimp [w₁]; ring
  have hscale : k ≤ r * ‖F (w₁ r)‖ := by
    simpa only [hdiff, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr] using hkr
  have hupper := hF₁.trans (add_le_add (hcomp.trans hG₂) le_rfl)
  calc
    k ≤ r * ‖F (w₁ r)‖ := hscale
    _ ≤ r * (‖F (w₂ r)‖ + c / r + ‖(d : ℂ) / (-w₂ r)‖ + ‖D (w₁ r)‖) :=
      mul_le_mul_of_nonneg_left hupper hr.le
    _ = _ := by field_simp [hr.ne'] <;> ring

/-! ## The quarter-power oscillation theorem -/

/-- The centered normalized GCD energy has unconditionally large
excursions of both signs on the quarter-power scale. -/
theorem energy_quarterPower_oscillation :
    ∃ c : ℝ, 0 < c ∧ ∀ X₀ : ℝ, 1 ≤ X₀ →
      ∃ Xp Xm : ℝ, X₀ ≤ Xp ∧ X₀ ≤ Xm ∧
        c * Xp ^ (1 / 4 : ℝ) ≤ averagedEnergyRemainder Xp ∧
        averagedEnergyRemainder Xm ≤ -c * Xm ^ (1 / 4 : ℝ) := by
  obtain ⟨z, hz, _, hi, hp⟩ := energyRemainderContinuation_unbounded_poles 0
  let a : ℝ := 1 / 4
  have ha : 0 < a := by norm_num [a]
  have hzi : z.im ≠ 0 := ne_of_gt hi
  have hchoice : ∃ c : ℝ, 0 < c ∧ ∀ e T : ℝ, |e| = 1 → 1 ≤ T →
      ¬ (∀ t : ℝ, T ≤ t → 0 ≤ e * averagedEnergyRemainder t + c * t ^ a) := by
    rcases lt_or_eq_of_le hz with hlt | heq
    · refine ⟨1, zero_lt_one, ?_⟩
      intro e T he hT h
      exact (not_lt_of_ge (energyLandau_no_interior_pole e 1 a T ha zero_le_one
        hT he h z hlt hzi)) hp
    · have hpr : (-z).re = -a := by rw [Complex.neg_re, ← heq]
      have hpi : (-z).im ≠ 0 := by simpa using hzi
      have hpp : meromorphicOrderAt energyRemainderContinuation (-(-z)) < 0 := by
        simpa using hp
      obtain ⟨k, hk, hbound⟩ :=
        energyLandau_boundary_coefficient_lower a ha (-z) hpr hpi hpp
      refine ⟨k / 2, by positivity, ?_⟩
      intro e T he hT h
      have hh := hbound e (k / 2) T he (by positivity) hT h
      linarith
  obtain ⟨c, hc, h⟩ := hchoice
  refine ⟨c, hc, ?_⟩
  intro X₀ hX₀
  have hplus := h (-1) X₀ (by norm_num) hX₀
  have hminus := h 1 X₀ (by norm_num) hX₀
  push Not at hplus hminus
  obtain ⟨Xp, hXp, hp'⟩ := hplus
  obtain ⟨Xm, hXm, hm'⟩ := hminus
  refine ⟨Xp, Xm, hXp, hXm, ?_, ?_⟩
  · change c * Xp ^ a ≤ averagedEnergyRemainder Xp
    linarith
  · change averagedEnergyRemainder Xm ≤ -c * Xm ^ a
    linarith

/-- The same unconditional two-sided quarter-power oscillation
holds for the original complete-period averaged variance remainder. -/
theorem variance_quarterPower_oscillation :
    ∃ c : ℝ, 0 < c ∧ ∀ X₀ : ℝ, 1 ≤ X₀ →
      ∃ Xp Xm : ℝ, X₀ ≤ Xp ∧ X₀ ≤ Xm ∧
        c * Xp ^ (1 / 4 : ℝ) ≤ averagedVarianceRemainder Xp ∧
        averagedVarianceRemainder Xm ≤ -c * Xm ^ (1 / 4 : ℝ) :=
  variance_quarterPower_oscillation_of_energy energy_quarterPower_oscillation

/-- Integral statement of the designated M006 target, with the same
positive variance density and the canonical complete-period variance. -/
theorem variance_quarterPower_oscillation_integral :
    ∃ c : ℝ, 0 < c ∧ ∀ X₀ : ℝ, 1 ≤ X₀ →
      ∃ Xp Xm : ℝ, X₀ ≤ Xp ∧ X₀ ≤ Xm ∧
        c * Xp ^ (1 / 4 : ℝ) ≤
          (∫ t in (0 : ℝ)..Xp, canonicalVariance (Nat.floor t)) / Xp -
            varianceDensity * Xp / 2 ∧
        (∫ t in (0 : ℝ)..Xm, canonicalVariance (Nat.floor t)) / Xm -
          varianceDensity * Xm / 2 ≤ -c * Xm ^ (1 / 4 : ℝ) := by
  obtain ⟨c, hc, h⟩ := variance_quarterPower_oscillation
  refine ⟨c, hc, ?_⟩
  intro X₀ hX₀
  obtain ⟨Xp, Xm, hp, hm, hplus, hminus⟩ := h X₀ hX₀
  refine ⟨Xp, Xm, hp, hm, ?_, ?_⟩
  · rw [← averagedVarianceRemainder_eq_integral Xp (by linarith)]
    exact hplus
  · rw [← averagedVarianceRemainder_eq_integral Xm (by linarith)]
    exact hminus

#print axioms energy_quarterPower_oscillation
#print axioms variance_quarterPower_oscillation_integral

end TruncatedSieveFlux
