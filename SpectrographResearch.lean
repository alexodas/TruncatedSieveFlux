module

public import VarianceResearch
import all VarianceResearch

public section

namespace TruncatedSieveFlux

/-- Covariance of the rounding error at cutoff B with the cutoff-two
reference, computed on the first T residues. -/
noncomputable def empiricalFixedCutoffCovariance (B T : ℕ) : ℝ :=
  (∑ m ∈ Finset.range T,
    (roundingError m B - empiricalErrorMean B T) *
    (roundingError m 2 - empiricalErrorMean 2 T)) / (T : ℝ)

private theorem moebiusReal_two_for_covariance : moebiusReal 2 = -1 := by
  rw [moebiusReal_eq_int_cast, ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  norm_num

private theorem centered_roundingError_two (m T : ℕ) :
    roundingError m 2 - empiricalErrorMean 2 T =
      -centeredModularFraction m 2 T := by
  have hset : Finset.Icc 1 (2 : ℕ) = {1, 2} := by decide
  have hzero : centeredModularFraction m 1 T = 0 := by
    simp [centeredModularFraction, modularFractionMean, Nat.mod_one]
  rw [centered_roundingError_eq_modular_sum, hset]
  change (∑ d ∈ ({1, 2} : Finset ℕ),
    moebiusReal d * centeredModularFraction m d T) = _
  simp [hzero, moebiusReal_two_for_covariance]

/-- A fixed reference leaves a single sum of elementary covariances. -/
theorem empiricalFixedCutoffCovariance_eq_modular_sum (B T : ℕ) :
    empiricalFixedCutoffCovariance B T =
      ∑ d ∈ Finset.Icc 1 B, -(moebiusReal d) * empiricalModularCovariance d 2 T := by
  unfold empiricalFixedCutoffCovariance
  simp_rw [centered_roundingError_two, centered_roundingError_eq_modular_sum]
  change ((∑ m ∈ Finset.range T,
    (∑ d ∈ Finset.Icc 1 B, moebiusReal d * centeredModularFraction m d T) *
      -centeredModularFraction m 2 T) / (T : ℝ)) = _
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  unfold empiricalModularCovariance
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  ring

/-- The complete-period formula depends only on the cutoff. -/
theorem empiricalFixedCutoffCovariance_eq_gcd_sum (B T : ℕ) (hTpos : 0 < T)
    (hT : ∀ d ∈ Finset.Icc 1 B, d ∣ T) (h2T : 2 ∣ T) :
    empiricalFixedCutoffCovariance B T =
      ∑ d ∈ Finset.Icc 1 B,
        -(moebiusReal d) * (((Nat.gcd d 2 : ℝ)^2 - 1) / (24 * (d : ℝ))) := by
  rw [empiricalFixedCutoffCovariance_eq_modular_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [empiricalModularCovariance_gcd_any_two d T (Finset.mem_Icc.mp hd).1
    hTpos (hT d hd) h2T]
  have hden : 12 * (d : ℝ) * (2 : ℝ) = 24 * (d : ℝ) := by ring
  rw [hden]

/-- The canonical fixed-cutoff covariance uses a factorial common period. -/
noncomputable def fixedCutoffCovariance (B : ℕ) : ℝ :=
  empiricalFixedCutoffCovariance B (max B 2).factorial

theorem fixedCutoffCovariance_eq_gcd_sum (B : ℕ) :
    fixedCutoffCovariance B =
      ∑ d ∈ Finset.Icc 1 B,
        -(moebiusReal d) * (((Nat.gcd d 2 : ℝ)^2 - 1) / (24 * (d : ℝ))) := by
  apply empiricalFixedCutoffCovariance_eq_gcd_sum B _ (Nat.factorial_pos _)
  · intro d hd
    exact Nat.dvd_factorial (Finset.mem_Icc.mp hd).1
      ((Finset.mem_Icc.mp hd).2.trans (le_max_left B 2))
  · exact Nat.dvd_factorial (by decide : 0 < 2) (le_max_right B 2)

theorem fixedCutoffCovariance_eq_common_period (B T : ℕ) (hTpos : 0 < T)
    (hT : ∀ d ∈ Finset.Icc 1 B, d ∣ T) (h2T : 2 ∣ T) :
    fixedCutoffCovariance B = empiricalFixedCutoffCovariance B T := by
  rw [fixedCutoffCovariance_eq_gcd_sum,
    empiricalFixedCutoffCovariance_eq_gcd_sum B T hTpos hT h2T]

@[simp] theorem fixedCutoffCovariance_zero : fixedCutoffCovariance 0 = 0 := by
  simp [fixedCutoffCovariance_eq_gcd_sum]

theorem fixedCutoffCovariance_succ_sub (B : ℕ) :
    fixedCutoffCovariance (B+1) - fixedCutoffCovariance B =
      -(moebiusReal (B+1)) *
        (((Nat.gcd (B+1) 2 : ℝ)^2 - 1) / (24 * ((B+1 : ℕ) : ℝ))) := by
  have hset : Finset.Icc 1 (B+1) = insert (B+1) (Finset.Icc 1 B) := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : B+1 ∉ Finset.Icc 1 B := by simp
  rw [fixedCutoffCovariance_eq_gcd_sum, fixedCutoffCovariance_eq_gcd_sum, hset,
    Finset.sum_insert hnot, add_sub_cancel_right]

theorem fixedCutoffCovariance_succ_eq_of_odd (B : ℕ) (h : ¬ 2 ∣ B+1) :
    fixedCutoffCovariance (B+1) = fixedCutoffCovariance B := by
  have hgcd : Nat.gcd (B+1) 2 = 1 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr h).symm.gcd_eq_one
  apply sub_eq_zero.mp
  rw [fixedCutoffCovariance_succ_sub, hgcd]
  norm_num

/-- The Dirichlet coefficient formed from the rescaled increment at cutoff 2k. -/
noncomputable def spectrographCoefficient (k : ℕ) : ℝ :=
  16 * (k : ℝ) * (fixedCutoffCovariance (2*k) - fixedCutoffCovariance (2*k-1))

theorem spectrographCoefficient_eq_neg_moebius (k : ℕ) (hk : 0 < k) :
    spectrographCoefficient k = -moebiusReal (2*k) := by
  have hsucc : 2*k-1+1 = 2*k := by omega
  have hgcd : Nat.gcd (2*k) 2 = 2 := Nat.gcd_eq_right (dvd_mul_right 2 k)
  have h := fixedCutoffCovariance_succ_sub (2*k-1)
  rw [hsucc, hgcd] at h
  rw [spectrographCoefficient, h]
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  push_cast
  field_simp [hk0]
  ring

theorem spectrographCoefficient_eq_odd_moebius (k : ℕ) :
    spectrographCoefficient k = if 2 ∣ k then 0 else moebiusReal k := by
  by_cases hk : k = 0
  · simp [hk, spectrographCoefficient]
  rw [spectrographCoefficient_eq_neg_moebius k (Nat.pos_of_ne_zero hk)]
  by_cases h : 2 ∣ k
  · rw [ite_eq_left h]
    have hn : ¬ Squarefree (2*k) := fun hs =>
      (Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul hs)) h
    rw [moebiusReal_eq_int_cast, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn]
    norm_num
  · rw [ite_eq_right h]
    have hm := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (Nat.prime_two.coprime_iff_not_dvd.mpr h)
    have hmul : moebiusReal (2*k) = moebiusReal 2 * moebiusReal k := by
      simp only [moebiusReal_eq_int_cast]
      exact_mod_cast hm
    rw [hmul, moebiusReal_two_for_covariance]
    ring

open scoped ArithmeticFunction.Moebius LSeries.notation

/-- The series formed from covariance increments, evaluated at twice the
spectral variable. The zero index is set to zero by `LSeries.term`. -/
noncomputable def spectrographDirichletSeries (z : ℂ) : ℂ :=
  LSeries (fun k => (spectrographCoefficient k : ℂ)) (2*z)

private theorem spectrographCoefficient_cast_eq_character :
    (fun k => (spectrographCoefficient k : ℂ)) =
      (↗(1 : DirichletCharacter ℂ 2) * ↗μ) := by
  funext k
  change (spectrographCoefficient k : ℂ) =
    (1 : DirichletCharacter ℂ 2) (k : ZMod 2) * (ArithmeticFunction.moebius k : ℂ)
  have hu : IsUnit (k : ZMod 2) ↔ ¬ 2 ∣ k := by
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
  rw [spectrographCoefficient_eq_odd_moebius]
  by_cases hk : 2 ∣ k
  · rw [ite_eq_left hk, MulChar.map_nonunit _ (fun h => hu.mp h hk)]
    simp
  · rw [ite_eq_right hk, MulChar.one_apply (hu.mpr hk), one_mul, moebiusReal_eq_int_cast]
    norm_cast

/-- Absolute convergence and the fixed-cutoff covariance formula. -/
theorem spectrographDirichletSeries_hasSum (z : ℂ) (hz : 1/2 < z.re) :
    LSeriesHasSum (fun k => (spectrographCoefficient k : ℂ)) (2*z)
      (1 / ((1 - (2 : ℂ)^(-(2*z))) * riemannZeta (2*z))) := by
  have hs : 1 < (2*z).re := by
    rw [two_mul, Complex.add_re]
    linarith
  rw [spectrographCoefficient_cast_eq_character]
  let χ : DirichletCharacter ℂ 2 := 1
  change LSeriesHasSum (↗χ * ↗μ) (2*z) _
  have hsum := χ.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
  have hprod := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  have hne : 2*z ≠ 1 := by
    intro he
    rw [he, Complex.one_re] at hs
    exact (lt_irrefl _ hs)
  have hχ : LSeries (↗χ) (2*z) =
      (1 - (2 : ℂ)^(-(2*z))) * riemannZeta (2*z) := by
    rw [← DirichletCharacter.LFunction_eq_LSeries χ hs]
    change DirichletCharacter.LFunctionTrivChar 2 (2*z) = _
    rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hne,
      Nat.prime_two.primeFactors, Finset.prod_singleton]
    norm_num
  have hχne := χ.LSeries_ne_zero_of_one_lt_re hs
  have he : LSeries (↗χ * ↗μ) (2*z) = 1 / LSeries (↗χ) (2*z) :=
    (eq_div_iff hχne).mpr (by rw [mul_comm]; exact hprod)
  rw [← hχ, ← he]
  exact hsum.LSeriesHasSum

theorem spectrographDirichletSeries_eq_zeta (z : ℂ) (hz : 1/2 < z.re) :
    spectrographDirichletSeries z =
      1 / ((1 - (2 : ℂ)^(-(2*z))) * riemannZeta (2*z)) :=
  (spectrographDirichletSeries_hasSum z hz).LSeries_eq

open Filter
open scoped Topology

/-- The nonzero Euler factor on the positive half-plane. -/
noncomputable def spectrographEulerFactor (z : ℂ) : ℂ := 1 - (2 : ℂ)^(-(2*z))

private theorem spectrographEulerFactor_ne_zero {z : ℂ} (hz : 0 < z.re) :
    spectrographEulerFactor z ≠ 0 := by
  intro h
  have hre : 0 < (2*z).re := by
    rw [two_mul, Complex.add_re]
    linarith
  have hn : ‖((2 : ℕ) : ℂ)^(-(2*z))‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by decide : 0 < (2 : ℕ)), Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have he : (2 : ℂ)^(-(2*z)) = 1 := (sub_eq_zero.mp h).symm
  simp [he] at hn

private theorem spectrographEulerFactor_differentiable :
    Differentiable ℂ spectrographEulerFactor := by
  unfold spectrographEulerFactor
  fun_prop

/-- The holomorphic spectrograph, with the zeta pole at one removed. -/
noncomputable def spectrographZeroFunction (z : ℂ) : ℂ :=
  spectrographEulerFactor z * riemannZeta₁ (2*z)

theorem spectrographZeroFunction_analyticAt (z : ℂ) :
    AnalyticAt ℂ spectrographZeroFunction z := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  apply Filter.Eventually.of_forall
  intro w
  exact (spectrographEulerFactor_differentiable.mul
    (differentiable_riemannZeta₁.comp (by fun_prop))) w

theorem spectrographZeroFunction_half :
    spectrographZeroFunction (1/2 : ℂ) = 1/2 := by
  have h : (2 : ℂ) * (1/2 : ℂ) = 1 := by norm_num
  rw [spectrographZeroFunction, spectrographEulerFactor, h, riemannZeta₁_one, mul_one,
    Complex.cpow_neg, Complex.cpow_one]
  norm_num

theorem spectrographZeroFunction_eq_zeta {z : ℂ} (hz : 2*z ≠ 1) :
    spectrographZeroFunction z =
      (spectrographEulerFactor z * (2*z-1)) * riemannZeta (2*z) := by
  rw [spectrographZeroFunction, riemannZeta_eq_inv_sub_mul hz]
  field_simp [sub_ne_zero.mpr hz]

/-- Every zero of the holomorphic spectrograph comes from the critical strip,
and every nontrivial zeta zero is recovered at half its argument. -/
theorem spectrographZeroFunction_eq_zero_iff (z : ℂ) (hz : 0 < z.re) :
    spectrographZeroFunction z = 0 ↔
      riemannZeta (2*z) = 0 ∧ 0 < (2*z).re ∧ (2*z).re < 1 := by
  have hre : 0 < (2*z).re := by
    rw [two_mul, Complex.add_re]
    linarith
  by_cases h : 2*z = 1
  · have hh : z = 1/2 := by linear_combination h / 2
    rw [hh, spectrographZeroFunction_half]
    norm_num
  · rw [spectrographZeroFunction_eq_zeta h,
      mul_eq_zero, or_iff_right (mul_ne_zero (spectrographEulerFactor_ne_zero hz) (sub_ne_zero.mpr h))]
    refine ⟨fun hζ => ⟨hζ, hre, ?_⟩, fun hζ => hζ.1⟩
    exact lt_of_not_ge (fun hge => (riemannZeta_ne_zero_of_one_le_re hge) hζ)

theorem spectrographZeroFunction_order (z : ℂ) (hz : 0 < z.re) (h : 2*z ≠ 1) :
    analyticOrderAt spectrographZeroFunction z = analyticOrderAt riemannZeta (2*z) := by
  have hlin : AnalyticAt ℂ (fun w : ℂ => 2*w) z := by fun_prop
  have hd : HasDerivAt (fun w : ℂ => 2*w) 2 z := by
    simpa using (hasDerivAt_id z).const_mul (2 : ℂ)
  have he : AnalyticAt ℂ spectrographEulerFactor z := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    exact Filter.Eventually.of_forall spectrographEulerFactor_differentiable
  have hfac : AnalyticAt ℂ (fun w => spectrographEulerFactor w * (2*w-1)) z :=
    he.mul (by fun_prop)
  have hfac0 : spectrographEulerFactor z * (2*z-1) ≠ 0 :=
    mul_ne_zero (spectrographEulerFactor_ne_zero hz) (sub_ne_zero.mpr h)
  have hζ := analyticOn_riemannZeta (2*z) (by simpa using h)
  have heq : spectrographZeroFunction =ᶠ[𝓝 z]
      (fun w => spectrographEulerFactor w * (2*w-1)) *
        (fun w => riemannZeta (2*w)) := by
    have H : ∀ᶠ w in 𝓝 z, 2*w ≠ (1 : ℂ) :=
      (show ContinuousAt (fun w : ℂ => 2*w) z by fun_prop).tendsto.eventually_ne h
    filter_upwards [H] with w hw
    exact spectrographZeroFunction_eq_zeta hw
  have hζcomp : AnalyticAt ℂ (fun w : ℂ => riemannZeta (2*w)) z := hζ.comp hlin
  rw [analyticOrderAt_congr heq, analyticOrderAt_mul hfac hζcomp,
    hfac.analyticOrderAt_eq_zero.mpr hfac0, zero_add]
  exact analyticOrderAt_comp_of_deriv_ne_zero (f := riemannZeta) hlin
    (by rw [hd.deriv]; norm_num)

/-- The zero spectrum has no spurious zeros and preserves multiplicities. -/
theorem spectrographZeroFunction_zero_order_iff (z : ℂ) (hz : 0 < z.re) (r : ℕ) :
    (spectrographZeroFunction z = 0 ∧ analyticOrderAt spectrographZeroFunction z = r) ↔
      riemannZeta (2*z) = 0 ∧ 0 < (2*z).re ∧ (2*z).re < 1 ∧
        analyticOrderAt riemannZeta (2*z) = r := by
  by_cases h : 2*z = 1
  · rw [spectrographZeroFunction_eq_zero_iff z hz, h]
    norm_num
  · rw [spectrographZeroFunction_eq_zero_iff z hz, spectrographZeroFunction_order z hz h]
    tauto

/-- The meromorphic continuation of the series of covariance increments. -/
noncomputable def spectrographContinuation (z : ℂ) : ℂ :=
  (2*z-1) / spectrographZeroFunction z

theorem spectrographContinuation_meromorphicAt (z : ℂ) :
    MeromorphicAt spectrographContinuation z := by
  have hn : AnalyticAt ℂ (fun w : ℂ => 2*w-1) z := by fun_prop
  exact hn.meromorphicAt.div (spectrographZeroFunction_analyticAt z).meromorphicAt

theorem spectrographContinuation_eq_reciprocal {z : ℂ} (hz : 2*z ≠ 1) :
    spectrographContinuation z =
      1 / (spectrographEulerFactor z * riemannZeta (2*z)) := by
  rw [spectrographContinuation, spectrographZeroFunction_eq_zeta hz]
  rw [show (spectrographEulerFactor z * (2*z-1)) * riemannZeta (2*z) =
    (2*z-1) * (spectrographEulerFactor z * riemannZeta (2*z)) by ring,
    ← div_div, div_self (sub_ne_zero.mpr hz)]

theorem spectrographContinuation_eq_dirichletSeries (z : ℂ) (hz : 1/2 < z.re) :
    spectrographContinuation z = spectrographDirichletSeries z := by
  have hre : 1 < (2*z).re := by
    rw [two_mul, Complex.add_re]
    linarith
  have he : 2*z ≠ 1 := by
    intro he
    rw [he, Complex.one_re] at hre
    exact (lt_irrefl _ hre)
  rw [spectrographContinuation_eq_reciprocal he, spectrographDirichletSeries_eq_zeta z hz]
  rfl

theorem spectrographContinuation_analyticAt_half :
    AnalyticAt ℂ spectrographContinuation (1/2 : ℂ) := by
  have hn : AnalyticAt ℂ (fun w : ℂ => 2*w-1) (1/2) := by fun_prop
  exact hn.div (spectrographZeroFunction_analyticAt _) (by
    rw [spectrographZeroFunction_half]
    norm_num)

open WithTop.LinearOrderedAddCommGroup in
/-- The poles and their orders recover exactly the nontrivial zeta zeros. -/
theorem spectrographContinuation_pole_order_iff (z : ℂ) (hz : 0 < z.re)
    (r : ℕ) (hr : 0 < r) :
    meromorphicOrderAt spectrographContinuation z = -((r : ℤ) : WithTop ℤ) ↔
      riemannZeta (2*z) = 0 ∧ 0 < (2*z).re ∧ (2*z).re < 1 ∧
        analyticOrderAt riemannZeta (2*z) = r := by
  by_cases he : 2*z = 1
  · have hh : z = 1/2 := by linear_combination he / 2
    have hn := hh ▸ spectrographContinuation_analyticAt_half
    have hnot : meromorphicOrderAt spectrographContinuation z ≠ ((-(r : ℤ)) : WithTop ℤ) := by
      intro h
      have hnonneg := hn.meromorphicOrderAt_nonneg
      rw [h] at hnonneg
      exact (not_le_of_gt (by exact_mod_cast (show -(r : ℤ) < 0 by omega))) hnonneg
    simp only [he, Complex.one_re, lt_irrefl, false_and, and_false, iff_false]
    simpa only [coe_neg] using hnot
  · have hn : AnalyticAt ℂ (fun w : ℂ => 2*w-1) z := by fun_prop
    have hzero := spectrographZeroFunction_analyticAt z
    have hlin : meromorphicOrderAt (fun w : ℂ => 2*w-1) z = 0 := by
      rw [hn.meromorphicOrderAt_eq, hn.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr he)]
      simp
    have horder : meromorphicOrderAt spectrographContinuation z =
        -(ENat.map (Nat.cast : ℕ → ℤ) (analyticOrderAt spectrographZeroFunction z)) := by
      change meromorphicOrderAt ((fun w : ℂ => 2*w-1) / spectrographZeroFunction) z = _
      rw [meromorphicOrderAt_div hn.meromorphicAt hzero.meromorphicAt,
        hlin, hzero.meromorphicOrderAt_eq, zero_sub]
    have hneg : -((r : ℤ) : WithTop ℤ) =
        -(ENat.map (Nat.cast : ℕ → ℤ) (r : ℕ∞)) := by
      rw [ENat.map_natCast]
    rw [horder, hneg, neg_inj, ENat.map_natCast_inj]
    have horderζ := spectrographZeroFunction_order z hz he
    constructor
    · intro hm
      have hv : spectrographZeroFunction z = 0 := by
        by_contra hv
        have h0 := hzero.analyticOrderAt_eq_zero.mpr hv
        rw [hm] at h0
        exact (Nat.ne_of_gt hr) (by exact_mod_cast h0)
      obtain ⟨hζ, hpos, hlt⟩ := (spectrographZeroFunction_eq_zero_iff z hz).mp hv
      exact ⟨hζ, hpos, hlt, horderζ ▸ hm⟩
    · rintro ⟨_, _, _, hm⟩
      exact horderζ.trans hm

end TruncatedSieveFlux
