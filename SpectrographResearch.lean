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

end TruncatedSieveFlux
