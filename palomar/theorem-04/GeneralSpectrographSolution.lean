module

public import Mathlib
import all VarianceResearch
import all GeneralSpectrographResearch
import all SpectrographResearch

public section

namespace TruncatedSieveFluxGeneralSpectrographComparator

open WithTop.LinearOrderedAddCommGroup

/-- The signed sum of fractional parts of the divisions by d ≤ B. -/
noncomputable def roundingError (m B : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 B,
    (ArithmeticFunction.moebius d : ℝ) * ((m % d : ℕ) / (d : ℝ))

/-- The mean over the residues from zero to T−1. -/
noncomputable def errorMean (B T : ℕ) : ℝ :=
  (∑ m ∈ Finset.range T, roundingError m B) / (T : ℝ)

/-- Complete-period covariance of the two centered rounding signals. -/
noncomputable def covariance (B R T : ℕ) : ℝ :=
  (∑ m ∈ Finset.range T,
    (roundingError m B - errorMean B T) *
    (roundingError m R - errorMean R T)) / (T : ℝ)

noncomputable def Q (B R : ℕ) : ℝ :=
  covariance B R (max B R).factorial

noncomputable def W (n R : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 R,
    (ArithmeticFunction.moebius d : ℝ) *
      (((Nat.gcd n d : ℝ)^2 - 1) / (d : ℝ))

def L (R : ℕ) : ℕ := (Finset.Icc 1 R).lcm id

noncomputable def decode (k R : ℕ) (u v : ℝ) : ℝ :=
  -(((24 : ℕ) : ℝ) * (k : ℝ) * (u-v)) / W (2*k) R

noncomputable def coefficient (k R : ℕ) : ℝ :=
  decode k R (Q (2*k) R) (Q (2*k-1) R)

def P (R : ℕ) : ℕ := ∏ p ∈ (Finset.Icc 1 R).filter Nat.Prime, p

noncomputable def calibrated (k R : ℕ) : ℝ :=
  if Nat.Coprime k (P R) then
    (k : ℝ) * (Q (2*k) R - Q (2*k-1) R) / Q 2 R
  else 0

noncomputable def eulerFactor (R : ℕ) (z : ℂ) : ℂ :=
  ∏ p ∈ (Finset.Icc 1 R).filter Nat.Prime, (1 - (p : ℂ)^(-(((2 : ℕ) : ℂ)*z)))

noncomputable def zeroSpectrum (R : ℕ) (z : ℂ) : ℂ :=
  eulerFactor R z * riemannZeta₁ (((2 : ℕ) : ℂ)*z)

noncomputable def poleSpectrum (R : ℕ) (z : ℂ) : ℂ :=
  (((2 : ℕ) : ℂ)*z-1) / zeroSpectrum R z

private theorem roundingError_eq (m B : ℕ) :
    roundingError m B = TruncatedSieveFlux.roundingError m B := by
  simp only [roundingError, TruncatedSieveFlux.roundingError_eq_mod_sum,
    TruncatedSieveFlux.moebiusReal_eq_int_cast]

private theorem errorMean_eq (B T : ℕ) :
    errorMean B T = TruncatedSieveFlux.empiricalErrorMean B T := by
  simp only [errorMean, TruncatedSieveFlux.empiricalErrorMean, roundingError_eq]

private theorem covariance_eq (B R T : ℕ) :
    covariance B R T = TruncatedSieveFlux.empiricalGeneralCovariance B R T := by
  simp only [covariance, TruncatedSieveFlux.empiricalGeneralCovariance,
    roundingError_eq, errorMean_eq]

private theorem Q_eq (B R : ℕ) :
    Q B R = TruncatedSieveFlux.generalCovariance B R := by
  simp only [Q, TruncatedSieveFlux.generalCovariance, covariance_eq]

private theorem W_eq (n R : ℕ) :
    W n R = TruncatedSieveFlux.generalReferenceWeight n R := by
  simp only [W, TruncatedSieveFlux.generalReferenceWeight,
    TruncatedSieveFlux.moebiusReal_eq_int_cast]

private theorem L_eq (R : ℕ) : L R = TruncatedSieveFlux.generalReferenceLCM R := rfl
private theorem P_eq (R : ℕ) : P R = TruncatedSieveFlux.generalReferencePrimeProduct R := rfl

private theorem decode_eq (k R : ℕ) (u v : ℝ) :
    decode k R u v = TruncatedSieveFlux.generalMeasuredCoefficient k R u v := by
  simp only [decode, TruncatedSieveFlux.generalMeasuredCoefficient, W_eq, Nat.cast_ofNat]

private theorem coefficient_eq (k R : ℕ) :
    coefficient k R = TruncatedSieveFlux.generalSpectrographCoefficient k R := by
  simp only [coefficient, decode, TruncatedSieveFlux.generalSpectrographCoefficient, Q_eq, W_eq, Nat.cast_ofNat]

private theorem calibrated_eq (k R : ℕ) :
    calibrated k R = TruncatedSieveFlux.generalCalibratedCoefficient k R := by
  simp only [calibrated, TruncatedSieveFlux.generalCalibratedCoefficient, P_eq, Q_eq]

private theorem eulerFactor_eq (R : ℕ) :
    eulerFactor R = TruncatedSieveFlux.generalCalibratedEulerFactor R := by
  funext z
  simp only [eulerFactor, TruncatedSieveFlux.generalCalibratedEulerFactor, Nat.cast_ofNat]

private theorem zeroSpectrum_eq (R : ℕ) :
    zeroSpectrum R = TruncatedSieveFlux.generalCalibratedZeroFunction R := by
  funext z
  simp only [zeroSpectrum, TruncatedSieveFlux.generalCalibratedZeroFunction, eulerFactor_eq,
    Nat.cast_ofNat]

private theorem poleSpectrum_eq (R : ℕ) :
    poleSpectrum R = TruncatedSieveFlux.generalCalibratedContinuation R := by
  funext z
  simp only [poleSpectrum, TruncatedSieveFlux.generalCalibratedContinuation, zeroSpectrum_eq,
    Nat.cast_ofNat]

/-- Universal noncancellation of the even reference weights, including
indices sharing primes with the reference, with a uniform lower bound. -/
theorem universal_covariance_inversion :
    (∀ B R T : ℕ, 0 < T →
      (∀ d ∈ Finset.Icc 1 B, d ∣ T) →
      (∀ d ∈ Finset.Icc 1 R, d ∣ T) →
      Q B R = covariance B R T) ∧
    (∀ n R : ℕ, 0 < n →
      12 * (n : ℝ) * (Q n R - Q (n-1) R) =
        (ArithmeticFunction.moebius n : ℝ) * W n R) ∧
    (∀ k R : ℕ, 0 < k → 2 ≤ R →
      W (2*k) R ≠ 0 ∧
      1 / (L R : ℝ) ≤ |W (2*k) R| ∧
      coefficient k R = -(ArithmeticFunction.moebius (2*k) : ℝ)) := by
  simp only [Q_eq, covariance_eq, W_eq, L_eq, coefficient_eq,
    ← TruncatedSieveFlux.moebiusReal_eq_int_cast]
  refine ⟨TruncatedSieveFlux.generalCovariance_eq_common_period,
    TruncatedSieveFlux.generalCovariance_increment_weight, ?_⟩
  intro k R hk hR
  have hw := TruncatedSieveFlux.generalReferenceWeight_ne_zero k R hk hR
  exact ⟨hw, TruncatedSieveFlux.generalReferenceWeight_abs_lower_bound_lcm k R hk hR,
    TruncatedSieveFlux.generalSpectrographCoefficient_eq_neg_moebius k R hk hw⟩

/-- Two perturbed observations per index determine the exact integer
coefficients on any finite range with independently chosen references. -/
theorem finite_noisy_covariance_recovery (N : ℕ) (r : ℕ → ℕ)
    (u v : ℕ → ℝ)
    (hr : ∀ k ∈ Finset.Icc 1 N, 2 ≤ r k)
    (hu : ∀ k ∈ Finset.Icc 1 N,
      |u k - Q (2*k) (r k)| < 1 / (96 * (k : ℝ) * (L (r k) : ℝ)))
    (hv : ∀ k ∈ Finset.Icc 1 N,
      |v k - Q (2*k-1) (r k)| < 1 / (96 * (k : ℝ) * (L (r k) : ℝ))) :
    ∀ k ∈ Finset.Icc 1 N, ∀ a : ℤ,
      (|decode k (r k) (u k) (v k) - (a : ℝ)| < 1/2 ↔
        a = -ArithmeticFunction.moebius (2*k)) := by
  intro k hk a
  simpa only [decode_eq, Q_eq, L_eq] using
    TruncatedSieveFlux.generalMeasuredCoefficient_lcm_integer_iff k (r k)
      (Finset.mem_Icc.mp hk).1 (hr k hk) (u k) (v k)
      (by simpa only [Q_eq, L_eq] using hu k hk)
      (by simpa only [Q_eq, L_eq] using hv k hk) a

/-- Exact spectral recovery from either varying references or a single
calibration, without losing zeros, adding zeros, or changing multiplicities. -/
theorem calibrated_exact_spectral_correspondence :
    (∀ R : ℕ, 2 ≤ R → Q 2 R ≠ 0 ∧
      ∀ k : ℕ, 0 < k → calibrated k R =
        if Nat.Coprime k (P R) then (ArithmeticFunction.moebius k : ℝ) else 0) ∧
    (∀ r : ℕ → ℕ, (∀ k, 0 < k → 2 ≤ r k) →
      ∀ z : ℂ, 1/2 < z.re →
        LSeriesHasSum (fun k => (coefficient k (r k) : ℂ)) (((2 : ℕ) : ℂ)*z)
          (1 / ((1 - ((2 : ℕ) : ℂ)^(-(((2 : ℕ) : ℂ)*z))) * riemannZeta (((2 : ℕ) : ℂ)*z)))) ∧
    (∀ R : ℕ, 2 ≤ R → ∀ z : ℂ, 1/2 < z.re →
      LSeriesHasSum (fun k => (calibrated k R : ℂ)) (((2 : ℕ) : ℂ)*z)
        (poleSpectrum R z)) ∧
    (∀ (R : ℕ) (z : ℂ), ((2 : ℕ) : ℂ)*z ≠ 1 →
      poleSpectrum R z = 1 / (eulerFactor R z * riemannZeta (((2 : ℕ) : ℂ)*z))) ∧
    (∀ (R : ℕ) (z : ℂ), MeromorphicAt (poleSpectrum R) z ∧
      AnalyticAt ℂ (zeroSpectrum R) z) ∧
    (∀ R : ℕ, zeroSpectrum R (1/2 : ℂ) =
      ∏ p ∈ (Finset.Icc 1 R).filter Nat.Prime, (1 - (p : ℂ)⁻¹)) ∧
    (∀ R : ℕ, zeroSpectrum R (1/2 : ℂ) ≠ 0) ∧
    (∀ (R : ℕ) (z : ℂ), 0 < z.re →
      (zeroSpectrum R z = 0 ↔
        riemannZeta (((2 : ℕ) : ℂ)*z) = 0 ∧ 0 < (((2 : ℕ) : ℂ)*z).re ∧ (((2 : ℕ) : ℂ)*z).re < 1) ∧
      (zeroSpectrum R z = 0 →
        analyticOrderAt (zeroSpectrum R) z = analyticOrderAt riemannZeta (((2 : ℕ) : ℂ)*z))) ∧
    (∀ (R : ℕ) (z : ℂ) (m : ℕ), 0 < z.re → 0 < m →
      (meromorphicOrderAt (poleSpectrum R) z = -((m : ℤ) : WithTop ℤ) ↔
        riemannZeta (((2 : ℕ) : ℂ)*z) = 0 ∧ 0 < (((2 : ℕ) : ℂ)*z).re ∧ (((2 : ℕ) : ℂ)*z).re < 1 ∧
          analyticOrderAt riemannZeta (((2 : ℕ) : ℂ)*z) = m)) := by
  simp only [Q_eq, P_eq, calibrated_eq, coefficient_eq, poleSpectrum_eq,
    zeroSpectrum_eq, eulerFactor_eq, ← TruncatedSieveFlux.moebiusReal_eq_int_cast, Nat.cast_ofNat]
  obtain ⟨_, _, _, _, hcal, hseries, hrecip, han, hhalf, hhalfne, hzeros, hpoles⟩ :=
    TruncatedSieveFlux.general_arithmetic_spectrograph
  refine ⟨hcal, ?_, hseries, hrecip, han, hhalf, hhalfne, hzeros, hpoles⟩
  intro r hr z hz
  have h := TruncatedSieveFlux.generalVariableReferenceDirichletSeries_hasSum r hr z hz
  rw [TruncatedSieveFlux.spectrographContinuation_eq_dirichletSeries z hz,
    TruncatedSieveFlux.spectrographDirichletSeries_eq_zeta z hz] at h
  exact h

#print axioms universal_covariance_inversion
#print axioms finite_noisy_covariance_recovery
#print axioms calibrated_exact_spectral_correspondence

end TruncatedSieveFluxGeneralSpectrographComparator
