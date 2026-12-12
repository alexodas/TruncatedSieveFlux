module

public import Mathlib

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
  sorry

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
  sorry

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
  sorry

end TruncatedSieveFluxGeneralSpectrographComparator
