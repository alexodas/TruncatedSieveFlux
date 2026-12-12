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


/-- Admissible unknown signs: only the sign at two is fixed. -/
def SignModel (f : ℕ → ℝ) : Prop :=
  f 1 = 1 ∧ f 2 = -1 ∧
  (∀ m n : ℕ, Nat.Coprime m n → f (m*n) = f m * f n) ∧
  (∀ p : ℕ, Nat.Prime p → f p = 1 ∨ f p = -1) ∧
  (∀ n : ℕ, ¬ Squarefree n → f n = 0)

noncomputable def signedSignal (f : ℕ → ℝ) (m B : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 B, f d * (((m % d : ℕ) : ℝ) / (d : ℝ))

noncomputable def signedMean (f : ℕ → ℝ) (B T : ℕ) : ℝ :=
  (∑ m ∈ Finset.range T, signedSignal f m B) / (T : ℝ)

/-- Actual complete-period diagonal variance of the unknown signal. -/
noncomputable def diagonalVariance (f : ℕ → ℝ) (B : ℕ) : ℝ :=
  (∑ m ∈ Finset.range B.factorial,
    (signedSignal f m B - signedMean f B B.factorial)^2) / (B.factorial : ℝ)

noncomputable def oddResponse (f : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ j ∈ (Finset.Icc 1 (p-1)).filter (fun j => ¬ 2 ∣ j), f j / (j : ℝ)


private theorem model_bridge {f : ℕ → ℝ} (h : SignModel f) :
    TruncatedSieveFlux.DiagonalSignModel f := by
  rcases h with ⟨h1, h2, hm, hp, hs⟩
  exact ⟨h1, h2, hm, hp, hs⟩

private theorem diagonalVariance_eq (f : ℕ → ℝ) (B : ℕ) :
    diagonalVariance f B = TruncatedSieveFlux.signedVariance f B := by
  rw [TruncatedSieveFlux.signedVariance_eq_empirical_second_moment f B
    B.factorial (Nat.factorial_pos B) (fun d hd =>
      Nat.dvd_factorial (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2)]
  rfl

private theorem oddResponse_eq (f : ℕ → ℝ) (p : ℕ) :
    oddResponse f p = TruncatedSieveFlux.diagonalOddResponse f p := rfl

/-- All earlier diagonal observations are independent of later prime
signs. At twice the next odd prime the response never vanishes and its
sign becomes identifiable, without supplying any later signs. -/
theorem diagonal_first_observable_cutoff (f g : ℕ → ℝ)
    (hf : SignModel f) (hg : SignModel g)
    (p : ℕ) (hp : Nat.Prime p) (hp2 : 2 < p)
    (hprev : ∀ q : ℕ, Nat.Prime q → q < p → f q = g q) :
    (∀ B : ℕ, B < 2*p → diagonalVariance f B = diagonalVariance g B) ∧
    oddResponse f p ≠ 0 ∧
    (16 * (p : ℝ)^2 * (diagonalVariance f (2*p) - diagonalVariance f (2*p-1)) =
      1 + 2 * (p : ℝ) * f p * oddResponse f p) ∧
    (diagonalVariance f (2*p) = diagonalVariance g (2*p) ↔ f p = g p) := by
  simp only [diagonalVariance_eq, oddResponse_eq]
  have hfm := model_bridge hf
  have hgm := model_bridge hg
  have hbase := TruncatedSieveFlux.signedVariance_eq_of_earlier_prime_signs
    hfm hgm p (2*p-1) hprev (by omega)
  have hresp := TruncatedSieveFlux.diagonalOddResponse_eq_of_earlier_prime_signs
    hfm hgm p hprev
  refine ⟨fun B hB => TruncatedSieveFlux.signedVariance_eq_of_earlier_prime_signs
    hfm hgm p B hprev hB,
    TruncatedSieveFlux.diagonalOddResponse_ne_zero hfm p hp hp2,
    TruncatedSieveFlux.signedVariance_prime_increment hfm p hp hp2, ?_⟩
  constructor
  · intro he
    have hpos : 0 < |TruncatedSieveFlux.diagonalOddResponse f p / (8 * (p : ℝ))| :=
      abs_pos.mpr (div_ne_zero (TruncatedSieveFlux.diagonalOddResponse_ne_zero hfm p hp hp2)
        (by have := hp.pos; positivity))
    apply TruncatedSieveFlux.signedVariance_prime_two_models_unique
      hfm hgm p hp hp2 hprev (TruncatedSieveFlux.signedVariance f (2*p))
    · simpa only [sub_self, abs_zero] using hpos
    · rw [he, sub_self, abs_zero, ← hresp]
      exact hpos
  · intro he
    have h1 := TruncatedSieveFlux.signedVariance_prime_increment_eq hfm p hp hp2
    have h2 := TruncatedSieveFlux.signedVariance_prime_increment_eq hgm p hp hp2
    rw [hbase, he, hresp] at h1
    linarith

/-- One complete-period variance observation per odd prime up to N
identifies every positive coefficient up to N, with no supplied odd
prime signs and no off-diagonal observations. -/
theorem diagonal_sparse_exact_identifiability (f g : ℕ → ℝ)
    (hf : SignModel f) (hg : SignModel g) (N : ℕ)
    (h : ∀ p : ℕ, Nat.Prime p → 2 < p → p ≤ N →
      diagonalVariance f (2*p) = diagonalVariance g (2*p)) :
    ∀ n : ℕ, 0 < n → n ≤ N → f n = g n := by
  simp only [diagonalVariance_eq] at h
  exact TruncatedSieveFlux.signedVariance_sparse_exact_identifiability
    (model_bridge hf) (model_bridge hg) N h

/-- A common set of noisy diagonal observations identifies the same
coefficients whenever each candidate is within its strict half-gap
tolerance. The bound depends on earlier signs, not on later signs. -/
theorem diagonal_sparse_noisy_identifiability (f g : ℕ → ℝ)
    (hf : SignModel f) (hg : SignModel g) (N : ℕ) (x : ℕ → ℝ)
    (hx : ∀ p : ℕ, Nat.Prime p → 2 < p → p ≤ N →
      |x p - diagonalVariance f (2*p)| < |oddResponse f p / (8 * (p : ℝ))|)
    (hy : ∀ p : ℕ, Nat.Prime p → 2 < p → p ≤ N →
      |x p - diagonalVariance g (2*p)| < |oddResponse g p / (8 * (p : ℝ))|) :
    ∀ n : ℕ, 0 < n → n ≤ N → f n = g n := by
  simp only [diagonalVariance_eq, oddResponse_eq] at hx hy
  exact TruncatedSieveFlux.signedVariance_sparse_noisy_identifiability
    (model_bridge hf) (model_bridge hg) N x hx hy

#print axioms diagonal_first_observable_cutoff
#print axioms diagonal_sparse_exact_identifiability
#print axioms diagonal_sparse_noisy_identifiability

 
/-- Rational finite-product completion and exact covariance kernel. -/
def rationalCompletion (s : ℕ → ℚ) (n : ℕ) : ℚ :=
  if Squarefree n then ∏ q ∈ n.primeFactors, s q else 0

def rationalVariance (f : ℕ → ℚ) (B : ℕ) : ℚ :=
  ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc 1 B,
    (f i * f j) * (((Nat.gcd i j : ℚ)^2 - 1) / (((12 : ℕ) : ℚ) * (i : ℚ) * (j : ℚ)))

def rationalOddResponse (f : ℕ → ℚ) (p : ℕ) : ℚ :=
  ∑ j ∈ (Finset.Icc 1 (p-1)).filter (fun j => ¬ 2 ∣ j), f j / (j : ℚ)

def nearestSign (x base response : ℚ) : ℚ :=
  if |x - (base + (1 : ℚ)*response)| ≤ |x - (base + (-1 : ℚ)*response)|
  then 1 else -1

def predictSign (x : ℕ → ℚ) (p : ℕ) (s : ℕ → ℚ) : ℚ :=
  nearestSign (x p)
    (rationalVariance (rationalCompletion s) (2*p-1) +
      1 / (((16 : ℕ) : ℚ) * (p : ℚ)^2))
    (rationalOddResponse (rationalCompletion s) p / (((8 : ℕ) : ℚ) * (p : ℚ)))

def greedyStep (x : ℕ → ℚ) (p : ℕ) (s : ℕ → ℚ) : ℕ → ℚ :=
  fun q => if Nat.Prime p ∧ 2 < p ∧ q = p then predictSign x p s else s q

def greedySigns (x : ℕ → ℚ) (N : ℕ) : ℕ → ℚ :=
  Nat.rec (motive := fun _ => ℕ → ℚ)
    (fun q => if q = 2 then -1 else 1)
    (fun n s => greedyStep x (n+1) s) N

def rationalDecode (x : ℕ → ℚ) (N n : ℕ) : ℚ :=
  rationalCompletion (greedySigns x N) n

/-- Compatibility is expressed using the actual complete-period variance,
not the quadratic kernel used by the executable inverse. -/
def Compatible (x : ℕ → ℚ) (N : ℕ) (f : ℕ → ℝ) : Prop :=
  SignModel f ∧ ∀ p : ℕ, Nat.Prime p → 2 < p → p ≤ N →
    |(x p : ℝ) - diagonalVariance f (2*p)| <
      |oddResponse f p / (((8 : ℕ) : ℝ) * (p : ℝ))|


private theorem rationalCompletion_eq (s : ℕ → ℚ) (n : ℕ) :
    rationalCompletion s n = TruncatedSieveFlux.rationalDiagonalCompletion s n := rfl

private theorem rationalVariance_eq (f : ℕ → ℚ) (B : ℕ) :
    rationalVariance f B = TruncatedSieveFlux.rationalDiagonalVariance f B := by
  simp only [rationalVariance, TruncatedSieveFlux.rationalDiagonalVariance, Nat.cast_ofNat]

private theorem rationalOddResponse_eq (f : ℕ → ℚ) (p : ℕ) :
    rationalOddResponse f p = TruncatedSieveFlux.rationalDiagonalOddResponse f p := rfl

private theorem nearestSign_eq (x base response : ℚ) :
    nearestSign x base response = TruncatedSieveFlux.rationalDiagonalNearestSign x base response := rfl

private theorem predictSign_eq (x : ℕ → ℚ) (p : ℕ) (s : ℕ → ℚ) :
    predictSign x p s = TruncatedSieveFlux.rationalDiagonalPredictSign x p s := by
  have hc : rationalCompletion s = TruncatedSieveFlux.rationalDiagonalCompletion s :=
    funext (rationalCompletion_eq s)
  simp only [predictSign, TruncatedSieveFlux.rationalDiagonalPredictSign, nearestSign_eq,
    rationalVariance_eq, rationalOddResponse_eq, hc, Nat.cast_ofNat]

private theorem greedySigns_eq (x : ℕ → ℚ) (N : ℕ) :
    greedySigns x N = TruncatedSieveFlux.rationalDiagonalGreedySigns x N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    change greedyStep x (n+1) (greedySigns x n) =
      TruncatedSieveFlux.rationalDiagonalGreedySigns x (n+1)
    rw [TruncatedSieveFlux.rationalDiagonalGreedySigns, ih]
    funext q
    simp only [greedyStep, TruncatedSieveFlux.rationalDiagonalGreedyStep, predictSign_eq]

private theorem rationalDecode_eq (x : ℕ → ℚ) (N n : ℕ) :
    rationalDecode x N n = TruncatedSieveFlux.rationalDiagonalDecode x N n := by
  simp only [rationalDecode, TruncatedSieveFlux.rationalDiagonalDecode,
    rationalCompletion_eq, greedySigns_eq]

private theorem compatible_bridge {x : ℕ → ℚ} {N : ℕ} {f : ℕ → ℝ}
    (h : Compatible x N f) :
    TruncatedSieveFlux.DiagonalCompatible (fun i => (x i : ℝ)) N f := by
  refine ⟨model_bridge h.1, ?_⟩
  simpa only [diagonalVariance_eq, oddResponse_eq, Nat.cast_ofNat] using h.2

/-- The explicit rational inverse is correct for every compatible unknown
sign model, with just one observation per odd prime. -/
theorem rational_diagonal_decoder_correct (x : ℕ → ℚ) (f : ℕ → ℝ)
    (N : ℕ) (hf : Compatible x N f) :
    ∀ n : ℕ, 0 < n → n ≤ N → (rationalDecode x N n : ℝ) = f n := by
  intro n hn hnN
  rw [rationalDecode_eq]
  exact TruncatedSieveFlux.rationalDiagonalDecode_correct x N n
    (compatible_bridge hf) hn hnN

/-- Ideal arithmetic spectrometer: exact rational data exist, the same
decoder works for arbitrary compatible signs, and its output for compatible
Möbius observations determines the complete meromorphic spectrum. -/
theorem ideal_zeta_spectrometer :
    (∃ x : ℕ → ℚ, ∀ N : ℕ, Compatible x N (fun n => (ArithmeticFunction.moebius n : ℝ))) ∧
    (∀ (x : ℕ → ℚ) (f : ℕ → ℝ) (N n : ℕ), Compatible x N f →
      0 < n → n ≤ N → (rationalDecode x N n : ℝ) = f n) ∧
    (∀ x : ℕ → ℚ,
      (∀ N : ℕ, Compatible x N (fun n => (ArithmeticFunction.moebius n : ℝ))) →
      ∃ H Z : ℂ → ℂ,
        (∀ z : ℂ, 1/2 < z.re →
          LSeriesHasSum (fun n => ((rationalDecode x n n : ℝ) : ℂ)) (2*z) (H z)) ∧
        (∀ z : ℂ, 2*z ≠ 1 → H z = 1 / riemannZeta (2*z)) ∧
        (∀ z : ℂ, H z = (2*z-1) / Z z) ∧
        (∀ z : ℂ, MeromorphicAt H z ∧ AnalyticAt ℂ Z z) ∧
        Z (1/2 : ℂ) = 1 ∧
        (∀ z : ℂ, 0 < z.re →
          (Z z = 0 ↔ riemannZeta (2*z) = 0 ∧ 0 < (2*z).re ∧ (2*z).re < 1) ∧
          (Z z = 0 → analyticOrderAt Z z = analyticOrderAt riemannZeta (2*z))) ∧
        (∀ (z : ℂ) (m : ℕ), 0 < z.re → 0 < m →
          (meromorphicOrderAt H z = -((m : ℤ) : WithTop ℤ) ↔
            riemannZeta (2*z) = 0 ∧ 0 < (2*z).re ∧ (2*z).re < 1 ∧
              analyticOrderAt riemannZeta (2*z) = m))) := by
  have hm : (fun n => (ArithmeticFunction.moebius n : ℝ)) =
      TruncatedSieveFlux.moebiusReal := by
    funext n
    exact (TruncatedSieveFlux.moebiusReal_eq_int_cast n).symm
  refine ⟨?_, ?_, ?_⟩
  · let f : ℕ → ℚ := fun n => (ArithmeticFunction.moebius n : ℚ)
    let x : ℕ → ℚ := fun p => rationalVariance f (2*p)
    refine ⟨x, fun N => ?_⟩
    have hc : (fun n => (f n : ℝ)) = TruncatedSieveFlux.moebiusReal := by
      funext n
      simp only [f, Rat.cast_intCast, TruncatedSieveFlux.moebiusReal_eq_int_cast]
    have hx : ∀ p : ℕ, (x p : ℝ) =
        TruncatedSieveFlux.signedVariance TruncatedSieveFlux.moebiusReal (2*p) := by
      intro p
      change (rationalVariance f (2*p) : ℝ) = _
      rw [rationalVariance_eq, TruncatedSieveFlux.rationalDiagonalVariance_cast, hc]
    have hmodel := TruncatedSieveFlux.moebiusReal_diagonalSignModel
    rw [hm]
    refine ⟨⟨hmodel.one, hmodel.two, hmodel.multiplicative,
      hmodel.prime_sign, hmodel.nonsquarefree⟩, ?_⟩
    intro p hp hp2 hpN
    rw [hx, diagonalVariance_eq, sub_self, abs_zero, oddResponse_eq]
    exact abs_pos.mpr (div_ne_zero
      (TruncatedSieveFlux.diagonalOddResponse_ne_zero hmodel p hp hp2)
      (by have := hp.pos; positivity))
  · intro x f N n hf hn hnN
    exact rational_diagonal_decoder_correct x f N hf n hn hnN
  · intro x hx
    have hc : ∀ N : ℕ, TruncatedSieveFlux.DiagonalCompatible
        (fun i => (x i : ℝ)) N TruncatedSieveFlux.moebiusReal := by
      intro N
      rw [← hm]
      exact compatible_bridge (hx N)
    obtain ⟨_, _, H, Z, _, hrecip, hnorm, han, hhalf, hzeros, hpoles⟩ :=
      TruncatedSieveFlux.ideal_zeta_spectrometer (fun i => (x i : ℝ)) hc
    refine ⟨H, Z, ?_, hrecip, hnorm, han, hhalf, hzeros, hpoles⟩
    intro z hz
    have hs : 1 < (2*z).re := by
      rw [two_mul, Complex.add_re]
      linarith
    have hne : 2*z ≠ 1 := by
      intro he
      rw [he, Complex.one_re] at hs
      exact (lt_irrefl _ hs)
    rw [hrecip z hne]
    simp only [rationalDecode_eq]
    exact TruncatedSieveFlux.rationalDiagonalDecodedSequence_hasSum x hc z hz

#print axioms rational_diagonal_decoder_correct
#print axioms ideal_zeta_spectrometer

end TruncatedSieveFluxGeneralSpectrographComparator
