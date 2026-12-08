module

public import VarianceResearch

public section

namespace TruncatedSieveFlux

/-!
# Foundations for the averaged variance remainder (M006)

A fixed representative of the complete-period variance and its finite
piecewise-constant averaging formula. The exact integral bridge and the
analytic oscillation argument are separate tasks.
-/

/-- The complete-period variance, using the canonical factorial period. -/
noncomputable def canonicalVariance (B : ℕ) : ℝ :=
  empiricalSecondMoment B B.factorial

/-- The GCD energy in the same normalization as the variance. -/
noncomputable def scaledGcdEnergy (B : ℕ) : ℝ :=
  moebiusGcdEnergy B / 12

theorem canonicalVariance_eq_common_period (B T : ℕ) (hTpos : 0 < T)
    (hT : ∀ d ∈ Finset.Icc 1 B, d ∣ T) :
    canonicalVariance B = empiricalSecondMoment B T := by
  unfold canonicalVariance
  exact empiricalSecondMoment_eq_of_common_periods B B.factorial T
    (Nat.factorial_pos B) hTpos
    (fun d hd => Nat.dvd_factorial (Finset.mem_Icc.mp hd).1
      (Finset.mem_Icc.mp hd).2) hT

theorem scaledEnergy_sub_canonicalVariance (B : ℕ) :
    scaledGcdEnergy B - canonicalVariance B =
      varianceHarmonicCorrection B ^ 2 / 12 := by
  have h := twelve_mul_variance_eq_gcd_energy_sub_sq B B.factorial
    (Nat.factorial_pos B)
    (fun d hd => Nat.dvd_factorial (Finset.mem_Icc.mp hd).1
      (Finset.mem_Icc.mp hd).2)
  unfold scaledGcdEnergy canonicalVariance
  linarith

theorem canonicalVariance_zero : canonicalVariance 0 = 0 := by
  have he : Finset.Icc (1 : ℕ) 0 = ∅ :=
    Finset.Icc_eq_empty_of_lt (by decide)
  have hperiod : ∀ d ∈ Finset.Icc (1 : ℕ) 0, d ∣ Nat.factorial 0 := by
    intro d hd
    simp [he] at hd
  unfold canonicalVariance
  rw [empiricalSecondMoment_eq_gcd_sum 0 (Nat.factorial 0)
    (Nat.factorial_pos 0) hperiod]
  simp [he]

/-- Finite averaging over N whole unit cells and one partial cell of
length r. For X > 0, the intended choice is N = floor X, r = X - N. -/
noncomputable def cutoffAverage (f : ℕ → ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  ((∑ b ∈ Finset.range N, f b) + r * f N) / ((N : ℝ) + r)

theorem cutoffAverage_sub (f g : ℕ → ℝ) (N : ℕ) (r : ℝ) :
    cutoffAverage (fun b => f b - g b) N r =
      cutoffAverage f N r - cutoffAverage g N r := by
  simp only [cutoffAverage, Finset.sum_sub_distrib]
  ring

theorem cutoffAverage_nonneg (f : ℕ → ℝ) (N : ℕ) (r : ℝ)
    (hr : 0 ≤ r) (hf : ∀ b, 0 ≤ f b) :
    0 ≤ cutoffAverage f N r := by
  unfold cutoffAverage
  exact div_nonneg
    (add_nonneg (Finset.sum_nonneg (fun b _ => hf b)) (mul_nonneg hr (hf N)))
    (add_nonneg (Nat.cast_nonneg N) hr)

theorem cutoffAverage_le_const (f : ℕ → ℝ) (N : ℕ) (r L : ℝ)
    (hr : 0 ≤ r) (hden : 0 < (N : ℝ) + r) (hf : ∀ b, f b ≤ L) :
    cutoffAverage f N r ≤ L := by
  have hs : (∑ b ∈ Finset.range N, f b) ≤ (N : ℝ) * L := by
    calc
      _ ≤ ∑ _b ∈ Finset.range N, L :=
        Finset.sum_le_sum (fun b _ => hf b)
      _ = _ := by simp [nsmul_eq_mul]
  have hm := mul_le_mul_of_nonneg_left (hf N) hr
  unfold cutoffAverage
  apply (div_le_iff₀ hden).2
  linarith [show L * ((N : ℝ) + r) = (N : ℝ) * L + r * L by ring]

/-- Finite-cell representation of the averaged variance remainder. -/
noncomputable def averagedVarianceRemainder (X : ℝ) : ℝ :=
  cutoffAverage canonicalVariance (Nat.floor X) (X - (Nat.floor X : ℝ)) -
    varianceDensity * X / 2

/-- Corresponding finite-cell representation using normalized GCD energy. -/
noncomputable def averagedEnergyRemainder (X : ℝ) : ℝ :=
  cutoffAverage scaledGcdEnergy (Nat.floor X) (X - (Nat.floor X : ℝ)) -
    varianceDensity * X / 2

/-- The bounded harmonic correction stays bounded after cutoff averaging.
This is the arithmetic bridge for transferring oscillations of the energy
to oscillations of the original variance. -/
theorem averagedRemainders_comparison (X : ℝ) (hX : 0 < X) :
    0 ≤ averagedEnergyRemainder X - averagedVarianceRemainder X ∧
    averagedEnergyRemainder X - averagedVarianceRemainder X ≤ 1 / 3 := by
  let N := Nat.floor X
  let r := X - (N : ℝ)
  have hr : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le hX.le)
  have hden : 0 < (N : ℝ) + r := by
    dsimp [r]
    linarith
  have heq : averagedEnergyRemainder X - averagedVarianceRemainder X =
      cutoffAverage (fun B => varianceHarmonicCorrection B ^ 2 / 12) N r := by
    unfold averagedEnergyRemainder averagedVarianceRemainder
    change (cutoffAverage scaledGcdEnergy N r - varianceDensity * X / 2) -
      (cutoffAverage canonicalVariance N r - varianceDensity * X / 2) = _
    rw [show (cutoffAverage scaledGcdEnergy N r - varianceDensity * X / 2) -
      (cutoffAverage canonicalVariance N r - varianceDensity * X / 2) =
      cutoffAverage scaledGcdEnergy N r - cutoffAverage canonicalVariance N r by ring,
      ← cutoffAverage_sub]
    apply congrArg (fun f : ℕ → ℝ => cutoffAverage f N r)
    funext B
    exact scaledEnergy_sub_canonicalVariance B
  rw [heq]
  constructor
  · exact cutoffAverage_nonneg _ N r hr (fun B => by positivity)
  · apply cutoffAverage_le_const _ N r _ hr hden
    intro B
    linarith [varianceHarmonicCorrection_sq_le_four B]

end TruncatedSieveFlux
