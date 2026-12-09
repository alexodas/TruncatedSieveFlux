module

public import Mathlib
import all SieveSupport
import all VarianceResearch
import all OscillationResearch
import all OscillationZetaBridge

public section

namespace TruncatedSieveFluxOscillationComparator

/-- The classical integer Möbius function embedded in the reals. -/
noncomputable def moebiusReal (d : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius d : ℤ) : ℝ)

/-- The signed fractional-part sum at cutoff B and integer argument m. -/
noncomputable def roundingError (m B : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 B,
    moebiusReal d * (((m % d : ℕ) : ℝ) / (d : ℝ))

/-- The arithmetic mean over m = 0, ..., T-1. -/
noncomputable def empiricalErrorMean (B T : ℕ) : ℝ :=
  (∑ m ∈ Finset.range T, roundingError m B) / (T : ℝ)

/-- The mean squared deviation over m = 0, ..., T-1. -/
noncomputable def empiricalSecondMoment (B T : ℕ) : ℝ :=
  (∑ m ∈ Finset.range T,
    (roundingError m B - empiricalErrorMean B T) ^ 2) / (T : ℝ)

/-- Complete-period variance using the factorial period, including B = 0. -/
noncomputable def canonicalVariance (B : ℕ) : ℝ :=
  empiricalSecondMoment B B.factorial

/-- The averaged variance remainder for the leading coefficient C. -/
noncomputable def averagedRemainder (C X : ℝ) : ℝ :=
  (@intervalIntegral ℝ Real.normedAddCommGroup
    (NormedField.toNormedSpace : NormedSpace ℝ ℝ)
    (fun t : ℝ => canonicalVariance (Nat.floor t)) 0 X
    (@MeasureTheory.MeasureSpace.volume ℝ Real.measureSpace)) / X - C * X / (1 + 1)

private theorem bridge_error (m B : ℕ) :
    roundingError m B = TruncatedSieveFlux.roundingError m B :=
  (TruncatedSieveFlux.roundingError_eq_mod_sum m B).symm

private theorem bridge_mean (B T : ℕ) :
    empiricalErrorMean B T = TruncatedSieveFlux.empiricalErrorMean B T := by
  unfold empiricalErrorMean TruncatedSieveFlux.empiricalErrorMean
  apply congrArg (fun y : ℝ => y / (T : ℝ))
  apply Finset.sum_congr rfl
  intro m hm
  exact bridge_error m B

private theorem bridge_second (B T : ℕ) :
    empiricalSecondMoment B T = TruncatedSieveFlux.empiricalSecondMoment B T := by
  unfold empiricalSecondMoment TruncatedSieveFlux.empiricalSecondMoment
  rw [bridge_mean B T]
  apply congrArg (fun y : ℝ => y / (T : ℝ))
  apply Finset.sum_congr rfl
  intro m hm
  rw [bridge_error m B]

private theorem bridge_canonical (B : ℕ) :
    canonicalVariance B = TruncatedSieveFlux.canonicalVariance B := by
  unfold canonicalVariance TruncatedSieveFlux.canonicalVariance
  exact bridge_second B B.factorial

/-- There are a positive linear variance coefficient C, a universal
square-root error constant K, and a positive oscillation coefficient c.
The same C governs both the complete-period variance law and the integral
remainder, which has excursions of both signs of size at least c X^(1/4)
beyond every real threshold X₀ ≥ 1. No zeta hypothesis is assumed. -/
theorem variance_quarterPower_oscillation :
    ∃ C K c : ℝ, (1/384 : ℝ) ≤ C ∧ 0 ≤ K ∧ 0 < c ∧
      (∀ B T : ℕ, 0 < B → 0 < T →
        (∀ d ∈ Finset.Icc 1 B, d ∣ T) →
        |empiricalSecondMoment B T - C * (B : ℝ)| ≤ K * Real.sqrt (B : ℝ)) ∧
      (∀ X₀ : ℝ, 1 ≤ X₀ →
        ∃ Xp Xm : ℝ, X₀ ≤ Xp ∧ X₀ ≤ Xm ∧
          c * Xp ^ (1 / 4 : ℝ) ≤ averagedRemainder C Xp ∧
          averagedRemainder C Xm ≤ -c * Xm ^ (1 / 4 : ℝ)) := by
  obtain ⟨c, hc, hosc⟩ := TruncatedSieveFlux.variance_quarterPower_oscillation_integral
  refine ⟨TruncatedSieveFlux.varianceDensity,
    (8 * TruncatedSieveFlux.gcdEnergyMajorantTotal + 4) / 12,
    c, TruncatedSieveFlux.varianceDensity_ge_one_over_384, ?_, hc, ?_, ?_⟩
  · linarith [TruncatedSieveFlux.gcdEnergyMajorantTotal_nonneg]
  · intro B T hB hTpos hT
    rw [bridge_second]
    exact TruncatedSieveFlux.periodicVariance_sub_density_sqrt_le B T hB hTpos hT
  · intro X₀ hX₀
    obtain ⟨Xp, Xm, hp, hm, hplus, hminus⟩ := hosc X₀ hX₀
    refine ⟨Xp, Xm, hp, hm, ?_, ?_⟩
    · simpa only [averagedRemainder, bridge_canonical, one_add_one_eq_two] using hplus
    · simpa only [averagedRemainder, bridge_canonical, one_add_one_eq_two] using hminus

#print axioms variance_quarterPower_oscillation

end TruncatedSieveFluxOscillationComparator
