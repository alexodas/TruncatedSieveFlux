module

public import Mathlib
import all SieveSupport
import all VarianceResearch

public section

namespace TruncatedSieveFluxComparator

/-- The classical integer Möbius function, embedded into the reals. -/
noncomputable def moebiusReal (d : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius d : ℤ) : ℝ)

/-- The signed sum of fractional parts, with integer remainder notation. -/
noncomputable def roundingError (m B : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 B,
    moebiusReal d * (((m % d : ℕ) : ℝ) / (d : ℝ))

/-- The mean on the integers from zero to T-1. -/
noncomputable def empiricalErrorMean (B T : ℕ) : ℝ :=
  (∑ m ∈ Finset.range T, roundingError m B) / (T : ℝ)

/-- The mean squared deviation from that mean. -/
noncomputable def empiricalSecondMoment (B T : ℕ) : ℝ :=
  (∑ m ∈ Finset.range T,
    (roundingError m B - empiricalErrorMean B T) ^ 2) / (T : ℝ)

private theorem bridge_error (m B : ℕ) :
    roundingError m B = TruncatedSieveFlux.roundingError m B :=
  (TruncatedSieveFlux.roundingError_eq_mod_sum m B).symm

private theorem bridge_mean (B H : ℕ) :
    empiricalErrorMean B H =
      TruncatedSieveFlux.empiricalErrorMean B H := by
  unfold empiricalErrorMean TruncatedSieveFlux.empiricalErrorMean
  apply congrArg (fun y : ℝ => y / (H : ℝ))
  apply Finset.sum_congr rfl
  intro m hm
  exact bridge_error m B

private theorem bridge_second (B H : ℕ) :
    empiricalSecondMoment B H =
      TruncatedSieveFlux.empiricalSecondMoment B H := by
  unfold empiricalSecondMoment TruncatedSieveFlux.empiricalSecondMoment
  rw [bridge_mean B H]
  apply congrArg (fun y : ℝ => y / (H : ℝ))
  apply Finset.sum_congr rfl
  intro m hm
  rw [bridge_error m B]

/-- Positive linear variance asymptotic, with an explicit positive
lower bound on the leading coefficient and a universal square-root error.
The same constants work for all positive cutoffs and full common periods. -/
theorem variance_asymptotic :
    ∃ C K : ℝ, (1/384 : ℝ) ≤ C ∧ 0 ≤ K ∧
      ∀ B T : ℕ, 0 < B → 0 < T →
        (∀ d ∈ Finset.Icc 1 B, d ∣ T) →
        |empiricalSecondMoment B T - C*(B : ℝ)| ≤ K*Real.sqrt (B : ℝ) := by
  refine ⟨TruncatedSieveFlux.varianceDensity,
    (8*TruncatedSieveFlux.gcdEnergyMajorantTotal+4)/12,
    TruncatedSieveFlux.varianceDensity_ge_one_over_384, ?_, ?_⟩
  · linarith [TruncatedSieveFlux.gcdEnergyMajorantTotal_nonneg]
  · intro B T hB hTpos hT
    rw [bridge_second]
    exact TruncatedSieveFlux.periodicVariance_sub_density_sqrt_le B T hB hTpos hT

end TruncatedSieveFluxComparator
