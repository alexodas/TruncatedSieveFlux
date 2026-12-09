module

public import VarianceResearch
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.LSeries.ZetaZeros
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Analytic.Uniqueness

public section

namespace TruncatedSieveFlux

/-!
# Foundations for the averaged variance remainder (M006)

A fixed representative of the complete-period variance and its finite
piecewise-constant averaging formula. The integral bridge is developed below; the
analytic oscillation argument remains separate.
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


/-! ## Exact integral representation of cutoff averages -/

open MeasureTheory

/-- On one whole or partial unit cell, the floor-indexed function is
constant away from the endpoints. No regularity of the sequence is needed. -/
private theorem floorCell_integrable_integral (f : ℕ → ℝ) (k : ℕ) (b : ℝ)
    (hkb : (k : ℝ) ≤ b) (hb : b ≤ (k : ℝ) + 1) :
    IntervalIntegrable (fun t : ℝ => f (Nat.floor t)) volume (k : ℝ) b ∧
      (∫ t in (k : ℝ)..b, f (Nat.floor t)) = (b - (k : ℝ)) * f k := by
  have heq : Set.EqOn (fun t : ℝ => f (Nat.floor t)) (fun _ : ℝ => f k)
      (Set.uIoo (k : ℝ) b) := by
    rw [Set.uIoo_of_le hkb]
    intro t ht
    have hnonneg : 0 ≤ t := (Nat.cast_nonneg k).trans ht.1.le
    have hk : Nat.floor t = k :=
      (Nat.floor_eq_iff hnonneg).2 ⟨ht.1.le, ht.2.trans_le hb⟩
    change f (Nat.floor t) = f k
    exact congrArg f hk
  constructor
  · exact (intervalIntegrable_congr_uIoo heq).2 intervalIntegrable_const
  · rw [intervalIntegral.integral_congr_uIoo heq, intervalIntegral.integral_const]
    simp [smul_eq_mul]

/-- Integrating a floor-indexed sequence up to a natural endpoint gives
the sum of its values over the preceding whole unit cells. -/
theorem floorSequence_integrable_integral_nat (f : ℕ → ℝ) (N : ℕ) :
    IntervalIntegrable (fun t : ℝ => f (Nat.floor t)) volume 0 (N : ℝ) ∧
      (∫ t in (0 : ℝ)..(N : ℝ), f (Nat.floor t)) = ∑ b ∈ Finset.range N, f b := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hk := floorCell_integrable_integral f n ((n : ℝ) + 1)
      (by linarith) (le_refl _)
    simp only [Nat.cast_succ]
    constructor
    · exact ih.1.trans hk.1
    · rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 hk.1,
        ih.2, hk.2, Finset.sum_range_succ]
      <;> ring

/-- The final partial cell supplies the exact fractional-endpoint term. -/
theorem floorSequence_integrable_integral (f : ℕ → ℝ) (X : ℝ) (hX : 0 ≤ X) :
    IntervalIntegrable (fun t : ℝ => f (Nat.floor t)) volume 0 X ∧
      (∫ t in (0 : ℝ)..X, f (Nat.floor t)) =
        (∑ b ∈ Finset.range (Nat.floor X), f b) +
          (X - (Nat.floor X : ℝ)) * f (Nat.floor X) := by
  have hn := floorSequence_integrable_integral_nat f (Nat.floor X)
  have hk := floorCell_integrable_integral f (Nat.floor X) X
    (Nat.floor_le hX) (Nat.lt_floor_add_one X).le
  constructor
  · exact hn.1.trans hk.1
  · rw [← intervalIntegral.integral_add_adjacent_intervals hn.1 hk.1,
      hn.2, hk.2]

/-- The finite cutoff average is exactly the normalized real integral. -/
theorem cutoffAverage_eq_integral (f : ℕ → ℝ) (X : ℝ) (hX : 0 ≤ X) :
    cutoffAverage f (Nat.floor X) (X - (Nat.floor X : ℝ)) =
      (∫ t in (0 : ℝ)..X, f (Nat.floor t)) / X := by
  rw [(floorSequence_integrable_integral f X hX).2]
  unfold cutoffAverage
  rw [show (Nat.floor X : ℝ) + (X - (Nat.floor X : ℝ)) = X by ring]

/-- Exact agreement with the integral definition of the M006 remainder. -/
theorem averagedVarianceRemainder_eq_integral (X : ℝ) (hX : 0 ≤ X) :
    averagedVarianceRemainder X =
      (∫ t in (0 : ℝ)..X, canonicalVariance (Nat.floor t)) / X -
        varianceDensity * X / 2 := by
  unfold averagedVarianceRemainder
  rw [cutoffAverage_eq_integral canonicalVariance X hX]

/-- The energy remainder has the corresponding exact integral form. -/
theorem averagedEnergyRemainder_eq_integral (X : ℝ) (hX : 0 ≤ X) :
    averagedEnergyRemainder X =
      (∫ t in (0 : ℝ)..X, scaledGcdEnergy (Nat.floor t)) / X -
        varianceDensity * X / 2 := by
  unfold averagedEnergyRemainder
  rw [cutoffAverage_eq_integral scaledGcdEnergy X hX]


/-! ## Transfer of quarter-power oscillations -/

/-- A bounded harmonic correction cannot destroy two-sided quarter-power
oscillations. This is a conditional transfer, not an assertion that the
energy oscillations themselves have already been established. -/
theorem variance_quarterPower_oscillation_of_energy
    (h : ∃ c : ℝ, 0 < c ∧ ∀ X₀ : ℝ, 1 ≤ X₀ →
      ∃ Xp Xm : ℝ, X₀ ≤ Xp ∧ X₀ ≤ Xm ∧
        c * Xp ^ (1 / 4 : ℝ) ≤ averagedEnergyRemainder Xp ∧
        averagedEnergyRemainder Xm ≤ -c * Xm ^ (1 / 4 : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ X₀ : ℝ, 1 ≤ X₀ →
      ∃ Xp Xm : ℝ, X₀ ≤ Xp ∧ X₀ ≤ Xm ∧
        c * Xp ^ (1 / 4 : ℝ) ≤ averagedVarianceRemainder Xp ∧
        averagedVarianceRemainder Xm ≤ -c * Xm ^ (1 / 4 : ℝ) := by
  obtain ⟨c, hc, hosc⟩ := h
  refine ⟨c / 2, by positivity, ?_⟩
  intro X₀ hX₀
  let q : ℝ := 2 / c
  have hq : 0 ≤ q := by
    dsimp [q]
    positivity
  have hqmul : c / 2 * q = 1 := by
    dsimp [q]
    field_simp [hc.ne'] <;> ring
  let Y : ℝ := max X₀ (q ^ (4 : ℝ))
  have hY : X₀ ≤ Y := le_max_left _ _
  have hYq : q ^ (4 : ℝ) ≤ Y := le_max_right _ _
  obtain ⟨Xp, Xm, hp, hm, hplus, hminus⟩ :=
    hosc Y (hX₀.trans hY)
  have hp0 : 0 < Xp := lt_of_lt_of_le zero_lt_one (hX₀.trans (hY.trans hp))
  have hm0 : 0 < Xm := lt_of_lt_of_le zero_lt_one (hX₀.trans (hY.trans hm))
  have hscale : q ≤ Xp ^ (1 / 4 : ℝ) := by
    calc
      q = q ^ (1 : ℝ) := (Real.rpow_one q).symm
      _ = (q ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_mul hq]
        <;> norm_num
      _ ≤ Xp ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hq _) (hYq.trans hp) (by norm_num)
  have hbig : 1 ≤ c / 2 * Xp ^ (1 / 4 : ℝ) := by
    calc
      1 = c / 2 * q := hqmul.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)
  have hnonneg : 0 ≤ c / 2 * Xm ^ (1 / 4 : ℝ) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hm0.le _)
  have hcp := averagedRemainders_comparison Xp hp0
  have hcm := averagedRemainders_comparison Xm hm0
  refine ⟨Xp, Xm, hY.trans hp, hY.trans hm, ?_, ?_⟩
  · linarith only [hplus, hcp.2, hbig]
  · linarith only [hminus, hcm.1, hnonneg]


/-! ## Finite Riesz sums and Dirichlet coefficients -/

/-- The normalized energy vanishes at the zero cutoff. -/
theorem scaledGcdEnergy_zero : scaledGcdEnergy 0 = 0 := by
  have h := gcdEnergy_sub_density_sqrt_le 0
  have hzero : |moebiusGcdEnergy 0| ≤ 0 := by simpa using h
  have he : moebiusGcdEnergy 0 = 0 := le_antisymm
    (abs_le.mp hzero).2 (by simpa using (abs_le.mp hzero).1)
  unfold scaledGcdEnergy
  rw [he, zero_div]

/-- The coefficient indexed by b is the energy increment at cutoff b+1.
The zero-based index avoids a separate convention at denominator zero. -/
noncomputable def energyDirichletCoefficient (b : ℕ) : ℝ :=
  scaledGcdEnergy (b + 1) - scaledGcdEnergy b

/-- Finite summation by parts with the first Riesz weight. -/
theorem sum_cutoffIncrement_riesz (f : ℕ → ℝ) (N : ℕ) (X : ℝ) :
    (∑ b ∈ Finset.range N, (f (b + 1) - f b) * (X - ((b : ℝ) + 1))) =
      (∑ b ∈ Finset.range N, f b) + (X - (N : ℝ)) * f N - X * f 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ, Nat.cast_succ]
    rw [ih]
    ring

/-- The integrated energy is the finite first Riesz sum of its
Dirichlet coefficients, including the last partial unit cell. -/
theorem scaledEnergy_integral_eq_rieszSum (X : ℝ) (hX : 0 ≤ X) :
    (∫ t in (0 : ℝ)..X, scaledGcdEnergy (Nat.floor t)) =
      ∑ b ∈ Finset.range (Nat.floor X),
        energyDirichletCoefficient b * (X - ((b : ℝ) + 1)) := by
  rw [(floorSequence_integrable_integral scaledGcdEnergy X hX).2]
  symm
  unfold energyDirichletCoefficient
  rw [sum_cutoffIncrement_riesz, scaledGcdEnergy_zero]
  ring

/-- The normalized first Riesz sum, minus its main term, is exactly the
energy remainder used in the oscillation transfer theorem. -/
theorem averagedEnergyRemainder_eq_rieszSum (X : ℝ) (hX : 0 ≤ X) :
    averagedEnergyRemainder X =
      (∑ b ∈ Finset.range (Nat.floor X),
        energyDirichletCoefficient b * (X - ((b : ℝ) + 1))) / X -
          varianceDensity * X / 2 := by
  rw [averagedEnergyRemainder_eq_integral X hX,
    scaledEnergy_integral_eq_rieszSum X hX]


/-! ## Arithmetic description of the Dirichlet coefficients -/

/-- The triples newly admitted at the next cutoff are precisely the
triples whose common factor times the larger reduced modulus equals it. -/
theorem gcdEnergyTriples_sdiff_succ (b : ℕ) :
    gcdEnergyTriples (b + 1) \ gcdEnergyTriples b =
      (gcdEnergyTriples (b + 1)).filter
        (fun p => p.1 * max p.2.1 p.2.2 = b + 1) := by
  ext p
  rcases p with ⟨g, r, s⟩
  simp only [Finset.mem_sdiff, Finset.mem_filter, mem_gcdEnergyTriples_iff]
  constructor
  · rintro ⟨⟨hg, hr, hs, hc, hm⟩, hn⟩
    have hnot : ¬ g * max r s ≤ b := fun h => hn ⟨hg, hr, hs, hc, h⟩
    exact ⟨⟨hg, hr, hs, hc, hm⟩, by omega⟩
  · rintro ⟨⟨hg, hr, hs, hc, hm⟩, he⟩
    refine ⟨⟨hg, hr, hs, hc, hm⟩, ?_⟩
    intro h
    have hle := h.2.2.2.2
    omega

/-- An exact arithmetic formula for the coefficient at the positive
denominator b+1. The squarefree common-factor weight carries the
coprimality restrictions needed by the eventual Euler product. -/
theorem energyDirichletCoefficient_eq_boundary_sum (b : ℕ) :
    energyDirichletCoefficient b =
      (∑ p ∈ (gcdEnergyTriples (b + 1)).filter
        (fun p => p.1 * max p.2.1 p.2.2 = b + 1),
          ((moebiusReal p.2.1 * moebiusReal p.2.2) /
            ((p.2.1 : ℝ) * (p.2.2 : ℝ))) *
            coprimeSquarefreeWeight p.1 p.2.1 p.2.2) / 12 := by
  classical
  have hsubset : gcdEnergyTriples b ⊆ gcdEnergyTriples (b + 1) := by
    intro p hp
    rcases p with ⟨g, r, s⟩
    rw [mem_gcdEnergyTriples_iff] at hp ⊢
    obtain ⟨hg, hr, hs, hc, hm⟩ := hp
    exact ⟨hg, hr, hs, hc, hm.trans (Nat.le_succ b)⟩
  let w : ℕ × ℕ × ℕ → ℝ := fun p =>
    ((moebiusReal p.2.1 * moebiusReal p.2.2) /
      ((p.2.1 : ℝ) * (p.2.2 : ℝ))) *
      coprimeSquarefreeWeight p.1 p.2.1 p.2.2
  have hsum : (∑ p ∈ gcdEnergyTriples (b + 1) \ gcdEnergyTriples b, w p) +
      (∑ p ∈ gcdEnergyTriples b, w p) =
      ∑ p ∈ gcdEnergyTriples (b + 1), w p :=
    Finset.sum_sdiff hsubset
  unfold energyDirichletCoefficient scaledGcdEnergy
  rw [moebiusGcdEnergy_eq_squarefree_triple_sum (b + 1),
    moebiusGcdEnergy_eq_squarefree_triple_sum b]
  change (∑ p ∈ gcdEnergyTriples (b + 1), w p) / 12 -
      (∑ p ∈ gcdEnergyTriples b, w p) / 12 =
      (∑ p ∈ (gcdEnergyTriples (b + 1)).filter
        (fun p => p.1 * max p.2.1 p.2.2 = b + 1), w p) / 12
  rw [← gcdEnergyTriples_sdiff_succ b]
  linarith only [hsum]


/-! ## Absolute convergence of the common-factor expansion -/

/-- The unnormalized triple term after splitting the Dirichlet weight
between the common factor and the larger reduced modulus.
Indices outside the positive coprime domain are assigned zero. -/
noncomputable def energyDirichletTripleTerm (z : ℂ) (p : ℕ × ℕ × ℕ) : ℂ :=
  if 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.2.1.Coprime p.2.2 then
    ((moebiusReal p.2.1 * moebiusReal p.2.2 /
      ((p.2.1 : ℝ) * (p.2.2 : ℝ)) *
      coprimeSquarefreeWeight p.1 p.2.1 p.2.2 : ℝ) : ℂ) *
      (p.1 : ℂ) ^ (-z) * ((max p.2.1 p.2.2 : ℕ) : ℂ) ^ (-z)
  else 0

/-- On positive coprime triples the split weight is the original
Dirichlet weight at the exact boundary index. -/
theorem energyDirichletTripleTerm_eq_unsplit (z : ℂ) (g r s : ℕ)
    (hg : 0 < g) (hr : 0 < r) (hs : 0 < s) (hc : r.Coprime s) :
    energyDirichletTripleTerm z (g,r,s) =
      ((moebiusReal r * moebiusReal s / ((r : ℝ) * (s : ℝ)) *
        coprimeSquarefreeWeight g r s : ℝ) : ℂ) *
        ((g * max r s : ℕ) : ℂ) ^ (-z) := by
  unfold energyDirichletTripleTerm
  simp only [if_pos (show 0 < g ∧ 0 < r ∧ 0 < s ∧ r.Coprime s from
    ⟨hg, hr, hs, hc⟩)]
  rw [Nat.cast_mul]
  -- Use the positive-real branch of complex powers.
  simp only [← Complex.ofReal_natCast]
  rw [Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg g)
    (Nat.cast_nonneg (max r s))]
  ring

/-- The factor on reduced pairs has a separable p-series majorant.
This estimate uses only a positive real exponent, not Re z > 1. -/
theorem energyReducedPair_majorization (r s : ℕ) (hr : 0 < r) (hs : 0 < s)
    (σ : ℝ) (hσ : 0 < σ) :
    (1 / ((r : ℝ) * (s : ℝ))) * ((max r s : ℕ) : ℝ) ^ (-σ) ≤
      (r : ℝ) ^ (-(1 + σ / 2)) * (s : ℝ) ^ (-(1 + σ / 2)) := by
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hrm : (r : ℝ) ≤ ((max r s : ℕ) : ℝ) := by
    exact_mod_cast (le_max_left r s)
  have hsm : (s : ℝ) ≤ ((max r s : ℕ) : ℝ) := by
    exact_mod_cast (le_max_right r s)
  have hm : 0 < ((max r s : ℕ) : ℝ) := hrR.trans_le hrm
  have ha := Real.rpow_le_rpow_of_nonpos hrR hrm (show -(σ / 2) ≤ 0 by linarith)
  have hb := Real.rpow_le_rpow_of_nonpos hsR hsm (show -(σ / 2) ≤ 0 by linarith)
  have hprod :
      ((max r s : ℕ) : ℝ) ^ (-σ) ≤
        (r : ℝ) ^ (-(σ / 2)) * (s : ℝ) ^ (-(σ / 2)) := by
    rw [show -σ = -(σ / 2) + -(σ / 2) by ring, Real.rpow_add hm]
    exact mul_le_mul ha hb (Real.rpow_nonneg hm.le _) (Real.rpow_nonneg hrR.le _)
  calc
    _ ≤ (1 / ((r : ℝ) * (s : ℝ))) *
        ((r : ℝ) ^ (-(σ / 2)) * (s : ℝ) ^ (-(σ / 2))) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = _ := by
      rw [show -(1 + σ / 2) = -1 + -(σ / 2) by ring,
        Real.rpow_add hrR, Real.rpow_add hsR, Real.rpow_neg_one, Real.rpow_neg_one]
      ring

/-- A nonnegative summable majorant on the entire triple index type
in the initial half-plane Re z > 1. -/
noncomputable def energyTripleMajorant (σ : ℝ) (p : ℕ × ℕ × ℕ) : ℝ :=
  (p.1 : ℝ) ^ (-σ) *
    ((p.2.1 : ℝ) ^ (-(1 + σ / 2)) * (p.2.2 : ℝ) ^ (-(1 + σ / 2)))

theorem energyTripleMajorant_nonneg (σ : ℝ) (p : ℕ × ℕ × ℕ) :
    0 ≤ energyTripleMajorant σ p := by
  unfold energyTripleMajorant
  positivity

theorem energyTripleMajorant_summable (σ : ℝ) (hσ : 1 < σ) :
    Summable (energyTripleMajorant σ) := by
  have hg : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hr : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + σ / 2))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hpair := hr.mul_of_nonneg hr
    (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
  exact hg.mul_of_nonneg hpair
    (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (fun p => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p.1) _)
      (Real.rpow_nonneg (Nat.cast_nonneg p.2) _))

/-- The split Dirichlet triple term is absolutely dominated by the
separable majorant. Coprimality and the squarefree indicator are
retained in the term, but no cancellation is needed for convergence. -/
theorem energyDirichletTripleTerm_norm_le (z : ℂ) (hz : 1 < z.re)
    (p : ℕ × ℕ × ℕ) :
    ‖energyDirichletTripleTerm z p‖ ≤ energyTripleMajorant z.re p := by
  rcases p with ⟨g,r,s⟩
  unfold energyDirichletTripleTerm
  dsimp only
  split_ifs with h
  · obtain ⟨hg,hr,hs,hc⟩ := h
    have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
    have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
    have hm : 0 < max r s := hr.trans_le (le_max_left _ _)
    have hw : |coprimeSquarefreeWeight g r s| ≤ 1 := by
      rw [coprimeSquarefreeWeight_eq_indicator]
      split_ifs <;> norm_num
    have hμ : |moebiusReal r * moebiusReal s| ≤ 1 := by
      rw [abs_mul]
      calc
        _ ≤ 1 * 1 := mul_le_mul (moebiusReal_abs_le_one r)
          (moebiusReal_abs_le_one s) (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have hweight : |moebiusReal r * moebiusReal s / ((r : ℝ) * (s : ℝ)) *
        coprimeSquarefreeWeight g r s| ≤ 1 / ((r : ℝ) * (s : ℝ)) := by
      rw [abs_mul, abs_div, abs_of_pos (mul_pos hrR hsR)]
      calc
        _ ≤ (1 / ((r : ℝ) * (s : ℝ))) * 1 :=
          mul_le_mul (div_le_div_of_nonneg_right hμ (by positivity)) hw
            (abs_nonneg _) (by positivity)
        _ = _ := mul_one _
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast_cpow_of_pos hg, Complex.norm_natCast_cpow_of_pos hm,
      Complex.neg_re]
    unfold energyTripleMajorant
    dsimp only
    calc
      _ ≤ (1 / ((r : ℝ) * (s : ℝ))) * (g : ℝ) ^ (-z.re) *
          ((max r s : ℕ) : ℝ) ^ (-z.re) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by simpa only [abs_mul] using hweight)
            (by positivity)) (by positivity)
      _ = (g : ℝ) ^ (-z.re) *
          ((1 / ((r : ℝ) * (s : ℝ))) * ((max r s : ℕ) : ℝ) ^ (-z.re)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (energyReducedPair_majorization r s hr hs z.re (by linarith)) (by positivity)
  · simpa only [norm_zero] using energyTripleMajorant_nonneg z.re (g,r,s)

/-- Absolute convergence of the common-factor expansion in Re z > 1. -/
theorem energyDirichletTripleTerm_summable (z : ℂ) (hz : 1 < z.re) :
    Summable (energyDirichletTripleTerm z) :=
  Summable.of_norm_bounded (energyTripleMajorant_summable z.re hz)
    (energyDirichletTripleTerm_norm_le z hz)


/-! ## Regrouping the convergent expansion by the cutoff index -/

/-- The normalized Dirichlet series of the increments, indexed by b=n−1. -/
noncomputable def energyDirichletSeries (z : ℂ) : ℂ :=
  ∑' b : ℕ, (energyDirichletCoefficient b : ℂ) * ((b + 1 : ℕ) : ℂ) ^ (-z)

/-- The zero-based boundary index. Terms with a zero modulus vanish
by the definition of the triple term. -/
def energyBoundaryIndex (p : ℕ × ℕ × ℕ) : ℕ :=
  p.1 * max p.2.1 p.2.2 - 1

/-- On each boundary fibre, the nonzero terms lie in the finite cutoff
set. Regrouping the fibre gives exactly the weighted energy increment. -/
theorem energyDirichletTripleTerm_tsum_fiber (z : ℂ) (b : ℕ) :
    (∑' p : energyBoundaryIndex ⁻¹' ({b} : Set ℕ),
      energyDirichletTripleTerm z (p : ℕ × ℕ × ℕ)) =
      12 * ((energyDirichletCoefficient b : ℂ) *
        ((b + 1 : ℕ) : ℂ) ^ (-z)) := by
  classical
  let S := (gcdEnergyTriples (b + 1)).filter
    (fun p => p.1 * max p.2.1 p.2.2 = b + 1)
  have hmem (p : ℕ × ℕ × ℕ) (hp : p ∈ S) :
      0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧
        p.2.1.Coprime p.2.2 ∧ p.1 * max p.2.1 p.2.2 = b + 1 := by
    rcases p with ⟨g,r,s⟩
    have hh := Finset.mem_filter.mp hp
    have h := (mem_gcdEnergyTriples_iff (b + 1) g r s).mp hh.1
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hh.2⟩
  have hfinite :
      (∑' p : energyBoundaryIndex ⁻¹' ({b} : Set ℕ),
        energyDirichletTripleTerm z (p : ℕ × ℕ × ℕ)) =
        ∑ p ∈ S, energyDirichletTripleTerm z p := by
    rw [tsum_subtype]
    rw [tsum_eq_sum (s := S)]
    · apply Finset.sum_congr rfl
      intro p hp
      have hh := hmem p hp
      have hf : p ∈ energyBoundaryIndex ⁻¹' ({b} : Set ℕ) := by
        change energyBoundaryIndex p = b
        unfold energyBoundaryIndex
        omega
      exact Set.indicator_of_mem hf _
    · intro p hp
      by_cases hf : p ∈ energyBoundaryIndex ⁻¹' ({b} : Set ℕ)
      · rw [Set.indicator_of_mem hf]
        rcases p with ⟨g,r,s⟩
        by_cases h : 0 < g ∧ 0 < r ∧ 0 < s ∧ r.Coprime s
        · obtain ⟨hg,hr,hs,hc⟩ := h
          have hpos : 0 < g * max r s :=
            Nat.mul_pos hg (hr.trans_le (le_max_left _ _))
          change g * max r s - 1 = b at hf
          have he : g * max r s = b + 1 := by omega
          apply (hp ?_).elim
          apply Finset.mem_filter.mpr
          exact ⟨(mem_gcdEnergyTriples_iff (b + 1) g r s).mpr
            ⟨hg, hr, hs, hc, he.le⟩, he⟩
        · unfold energyDirichletTripleTerm
          exact if_neg h
      · exact Set.indicator_of_notMem hf _
  rw [hfinite]
  let w : ℕ × ℕ × ℕ → ℝ := fun p =>
    (moebiusReal p.2.1 * moebiusReal p.2.2 /
      ((p.2.1 : ℝ) * (p.2.2 : ℝ))) *
      coprimeSquarefreeWeight p.1 p.2.1 p.2.2
  have hcoef : energyDirichletCoefficient b = (∑ p ∈ S, w p) / 12 :=
    energyDirichletCoefficient_eq_boundary_sum b
  calc
    _ = ∑ p ∈ S, (w p : ℂ) * ((b + 1 : ℕ) : ℂ) ^ (-z) := by
      apply Finset.sum_congr rfl
      intro p hp
      rcases p with ⟨g,r,s⟩
      obtain ⟨hg,hr,hs,hc,he⟩ := hmem (g,r,s) hp
      rw [energyDirichletTripleTerm_eq_unsplit z g r s hg hr hs hc, he]
    _ = 12 * ((energyDirichletCoefficient b : ℂ) *
        ((b + 1 : ℕ) : ℂ) ^ (-z)) := by
      rw [← Finset.sum_mul, hcoef]
      push_cast
      ring

/-- Absolute convergence justifies grouping the triple expansion by its
finite boundary fibres. The factor 1/12 is the energy normalization. -/
theorem energyDirichletSeries_hasSum (z : ℂ) (hz : 1 < z.re) :
    HasSum (fun b : ℕ => (energyDirichletCoefficient b : ℂ) *
        ((b + 1 : ℕ) : ℂ) ^ (-z))
      ((1 / 12 : ℂ) * ∑' p : ℕ × ℕ × ℕ, energyDirichletTripleTerm z p) := by
  have h := (energyDirichletTripleTerm_summable z hz).hasSum.tsum_fiberwise
    energyBoundaryIndex
  have he : (fun b : ℕ => ∑' p : energyBoundaryIndex ⁻¹' ({b} : Set ℕ),
      energyDirichletTripleTerm z (p : ℕ × ℕ × ℕ)) =
      (fun b : ℕ => 12 * ((energyDirichletCoefficient b : ℂ) *
        ((b + 1 : ℕ) : ℂ) ^ (-z))) := by
    funext b
    exact energyDirichletTripleTerm_tsum_fiber z b
  rw [he] at h
  have hnorm := h.mul_left (1 / 12 : ℂ)
  have hcancel : (fun b : ℕ => (1 / 12 : ℂ) *
      (12 * ((energyDirichletCoefficient b : ℂ) *
        ((b + 1 : ℕ) : ℂ) ^ (-z)))) =
      (fun b : ℕ => (energyDirichletCoefficient b : ℂ) *
        ((b + 1 : ℕ) : ℂ) ^ (-z)) := by
    funext b
    ring
  rw [hcancel] at hnorm
  exact hnorm

theorem energyDirichletSeries_summable (z : ℂ) (hz : 1 < z.re) :
    Summable (fun b : ℕ => (energyDirichletCoefficient b : ℂ) *
        ((b + 1 : ℕ) : ℂ) ^ (-z)) :=
  (energyDirichletSeries_hasSum z hz).summable

theorem energyDirichletSeries_eq_triple_tsum (z : ℂ) (hz : 1 < z.re) :
    energyDirichletSeries z =
      (1 / 12 : ℂ) * ∑' p : ℕ × ℕ × ℕ, energyDirichletTripleTerm z p :=
  (energyDirichletSeries_hasSum z hz).tsum_eq

/-- Fubini in the initial half-plane, with the reduced pair as outer
index and the common factor as inner index. -/
theorem energyDirichletSeries_eq_pair_tsum (z : ℂ) (hz : 1 < z.re) :
    energyDirichletSeries z =
      (1 / 12 : ℂ) * ∑' p : ℕ × ℕ, ∑' g : ℕ,
        energyDirichletTripleTerm z (g, p) := by
  rw [energyDirichletSeries_eq_triple_tsum z hz]
  congr 1
  calc
    (∑' p : ℕ × ℕ × ℕ, energyDirichletTripleTerm z p) =
        ∑' p : (ℕ × ℕ) × ℕ, energyDirichletTripleTerm z p.swap :=
      ((Equiv.prodComm (ℕ × ℕ) ℕ).tsum_eq (energyDirichletTripleTerm z)).symm
    _ = _ := (energyDirichletTripleTerm_summable z hz).prod_symm.tsum_prod


/-! ## Euler product for the squarefree common factor -/

/-- The squarefree common-factor weight is multiplicative in its first
argument. The two fixed reduced moduli are arbitrary. -/
theorem coprimeSquarefreeWeight_mul (r s m n : ℕ) (h : m.Coprime n) :
    coprimeSquarefreeWeight (m*n) r s =
      coprimeSquarefreeWeight m r s * coprimeSquarefreeWeight n r s := by
  classical
  simp only [coprimeSquarefreeWeight_eq_indicator, Nat.coprime_mul_iff_left,
    Nat.squarefree_mul h]
  by_cases hm : m.Coprime r ∧ m.Coprime s ∧ Squarefree m
  · by_cases hn : n.Coprime r ∧ n.Coprime s ∧ Squarefree n
    · have hmn : (m.Coprime r ∧ n.Coprime r) ∧
          (m.Coprime s ∧ n.Coprime s) ∧ (Squarefree m ∧ Squarefree n) := by
        tauto
      simp only [if_pos hm, if_pos hn, if_pos hmn, mul_one]
    · have hmn : ¬ ((m.Coprime r ∧ n.Coprime r) ∧
          (m.Coprime s ∧ n.Coprime s) ∧ (Squarefree m ∧ Squarefree n)) := by
        tauto
      simp only [if_pos hm, if_neg hn, if_neg hmn, mul_zero]
  · have hmn : ¬ ((m.Coprime r ∧ n.Coprime r) ∧
        (m.Coprime s ∧ n.Coprime s) ∧ (Squarefree m ∧ Squarefree n)) := by
      tauto
    simp only [if_neg hm, if_neg hmn, zero_mul]

/-- The inner Dirichlet term before summing over the common factor. -/
noncomputable def commonFactorDirichletTerm (z : ℂ) (r s g : ℕ) : ℂ :=
  (coprimeSquarefreeWeight g r s : ℂ) * (g : ℂ) ^ (-z)

theorem commonFactorDirichletTerm_zero (z : ℂ) (r s : ℕ) :
    commonFactorDirichletTerm z r s 0 = 0 := by
  unfold commonFactorDirichletTerm
  rw [coprimeSquarefreeWeight_eq_indicator]
  simp

theorem commonFactorDirichletTerm_one (z : ℂ) (r s : ℕ) :
    commonFactorDirichletTerm z r s 1 = 1 := by
  unfold commonFactorDirichletTerm
  rw [coprimeSquarefreeWeight_eq_indicator]
  simp

theorem commonFactorDirichletTerm_mul (z : ℂ) (r s m n : ℕ)
    (h : m.Coprime n) :
    commonFactorDirichletTerm z r s (m*n) =
      commonFactorDirichletTerm z r s m * commonFactorDirichletTerm z r s n := by
  unfold commonFactorDirichletTerm
  rw [coprimeSquarefreeWeight_mul r s m n h, Complex.ofReal_mul, Nat.cast_mul]
  simp only [← Complex.ofReal_natCast]
  rw [Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring

/-- Norm summability of the inner Dirichlet term, uniformly in the
choice of the two fixed moduli for a fixed complex exponent. -/
theorem commonFactorDirichletTerm_norm_summable (z : ℂ) (hz : 1 < z.re)
    (r s : ℕ) : Summable (fun g : ℕ => ‖commonFactorDirichletTerm z r s g‖) := by
  have hmaj : Summable (fun g : ℕ => (g : ℝ) ^ (-z.re)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  apply hmaj.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro g
  by_cases hg : 0 < g
  · unfold commonFactorDirichletTerm
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast_cpow_of_pos hg, Complex.neg_re]
    have hw : |coprimeSquarefreeWeight g r s| ≤ 1 := by
      rw [coprimeSquarefreeWeight_eq_indicator]
      split_ifs <;> norm_num
    exact mul_le_of_le_one_left (by positivity) hw
  · have he : g = 0 := by omega
    subst g
    rw [commonFactorDirichletTerm_zero, norm_zero]
    positivity

/-- Higher prime powers do not contribute to the squarefree series. -/
theorem commonFactorDirichletTerm_prime_pow_eq_zero (z : ℂ) (r s p k : ℕ)
    (hp : p.Prime) (hk : 2 ≤ k) :
    commonFactorDirichletTerm z r s (p^k) = 0 := by
  have hsq : ¬ Squarefree (p^k) := by
    rw [Nat.squarefree_pow_iff hp.ne_one (by omega : k ≠ 0)]
    exact fun h => by omega
  unfold commonFactorDirichletTerm
  rw [coprimeSquarefreeWeight_eq_indicator,
    if_neg (fun h => hsq h.2.2)]
  simp

/-- The local factor is exactly 1+p^(-z) for an admissible prime and
1 for an excluded prime. -/
theorem commonFactorDirichletTerm_local_sum (z : ℂ) (r s p : ℕ)
    (hp : p.Prime) :
    (∑' k : ℕ, commonFactorDirichletTerm z r s (p^k)) =
      if p.Coprime r ∧ p.Coprime s then 1 + (p : ℂ)^(-z) else 1 := by
  classical
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · have h01 : (0 : ℕ) ∉ ({1} : Finset ℕ) := by simp
    rw [Finset.sum_insert h01, Finset.sum_singleton, pow_zero, pow_one,
      commonFactorDirichletTerm_one]
    unfold commonFactorDirichletTerm
    rw [coprimeSquarefreeWeight_eq_indicator]
    by_cases h : p.Coprime r ∧ p.Coprime s
    · rw [if_pos h, if_pos ⟨h.1, h.2, hp.squarefree⟩]
      simp
    · rw [if_neg h, if_neg (fun hh => h ⟨hh.1, hh.2.1⟩)]
      simp
  · intro k hk
    have hk' : 2 ≤ k := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      omega
    exact commonFactorDirichletTerm_prime_pow_eq_zero z r s p k hp hk'

/-- The inner common-factor series has the squarefree Euler product
with the primes of the reduced moduli excluded. -/
theorem commonFactorDirichletSeries_hasProd (z : ℂ) (hz : 1 < z.re)
    (r s : ℕ) :
    HasProd (fun p : Nat.Primes =>
      if (p : ℕ).Coprime r ∧ (p : ℕ).Coprime s then
        1 + (p : ℂ)^(-z) else 1)
      (∑' g : ℕ, commonFactorDirichletTerm z r s g) := by
  have h := EulerProduct.eulerProduct_hasProd
    (commonFactorDirichletTerm_one z r s)
    (fun {m n} h => commonFactorDirichletTerm_mul z r s m n h)
    (commonFactorDirichletTerm_norm_summable z hz r s)
    (commonFactorDirichletTerm_zero z r s)
  have he : (fun p : Nat.Primes => ∑' k : ℕ,
      commonFactorDirichletTerm z r s ((p : ℕ)^k)) =
      (fun p : Nat.Primes =>
        if (p : ℕ).Coprime r ∧ (p : ℕ).Coprime s then
          1 + (p : ℂ)^(-z) else 1) := by
    funext p
    exact commonFactorDirichletTerm_local_sum z r s p p.prop
  rw [he] at h
  exact h


/-! ## The zeta quotient and finite excluded-prime correction -/

/-- Each prime power weight has modulus strictly below one on the
positive half-plane. In particular all finite correction factors
1+p^(-z) are nonzero there. -/
theorem prime_neg_cpow_norm_lt_one (z : ℂ) (hz : 0 < z.re)
    (p : ℕ) (hp : p.Prime) : ‖(p : ℂ)^(-z)‖ < 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

theorem prime_one_add_neg_cpow_ne_zero (z : ℂ) (hz : 0 < z.re)
    (p : ℕ) (hp : p.Prime) : 1 + (p : ℂ)^(-z) ≠ 0 := by
  intro h
  have he : (p : ℂ)^(-z) = -1 := by linear_combination h
  have hn := prime_neg_cpow_norm_lt_one z hz p hp
  rw [he, norm_neg, norm_one] at hn
  exact (lt_irrefl _ hn)

/-- The unrestricted squarefree Euler product is the quotient of the
two ordinary zeta Euler products in their common convergence domain. -/
theorem squarefree_zeta_quotient_hasProd (z : ℂ) (hz : 1 < z.re) :
    HasProd (fun p : Nat.Primes => 1 + (p : ℂ)^(-z))
      (riemannZeta z / riemannZeta (2*z)) := by
  have htwo : 1 < (2*z).re := by
    rw [show (2 : ℂ)*z = z+z by ring, Complex.add_re]
    linarith
  have h := (riemannZeta_eulerProduct_hasProd hz).div₀
    (riemannZeta_eulerProduct_hasProd htwo)
    (riemannZeta_ne_zero_of_one_lt_re htwo)
  have he : (fun p : Nat.Primes =>
      (1 - (p : ℂ)^(-z))⁻¹ / (1 - (p : ℂ)^(-(2*z)))⁻¹) =
      (fun p : Nat.Primes => 1 + (p : ℂ)^(-z)) := by
    funext p
    have hp : (p : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
    have hn := prime_neg_cpow_norm_lt_one z (by linarith) p p.prop
    have hminus : 1 - (p : ℂ)^(-z) ≠ 0 := by
      intro hh
      have hh' : (p : ℂ)^(-z) = 1 := by linear_combination -hh
      rw [hh', norm_one] at hn
      exact lt_irrefl _ hn
    have hplus := prime_one_add_neg_cpow_ne_zero z (by linarith) p p.prop
    rw [show -(2*z) = -z + -z by ring, Complex.cpow_add _ _ hp]
    have hprod : 1 - (p : ℂ)^(-z) * (p : ℂ)^(-z) ≠ 0 := by
      rw [show 1 - (p : ℂ)^(-z) * (p : ℂ)^(-z) =
        (1 - (p : ℂ)^(-z)) * (1 + (p : ℂ)^(-z)) by ring]
      exact mul_ne_zero hminus hplus
    field_simp [hminus, hprod] <;> ring
  rw [he] at h
  exact h

/-- Finite prime support of the product of the two reduced moduli.
Using prime subtypes lets the finite correction share exactly the
index type of the unrestricted Euler product. -/
def energyExcludedPrimes (r s : ℕ) : Finset Nat.Primes :=
  (r*s).primeFactors.attach.map
    (show (↥(r*s).primeFactors) ↪ Nat.Primes from
      ⟨fun p => ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩,
        fun a b h => Subtype.ext (congrArg (fun p : Nat.Primes => p.val) h)⟩)

theorem mem_energyExcludedPrimes_iff (r s : ℕ) (p : Nat.Primes)
    (hr : 0 < r) (hs : 0 < s) :
    p ∈ energyExcludedPrimes r s ↔ (p : ℕ) ∣ r*s := by
  classical
  unfold energyExcludedPrimes
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := Finset.mem_map.mp h
    have he' : a.val = (p : ℕ) := congrArg (fun q : Nat.Primes => q.val) he
    rw [← he']
    exact Nat.dvd_of_mem_primeFactors a.property
  · intro h
    have hm : (p : ℕ) ∈ (r*s).primeFactors :=
      p.prop.mem_primeFactors h (Nat.mul_ne_zero hr.ne' hs.ne')
    apply Finset.mem_map.mpr
    refine ⟨⟨p.val, hm⟩, Finset.mem_attach _ _, ?_⟩
    exact Subtype.ext rfl

theorem not_mem_energyExcludedPrimes_iff (r s : ℕ) (p : Nat.Primes)
    (hr : 0 < r) (hs : 0 < s) :
    p ∉ energyExcludedPrimes r s ↔ (p : ℕ).Coprime r ∧ (p : ℕ).Coprime s := by
  rw [mem_energyExcludedPrimes_iff r s p hr hs, p.prop.dvd_mul,
    not_or, p.prop.coprime_iff_not_dvd, p.prop.coprime_iff_not_dvd]

/-- The finite excluded-prime product has no zero on Re z > 0. -/
noncomputable def energyExcludedPrimeProduct (z : ℂ) (r s : ℕ) : ℂ :=
  ∏ p ∈ energyExcludedPrimes r s, (1 + (p : ℂ)^(-z))

theorem energyExcludedPrimeProduct_ne_zero (z : ℂ) (hz : 0 < z.re)
    (r s : ℕ) : energyExcludedPrimeProduct z r s ≠ 0 := by
  unfold energyExcludedPrimeProduct
  exact Finset.prod_ne_zero_iff.mpr (fun p _ =>
    prime_one_add_neg_cpow_ne_zero z hz p p.prop)

set_option maxHeartbeats 800000 in
/-- The restricted squarefree Dirichlet series equals the global zeta
quotient divided by the finite product at the excluded primes. -/
theorem commonFactorDirichletSeries_eq_zeta_quotient (z : ℂ) (hz : 1 < z.re)
    (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    (∑' g : ℕ, commonFactorDirichletTerm z r s g) =
      (riemannZeta z / riemannZeta (2*z)) / energyExcludedPrimeProduct z r s := by
  classical
  let S := energyExcludedPrimes r s
  have hglobal := squarefree_zeta_quotient_hasProd z hz
  have hlocal := commonFactorDirichletSeries_hasProd z hz r s
  let f : Nat.Primes → ℂ := fun p => 1 + (p : ℂ)^(-z)
  have hfinite : HasProd ((S : Set Nat.Primes).mulIndicator f)
      (∏ p ∈ S, f p) :=
    hasProd_subtype_iff_mulIndicator.mp (S.hasProd f)
  have hmul := hfinite.mul hlocal
  have he : (fun p : Nat.Primes => (S : Set Nat.Primes).mulIndicator f p *
      (if (p : ℕ).Coprime r ∧ (p : ℕ).Coprime s then f p else 1)) = f := by
    funext p
    by_cases hp : p ∈ S
    · have hnot : ¬ ((p : ℕ).Coprime r ∧ (p : ℕ).Coprime s) :=
        fun h => ((not_mem_energyExcludedPrimes_iff r s p hr hs).mpr h) hp
      rw [Set.mulIndicator_of_mem (show p ∈ (S : Set Nat.Primes) from hp),
        if_neg hnot, mul_one]
    · have hcop := (not_mem_energyExcludedPrimes_iff r s p hr hs).mp hp
      rw [Set.mulIndicator_of_notMem (show p ∉ (S : Set Nat.Primes) from hp),
        if_pos hcop, one_mul]
  have hmerged : HasProd f ((∏ p ∈ S, f p) *
      (∑' g : ℕ, commonFactorDirichletTerm z r s g)) := by
    change HasProd (fun p : Nat.Primes => (S : Set Nat.Primes).mulIndicator f p *
      (if (p : ℕ).Coprime r ∧ (p : ℕ).Coprime s then f p else 1))
      ((∏ p ∈ S, f p) * (∑' g : ℕ, commonFactorDirichletTerm z r s g)) at hmul
    rw [he] at hmul
    exact hmul
  have hglobal' : HasProd f (riemannZeta z / riemannZeta (2*z)) := hglobal
  have hsplit := hmerged.unique hglobal'
  apply (eq_div_iff (energyExcludedPrimeProduct_ne_zero z (by linarith) r s)).2
  calc
    _ = (∏ p ∈ S, f p) * (∑' g : ℕ, commonFactorDirichletTerm z r s g) := by
      change _ * (∏ p ∈ S, f p) = _
      exact mul_comm _ _
    _ = _ := hsplit



/-! ## Factorization of the energy Dirichlet series -/

/-- The reduced-pair weight before the finite excluded-prime correction. -/
noncomputable def energyReducedPairTerm (z : ℂ) (p : ℕ × ℕ) : ℂ :=
  if 0 < p.1 ∧ 0 < p.2 ∧ p.1.Coprime p.2 then
    ((moebiusReal p.1 * moebiusReal p.2 / ((p.1 : ℝ) * (p.2 : ℝ)) : ℝ) : ℂ) *
      ((max p.1 p.2 : ℕ) : ℂ)^(-z)
  else 0

/-- Separate the reduced-pair term from the common-factor term, including
the zero-index and noncoprime cases. -/
theorem energyDirichletTripleTerm_eq_pair_mul_common (z : ℂ)
    (g : ℕ) (p : ℕ × ℕ) :
    energyDirichletTripleTerm z (g,p) =
      energyReducedPairTerm z p * commonFactorDirichletTerm z p.1 p.2 g := by
  rcases p with ⟨r,s⟩
  by_cases hp : 0 < r ∧ 0 < s ∧ r.Coprime s
  · by_cases hg : 0 < g
    · have h : 0 < g ∧ 0 < r ∧ 0 < s ∧ r.Coprime s := ⟨hg,hp⟩
      unfold energyDirichletTripleTerm energyReducedPairTerm commonFactorDirichletTerm
      dsimp only
      rw [if_pos h, if_pos hp, Complex.ofReal_mul]
      ring
    · have he : g = 0 := by omega
      subst g
      rw [commonFactorDirichletTerm_zero, mul_zero]
      unfold energyDirichletTripleTerm
      simp
  · have h : ¬ (0 < g ∧ 0 < r ∧ 0 < s ∧ r.Coprime s) := fun h => hp h.2
    unfold energyDirichletTripleTerm energyReducedPairTerm
    dsimp only
    rw [if_neg h, if_neg hp, zero_mul]

/-- The arithmetic factor is given by the corrected reduced-pair series.
Its definition is independent of the zeta quotient. -/
noncomputable def energyArithmeticFactorTerm (z : ℂ) (p : ℕ × ℕ) : ℂ :=
  energyReducedPairTerm z p / energyExcludedPrimeProduct z p.1 p.2

noncomputable def energyArithmeticFactor (z : ℂ) : ℂ :=
  (1 / 12 : ℂ) * ∑' p : ℕ × ℕ, energyArithmeticFactorTerm z p

/-- Evaluate each inner sum using the restricted squarefree Euler product. -/
theorem energyDirichletTripleTerm_inner_eq (z : ℂ) (hz : 1 < z.re)
    (p : ℕ × ℕ) :
    (∑' g : ℕ, energyDirichletTripleTerm z (g,p)) =
      (riemannZeta z / riemannZeta (2*z)) * energyArithmeticFactorTerm z p := by
  rcases p with ⟨r,s⟩
  calc
    _ = ∑' g : ℕ, energyReducedPairTerm z (r,s) * commonFactorDirichletTerm z r s g :=
      tsum_congr (fun g => energyDirichletTripleTerm_eq_pair_mul_common z g (r,s))
    _ = energyReducedPairTerm z (r,s) *
        (∑' g : ℕ, commonFactorDirichletTerm z r s g) := tsum_mul_left
    _ = _ := by
      by_cases hp : 0 < r ∧ 0 < s ∧ r.Coprime s
      · rw [commonFactorDirichletSeries_eq_zeta_quotient z hz r s hp.1 hp.2.1]
        unfold energyArithmeticFactorTerm
        simp only [div_eq_mul_inv]
        ring
      · have he : energyReducedPairTerm z (r,s) = 0 := by
          unfold energyReducedPairTerm
          exact if_neg hp
        unfold energyArithmeticFactorTerm
        rw [he, zero_mul, zero_div, mul_zero]

/-- Summability of the corrected reduced-pair series in the initial
half-plane. The zeta quotient is nonzero here. -/
theorem energyArithmeticFactorTerm_summable (z : ℂ) (hz : 1 < z.re) :
    Summable (energyArithmeticFactorTerm z) := by
  have ht := (energyDirichletTripleTerm_summable z hz).prod_symm.prod
  have hinner : Summable (fun p : ℕ × ℕ => ∑' g : ℕ,
      energyDirichletTripleTerm z (g,p)) := ht
  have he : (fun p : ℕ × ℕ => ∑' g : ℕ, energyDirichletTripleTerm z (g,p)) =
      (fun p : ℕ × ℕ => (riemannZeta z / riemannZeta (2*z)) *
        energyArithmeticFactorTerm z p) :=
    funext (energyDirichletTripleTerm_inner_eq z hz)
  rw [he] at hinner
  have htwo : 1 < (2*z).re := by
    rw [show (2 : ℂ)*z = z+z by ring, Complex.add_re]
    linarith
  have hq : riemannZeta z / riemannZeta (2*z) ≠ 0 :=
    div_ne_zero (riemannZeta_ne_zero_of_one_lt_re hz)
      (riemannZeta_ne_zero_of_one_lt_re htwo)
  have hc := hinner.mul_left (riemannZeta z / riemannZeta (2*z))⁻¹
  have he' : (fun p : ℕ × ℕ => (riemannZeta z / riemannZeta (2*z))⁻¹ *
      ((riemannZeta z / riemannZeta (2*z)) * energyArithmeticFactorTerm z p)) =
      energyArithmeticFactorTerm z := by
    funext p
    rw [← mul_assoc, inv_mul_cancel₀ hq, one_mul]
  rw [he'] at hc
  exact hc

/-- The energy Dirichlet series factors as the quotient of two zeta
functions times the explicit arithmetic factor on Re z > 1. -/
theorem energyDirichletSeries_eq_zeta_mul_arithmeticFactor (z : ℂ)
    (hz : 1 < z.re) :
    energyDirichletSeries z =
      (riemannZeta z / riemannZeta (2*z)) * energyArithmeticFactor z := by
  rw [energyDirichletSeries_eq_pair_tsum z hz]
  calc
    _ = (1 / 12 : ℂ) * ∑' p : ℕ × ℕ,
        (riemannZeta z / riemannZeta (2*z)) * energyArithmeticFactorTerm z p := by
      congr 1
      exact tsum_congr (energyDirichletTripleTerm_inner_eq z hz)
    _ = _ := by
      rw [tsum_mul_left]
      unfold energyArithmeticFactor
      ring


/-! ## Uniform bounds for the finite arithmetic correction -/

/-- Uniform bound for the inverse of a local Euler factor on a closed
right half-plane separated from the imaginary axis. -/
theorem primeCorrection_inv_norm_le (δ : ℝ) (hδ : 0 < δ)
    (z : ℂ) (hz : δ ≤ z.re) (p : ℕ) (hp : p.Prime) :
    ‖(1 + (p : ℂ)^(-z))⁻¹‖ ≤ (1 - (2 : ℝ)^(-δ))⁻¹ := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hnorm : ‖(p : ℂ)^(-z)‖ ≤ (2 : ℝ)^(-δ) := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
    calc
      _ ≤ (p : ℝ)^(-δ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by norm_num) hpR (by linarith)
  have hbase : 0 < 1 - (2 : ℝ)^(-δ) := by
    have := Real.rpow_lt_one_of_one_lt_of_neg (x := (2 : ℝ))
      (by norm_num) (show -δ < 0 by linarith)
    linarith
  have htriangle := norm_sub_norm_le (1 : ℂ) (-(p : ℂ)^(-z))
  rw [norm_one, norm_neg, sub_neg_eq_add] at htriangle
  have hle : 1 - (2 : ℝ)^(-δ) ≤ ‖1 + (p : ℂ)^(-z)‖ := by linarith
  rw [norm_inv]
  exact (inv_le_inv₀ (hbase.trans_le hle) hbase).2 hle

/-- The uniform local bound is at least one, so small-prime products
can be enlarged to a fixed finite set. -/
theorem primeCorrection_bound_one_le (δ : ℝ) (hδ : 0 < δ) :
    1 ≤ (1 - (2 : ℝ)^(-δ))⁻¹ := by
  have hlt : (2 : ℝ)^(-δ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hpos : 0 < 1 - (2 : ℝ)^(-δ) := by linarith
  have hle : 1 - (2 : ℝ)^(-δ) ≤ 1 := by
    have := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-δ)
    linarith
  simpa only [inv_one] using (inv_le_inv₀ (by norm_num : (0 : ℝ) < 1) hpos).2 hle

/-- Rewrite the correction on the ordinary finite prime-factor support. -/
theorem energyExcludedPrimeProduct_eq_nat_prod (z : ℂ) (r s : ℕ) :
    energyExcludedPrimeProduct z r s =
      ∏ p ∈ (r*s).primeFactors, (1 + (p : ℂ)^(-z)) := by
  classical
  unfold energyExcludedPrimeProduct energyExcludedPrimes
  rw [Finset.prod_map]
  exact Finset.prod_attach _ (fun p : ℕ => 1 + (p : ℂ)^(-z))

/-- The inverse finite correction is subpolynomial in the product of
the reduced moduli, uniformly on every closed positive half-plane.
No distributional estimates for primes are needed. -/
theorem energyExcludedPrimeProduct_inv_subpolynomial
    (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℂ) (r s : ℕ),
      δ ≤ z.re → 0 < r → 0 < s →
        ‖(energyExcludedPrimeProduct z r s)⁻¹‖ ≤ C * ((r*s : ℕ) : ℝ)^ε := by
  classical
  let K : ℝ := (1 - (2 : ℝ)^(-δ))⁻¹
  have hK : 1 ≤ K := primeCorrection_bound_one_le δ hδ
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (K^ε⁻¹)
  refine ⟨K^N, pow_pos (by linarith : 0 < K) N, ?_⟩
  intro z r s hz hr hs
  let S := (r*s).primeFactors
  let a : ℕ → ℝ := fun p => if p < N then K else 1
  have ha0 (p : ℕ) : 0 ≤ a p := by
    unfold a
    split_ifs <;> positivity
  have hlocal (p : ℕ) (hp : p ∈ S) :
      ‖(1 + (p : ℂ)^(-z))⁻¹‖ ≤ a p * (p : ℝ)^ε := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hbound : ‖(1 + (p : ℂ)^(-z))⁻¹‖ ≤ K :=
      primeCorrection_inv_norm_le δ hδ z hz p hprime
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.one_le
    have hpow : 1 ≤ (p : ℝ)^ε := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hp1 hε.le
    by_cases h : p < N
    · rw [show a p = K from if_pos h]
      exact hbound.trans (by nlinarith)
    · rw [show a p = 1 from if_neg h, one_mul]
      have hNp : (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.le_of_not_gt h)
      have hlarge : K ≤ (p : ℝ)^ε :=
        (Real.rpow_inv_le_iff_of_pos hK0 (Nat.cast_nonneg p) hε).mp
          (hN.le.trans hNp)
      exact hbound.trans hlarge
  have hsmall : (∏ p ∈ S, a p) ≤ K^N := by
    have hsub : S.filter (fun p => p < N) ⊆ Finset.range N := by
      intro p hp
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    have h := Finset.prod_le_prod_of_subset_of_one_le₀ hsub
      (fun p _ => hK0) (fun p _ _ => hK)
    change (∏ p ∈ S.filter (fun p => p < N), K) ≤
      (∏ p ∈ Finset.range N, K) at h
    simp only [Finset.prod_const, Finset.card_range] at h
    calc
      _ = ∏ p ∈ S.filter (fun p => p < N), K := by
        unfold a
        exact (Finset.prod_filter (s := S) (fun p => p < N) (fun _ => K)).symm
      _ ≤ _ := by simpa only [Finset.prod_const] using h
  have hprimeprod : (∏ p ∈ S, (p : ℝ)) ≤ ((r*s : ℕ) : ℝ) := by
    have hnat : (∏ p ∈ S, p) ≤ r*s :=
      Nat.le_of_dvd (Nat.mul_pos hr hs) (Nat.prod_primeFactors_dvd (r*s))
    rw [← Nat.cast_prod]
    exact_mod_cast hnat
  have hpowprod : (∏ p ∈ S, (p : ℝ)^ε) ≤ ((r*s : ℕ) : ℝ)^ε := by
    rw [Real.finsetProd_rpow S (fun p : ℕ => (p : ℝ))
      (fun p _ => Nat.cast_nonneg p) ε]
    exact Real.rpow_le_rpow (by positivity) hprimeprod hε.le
  calc
    ‖(energyExcludedPrimeProduct z r s)⁻¹‖ =
        ∏ p ∈ S, ‖(1 + (p : ℂ)^(-z))⁻¹‖ := by
      rw [energyExcludedPrimeProduct_eq_nat_prod, ← Finset.prod_inv_distrib, norm_prod]
    _ ≤ ∏ p ∈ S, a p * (p : ℝ)^ε :=
      Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) hlocal
    _ = (∏ p ∈ S, a p) * (∏ p ∈ S, (p : ℝ)^ε) := Finset.prod_mul_distrib
    _ ≤ K^N * ((r*s : ℕ) : ℝ)^ε :=
      mul_le_mul hsmall hpowprod (by positivity) (by positivity)


/-! ## Absolute and uniform convergence on positive half-planes -/

/-- The uncorrected reduced-pair term has a uniform separable
majorant on Re z ≥ δ > 0. -/
theorem energyReducedPairTerm_norm_le (δ : ℝ) (hδ : 0 < δ)
    (z : ℂ) (hz : δ ≤ z.re) (r s : ℕ)
    (hr : 0 < r) (hs : 0 < s) :
    ‖energyReducedPairTerm z (r,s)‖ ≤
      (r : ℝ)^(-(1 + δ / 2)) * (s : ℝ)^(-(1 + δ / 2)) := by
  unfold energyReducedPairTerm
  dsimp only
  split_ifs with h
  · have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
    have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
    have hm : 0 < max r s := hr.trans_le (le_max_left _ _)
    have hm1 : (1 : ℝ) ≤ ((max r s : ℕ) : ℝ) := by exact_mod_cast hm
    have hμ : |moebiusReal r * moebiusReal s| ≤ 1 := by
      rw [abs_mul]
      calc
        _ ≤ 1 * 1 := mul_le_mul (moebiusReal_abs_le_one r)
          (moebiusReal_abs_le_one s) (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have hw : |moebiusReal r * moebiusReal s / ((r : ℝ) * (s : ℝ))| ≤
        1 / ((r : ℝ) * (s : ℝ)) := by
      rw [abs_div, abs_of_pos (mul_pos hrR hsR)]
      exact div_le_div_of_nonneg_right hμ (by positivity)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast_cpow_of_pos hm, Complex.neg_re]
    calc
      _ ≤ (1 / ((r : ℝ) * (s : ℝ))) * ((max r s : ℕ) : ℝ)^(-δ) :=
        mul_le_mul hw (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith))
          (by positivity) (by positivity)
      _ ≤ _ := energyReducedPair_majorization r s hr hs δ hδ
  · rw [norm_zero]
    positivity

/-- A summable majorant for the corrected pair terms, independent of z
on the entire half-plane Re z ≥ δ. -/
noncomputable def energyArithmeticMajorant (δ C : ℝ) (p : ℕ × ℕ) : ℝ :=
  C * ((p.1 : ℝ)^(-(1 + δ / 4)) * (p.2 : ℝ)^(-(1 + δ / 4)))

theorem energyArithmeticMajorant_summable (δ C : ℝ) (hδ : 0 < δ) :
    Summable (energyArithmeticMajorant δ C) := by
  have h : Summable (fun n : ℕ => (n : ℝ)^(-(1 + δ / 4))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  exact (h.mul_of_nonneg h (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)).mul_left C

theorem energyArithmeticFactorTerm_uniform_majorant (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℂ) (p : ℕ × ℕ), δ ≤ z.re →
      ‖energyArithmeticFactorTerm z p‖ ≤ energyArithmeticMajorant δ C p := by
  obtain ⟨C,hC,hcorr⟩ :=
    energyExcludedPrimeProduct_inv_subpolynomial δ (δ / 4) hδ (by linarith)
  refine ⟨C,hC,?_⟩
  intro z p hz
  rcases p with ⟨r,s⟩
  by_cases hp : 0 < r ∧ 0 < s ∧ r.Coprime s
  · have hr := hp.1
    have hs := hp.2.1
    have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
    have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
    have hc := hcorr z r s hz hr hs
    rw [Nat.cast_mul, Real.mul_rpow hrR.le hsR.le] at hc
    unfold energyArithmeticFactorTerm energyArithmeticMajorant
    dsimp only
    rw [div_eq_mul_inv, norm_mul]
    calc
      _ ≤ ((r : ℝ)^(-(1 + δ / 2)) * (s : ℝ)^(-(1 + δ / 2))) *
          (C * ((r : ℝ)^(δ / 4) * (s : ℝ)^(δ / 4))) :=
        mul_le_mul (energyReducedPairTerm_norm_le δ hδ z hz r s hr hs)
          hc (norm_nonneg _) (by positivity)
      _ = C * (((r : ℝ)^(-(1 + δ / 2)) * (r : ℝ)^(δ / 4)) *
          ((s : ℝ)^(-(1 + δ / 2)) * (s : ℝ)^(δ / 4))) := by ring
      _ = _ := by
        rw [← Real.rpow_add hrR, ← Real.rpow_add hsR,
          show -(1 + δ / 2) + δ / 4 = -(1 + δ / 4) by ring]
  · have he : energyReducedPairTerm z (r,s) = 0 := by
      unfold energyReducedPairTerm
      exact if_neg hp
    unfold energyArithmeticFactorTerm energyArithmeticMajorant
    dsimp only
    rw [he, zero_div, norm_zero]
    positivity

/-- Absolute convergence throughout Re z > 0. -/
theorem energyArithmeticFactorTerm_norm_summable (z : ℂ) (hz : 0 < z.re) :
    Summable (fun p : ℕ × ℕ => ‖energyArithmeticFactorTerm z p‖) := by
  obtain ⟨C,hC,hbound⟩ := energyArithmeticFactorTerm_uniform_majorant z.re hz
  exact Summable.of_norm_bounded (energyArithmeticMajorant_summable z.re C hz)
    (fun p => by simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      using hbound z p le_rfl)

theorem energyArithmeticFactorTerm_summable_of_pos (z : ℂ) (hz : 0 < z.re) :
    Summable (energyArithmeticFactorTerm z) :=
  (energyArithmeticFactorTerm_norm_summable z hz).of_norm

/-- Uniform convergence of the corrected pair series on each closed
positive half-plane, as an actual uniform limit of finite sums. -/
theorem energyArithmeticFactorTerm_hasSumUniformlyOn (δ : ℝ) (hδ : 0 < δ) :
    HasSumUniformlyOn (fun (p : ℕ × ℕ) (z : ℂ) => energyArithmeticFactorTerm z p)
      (fun z : ℂ => ∑' p : ℕ × ℕ, energyArithmeticFactorTerm z p)
      {z : ℂ | δ ≤ z.re} := by
  obtain ⟨C,hC,hbound⟩ := energyArithmeticFactorTerm_uniform_majorant δ hδ
  exact HasSumUniformlyOn.of_norm_le_summable (energyArithmeticMajorant_summable δ C hδ)
    (fun p z hz => hbound z p hz)

/-- Uniform boundedness of the arithmetic factor, including along
vertical lines, on each closed positive half-plane. -/
theorem energyArithmeticFactor_bounded_halfPlane (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, δ ≤ z.re → ‖energyArithmeticFactor z‖ ≤ M := by
  obtain ⟨C,hC,hbound⟩ := energyArithmeticFactorTerm_uniform_majorant δ hδ
  have hs := energyArithmeticMajorant_summable δ C hδ
  have hm : ∀ p : ℕ × ℕ, 0 ≤ energyArithmeticMajorant δ C p := by
    intro p
    unfold energyArithmeticMajorant
    positivity
  refine ⟨‖(1 / 12 : ℂ)‖ * (∑' p, energyArithmeticMajorant δ C p),
    mul_nonneg (norm_nonneg _) (tsum_nonneg hm), ?_⟩
  intro z hz
  unfold energyArithmeticFactor
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (tsum_of_norm_bounded hs.hasSum
    (fun p => hbound z p hz)) (norm_nonneg _)


/-! ## Holomorphy of the arithmetic factor -/

/-- Complex powers with a fixed positive integer base are entire
as functions of the negative exponent. -/
theorem differentiable_natCast_neg_cpow (n : ℕ) (hn : 0 < n) :
    Differentiable ℂ (fun z : ℂ => (n : ℂ)^(-z)) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hneg : Differentiable ℂ (fun z : ℂ => -z) := differentiable_id.neg
  exact hneg.const_cpow (Or.inl hnC)

/-- The finite correction is entire, although it may have zeros on the
boundary of the positive half-plane. -/
theorem energyExcludedPrimeProduct_differentiable (r s : ℕ) :
    Differentiable ℂ (fun z : ℂ => energyExcludedPrimeProduct z r s) := by
  classical
  unfold energyExcludedPrimeProduct
  generalize energyExcludedPrimes r s = S
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiable_const _
  | @insert p S hp ih =>
    simp only [Finset.prod_insert hp]
    have h : Differentiable ℂ (fun z : ℂ => 1 + (p : ℂ)^(-z)) :=
      (differentiable_const _).add (differentiable_natCast_neg_cpow p p.prop.pos)
    exact h.mul ih

/-- Each uncorrected reduced-pair term is entire, including the
identically zero terms at inadmissible indices. -/
theorem energyReducedPairTerm_differentiable (p : ℕ × ℕ) :
    Differentiable ℂ (fun z : ℂ => energyReducedPairTerm z p) := by
  rcases p with ⟨r,s⟩
  by_cases hp : 0 < r ∧ 0 < s ∧ r.Coprime s
  · have hm : 0 < max r s := hp.1.trans_le (le_max_left _ _)
    unfold energyReducedPairTerm
    simp only [Prod.fst, Prod.snd, ite_eq_left hp]
    exact (differentiable_const _).mul (differentiable_natCast_neg_cpow (max r s) hm)
  · unfold energyReducedPairTerm
    simp only [Prod.fst, Prod.snd, ite_eq_right hp]
    exact differentiable_const _

/-- The nonvanishing of the finite correction makes every corrected
pair term holomorphic on the positive half-plane. -/
theorem energyArithmeticFactorTerm_differentiableAt (p : ℕ × ℕ)
    (z : ℂ) (hz : 0 < z.re) :
    DifferentiableAt ℂ (fun w : ℂ => energyArithmeticFactorTerm w p) z := by
  unfold energyArithmeticFactorTerm
  exact (energyReducedPairTerm_differentiable p z).div
    (energyExcludedPrimeProduct_differentiable p.1 p.2 z)
    (energyExcludedPrimeProduct_ne_zero z hz p.1 p.2)

/-- The sum of the corrected reduced-pair terms is holomorphic throughout
the positive half-plane, by locally uniform convergence. -/
theorem energyArithmeticFactor_differentiableOn :
    DifferentiableOn ℂ energyArithmeticFactor {z : ℂ | 0 < z.re} := by
  intro z hz
  change 0 < z.re at hz
  let δ : ℝ := z.re / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let U : Set ℂ := {w : ℂ | δ < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hzU : z ∈ U := by change δ < z.re; dsimp [δ]; linarith
  obtain ⟨C,hC,hbound⟩ := energyArithmeticFactorTerm_uniform_majorant δ hδ
  have hterms (p : ℕ × ℕ) :
      DifferentiableOn ℂ (fun w : ℂ => energyArithmeticFactorTerm w p) U := by
    intro w hw
    change δ < w.re at hw
    exact (energyArithmeticFactorTerm_differentiableAt p w (hδ.trans hw)).differentiableWithinAt
  have hsum : DifferentiableOn ℂ
      (fun w : ℂ => ∑' p : ℕ × ℕ, energyArithmeticFactorTerm w p) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (energyArithmeticMajorant_summable δ C hδ) hterms hU
      (fun p w hw => hbound w p (le_of_lt (show δ < w.re from hw)))
  have hsumAt := hsum.differentiableAt (hU.mem_nhds hzU)
  unfold energyArithmeticFactor
  exact ((differentiableAt_const (1 / 12 : ℂ)).mul hsumAt).differentiableWithinAt

/-- The arithmetic factor is analytic on a neighbourhood of every point
with positive real part, in the form required by Jensen's formula. -/
theorem energyArithmeticFactor_analyticOnNhd :
    AnalyticOnNhd ℂ energyArithmeticFactor {z : ℂ | 0 < z.re} :=
  energyArithmeticFactor_differentiableOn.analyticOnNhd
    (isOpen_lt continuous_const Complex.continuous_re)


/-! ## Uniform approach to the nonzero constant on the right -/

/-- The unique admissible reduced pair of maximum one contributes
exactly one to the series before its normalization. -/
theorem energyArithmeticFactorTerm_one_one (z : ℂ) :
    energyArithmeticFactorTerm z (1,1) = 1 := by
  have hμ : moebiusReal 1 = 1 := by
    simpa using moebiusReal_sum_divisors 1
  unfold energyArithmeticFactorTerm energyReducedPairTerm
  rw [energyExcludedPrimeProduct_eq_nat_prod]
  simp [hμ]

/-- On all other admissible pairs, an extra factor of exponential
decay can be extracted from the uncorrected weight. -/
theorem energyReducedPairTerm_norm_le_right (z : ℂ) (hz : 1 ≤ z.re)
    (r s : ℕ) (hr : 0 < r) (hs : 0 < s) (hpair : (r,s) ≠ (1,1)) :
    ‖energyReducedPairTerm z (r,s)‖ ≤
      (2 : ℝ)^(1 - z.re) *
        ((r : ℝ)^(-(1 + (1 : ℝ)/2)) * (s : ℝ)^(-(1 + (1 : ℝ)/2))) := by
  have hm : 0 < max r s := hr.trans_le (le_max_left _ _)
  have hm2 : 2 ≤ max r s := by
    by_contra! h
    have hr1 : r = 1 := by have := le_max_left r s; omega
    have hs1 : s = 1 := by have := le_max_right r s; omega
    exact hpair (by rw [hr1,hs1])
  have hmR : 0 < ((max r s : ℕ) : ℝ) := by exact_mod_cast hm
  have hm2R : (2 : ℝ) ≤ ((max r s : ℕ) : ℝ) := by exact_mod_cast hm2
  have hpow : ((max r s : ℕ) : ℝ)^(-z.re) ≤
      ((max r s : ℕ) : ℝ)^(-1 : ℝ) * (2 : ℝ)^(1-z.re) := by
    rw [show -z.re = -1 + (1-z.re) by ring, Real.rpow_add hmR]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hm2R (by linarith)) (by positivity)
  have hbase := energyReducedPairTerm_norm_le 1 (by norm_num) (1 : ℂ)
    (by norm_num) r s hr hs
  unfold energyReducedPairTerm at hbase ⊢
  dsimp only at hbase ⊢
  by_cases hp : 0 < r ∧ 0 < s ∧ r.Coprime s
  · rw [ite_eq_left hp] at hbase ⊢
    simp only [norm_mul, Complex.norm_natCast_cpow_of_pos hm, Complex.neg_re,
      Complex.one_re] at hbase ⊢
    calc
      _ ≤ ‖(((moebiusReal r * moebiusReal s / ((r : ℝ) * (s : ℝ))) : ℝ) : ℂ)‖ *
          (((max r s : ℕ) : ℝ)^(-1 : ℝ) * (2 : ℝ)^(1-z.re)) :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = (2 : ℝ)^(1-z.re) *
          (‖(((moebiusReal r * moebiusReal s / ((r : ℝ) * (s : ℝ))) : ℝ) : ℂ)‖ *
            ((max r s : ℕ) : ℝ)^(-1 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbase (by positivity)
  · rw [ite_eq_right hp, norm_zero]
    positivity

/-- The nonconstant part of the arithmetic series is uniformly
dominated by a fixed summable majorant times an exponentially
decaying factor. -/
theorem energyArithmeticFactorTerm_tail_majorant :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℂ) (p : ℕ × ℕ), 1 ≤ z.re →
      ‖if p = (1,1) then 0 else energyArithmeticFactorTerm z p‖ ≤
        (2 : ℝ)^(1-z.re) * energyArithmeticMajorant 1 C p := by
  obtain ⟨C,hC,hcorr⟩ :=
    energyExcludedPrimeProduct_inv_subpolynomial 1 (1/4) (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro z p hz
  rcases p with ⟨r,s⟩
  by_cases hpair : (r,s) = (1,1)
  · rw [ite_eq_left hpair, norm_zero]
    unfold energyArithmeticMajorant
    positivity
  · rw [ite_eq_right hpair]
    by_cases hp : 0 < r ∧ 0 < s ∧ r.Coprime s
    · have hr := hp.1
      have hs := hp.2.1
      have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
      have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
      have hc := hcorr z r s hz hr hs
      rw [Nat.cast_mul, Real.mul_rpow hrR.le hsR.le] at hc
      unfold energyArithmeticFactorTerm energyArithmeticMajorant
      dsimp only
      rw [div_eq_mul_inv, norm_mul]
      calc
        _ ≤ ((2 : ℝ)^(1-z.re) *
              ((r : ℝ)^(-(1 + (1 : ℝ)/2)) * (s : ℝ)^(-(1 + (1 : ℝ)/2)))) *
              (C * ((r : ℝ)^(1/4 : ℝ) * (s : ℝ)^(1/4 : ℝ))) :=
          mul_le_mul (energyReducedPairTerm_norm_le_right z hz r s hr hs hpair)
            hc (norm_nonneg _) (by positivity)
        _ = (2 : ℝ)^(1-z.re) *
            (C * (((r : ℝ)^(-(1 + (1 : ℝ)/2)) * (r : ℝ)^(1/4 : ℝ)) *
              ((s : ℝ)^(-(1 + (1 : ℝ)/2)) * (s : ℝ)^(1/4 : ℝ)))) := by ring
        _ = _ := by
          rw [← Real.rpow_add hrR, ← Real.rpow_add hsR]
          norm_num
    · have he : energyReducedPairTerm z (r,s) = 0 := by
        unfold energyReducedPairTerm
        exact ite_eq_right hp
      unfold energyArithmeticFactorTerm energyArithmeticMajorant
      dsimp only
      rw [he, zero_div, norm_zero]
      positivity

/-- Exponential convergence to 1/12 as the real part increases,
uniformly without any restriction on the imaginary part. -/
theorem energyArithmeticFactor_right_decay :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, 1 ≤ z.re →
      ‖energyArithmeticFactor z - 1/12‖ ≤ K * (2 : ℝ)^(1-z.re) := by
  classical
  obtain ⟨C,hC,hbound⟩ := energyArithmeticFactorTerm_tail_majorant
  have hs := energyArithmeticMajorant_summable 1 C (by norm_num)
  have hm : ∀ p : ℕ × ℕ, 0 ≤ energyArithmeticMajorant 1 C p := by
    intro p
    unfold energyArithmeticMajorant
    positivity
  refine ⟨‖(1/12 : ℂ)‖ * (∑' p, energyArithmeticMajorant 1 C p),
    mul_nonneg (norm_nonneg _) (tsum_nonneg hm), ?_⟩
  intro z hz
  have hsum := energyArithmeticFactorTerm_summable_of_pos z (by linarith)
  have hsplit := hsum.tsum_eq_add_tsum_ite (1,1)
  rw [energyArithmeticFactorTerm_one_one] at hsplit
  have he : energyArithmeticFactor z - 1/12 =
      (1/12 : ℂ) * ∑' p : ℕ × ℕ, if p = (1,1) then 0 else energyArithmeticFactorTerm z p := by
    unfold energyArithmeticFactor
    rw [hsplit]
    ring
  have hscaled := hs.mul_left ((2 : ℝ)^(1-z.re))
  have htail := tsum_of_norm_bounded hscaled.hasSum (fun p => hbound z p hz)
  rw [tsum_mul_left] at htail
  rw [he, norm_mul]
  calc
    _ ≤ ‖(1/12 : ℂ)‖ * ((2 : ℝ)^(1-z.re) * ∑' p, energyArithmeticMajorant 1 C p) :=
      mul_le_mul_of_nonneg_left htail (norm_nonneg _)
    _ = _ := by ring

/-- The right-half-plane limit, in a uniform epsilon formulation. -/
theorem energyArithmeticFactor_uniform_right_limit (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ z : ℂ, R ≤ z.re →
      ‖energyArithmeticFactor z - 1/12‖ < ε := by
  obtain ⟨K,hK,hdecay⟩ := energyArithmeticFactor_right_decay
  have hK1 : 0 < K + 1 := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let R : ℝ := max 1 (2 - Real.log (ε/(K+1)) / Real.log 2)
  refine ⟨R, le_max_left _ _, ?_⟩
  intro z hz
  have hz1 : 1 ≤ z.re := (le_max_left _ _).trans hz
  have hz2 : 2 - Real.log (ε/(K+1)) / Real.log 2 ≤ z.re :=
    (le_max_right _ _).trans hz
  have hlin : (2-z.re) * Real.log 2 ≤ Real.log (ε/(K+1)) :=
    (le_div_iff₀ hlog).mp (by linarith [hz2])
  have hp : (2 : ℝ)^(1-z.re) < ε/(K+1) :=
    (Real.rpow_lt_iff_lt_log (by norm_num) (div_pos hε hK1)).2 (by nlinarith)
  calc
    _ ≤ K * (2 : ℝ)^(1-z.re) := hdecay z hz1
    _ ≤ (K+1) * (2 : ℝ)^(1-z.re) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ < (K+1) * (ε/(K+1)) := mul_lt_mul_of_pos_left hp hK1
    _ = ε := by field_simp

/-- A fixed positive lower bound on the modulus far enough to the right,
uniform in height. This supplies nonzero centers for Jensen's formula. -/
theorem energyArithmeticFactor_right_norm_lower :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ z : ℂ, R ≤ z.re →
      (1/24 : ℝ) ≤ ‖energyArithmeticFactor z‖ := by
  obtain ⟨R,hR,hlim⟩ := energyArithmeticFactor_uniform_right_limit (1/24) (by norm_num)
  refine ⟨R,hR,?_⟩
  intro z hz
  have h := norm_sub_norm_le (1/12 : ℂ) (energyArithmeticFactor z)
  rw [norm_sub_rev] at h
  have hconst : ‖(1/12 : ℂ)‖ = (1/12 : ℝ) := by
    norm_num [norm_div]
  rw [hconst] at h
  linarith [hlim z hz]


/-! ## Jensen bounds for the arithmetic factor -/

/-- The zero divisor of F on a closed disk, summed with multiplicities.
In the applications the disk lies in the positive half-plane and the
center is nonzero, so there are no poles or identically zero germs. -/
noncomputable def energyArithmeticDiskZeroCount (c : ℂ) (r : ℝ) : ℤ :=
  ∑ᶠ u, MeromorphicOn.divisor energyArithmeticFactor (Metric.closedBall c r) u

/-- A disk stays in the indicated closed positive half-plane when its
radius is no greater than the distance to the bounding vertical line. -/
theorem energyClosedBall_re_lower (c : ℂ) (r δ : ℝ)
    (h : r ≤ c.re - δ) (z : ℂ) (hz : z ∈ Metric.closedBall c r) :
    δ ≤ z.re := by
  have hd : ‖z-c‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
  have ha := (Complex.abs_re_le_norm (z-c)).trans hd
  rw [Complex.sub_re] at ha
  have hl := (abs_le.mp ha).1
  linarith

/-- Jensen's inequality, with constants independent of height.
The center is taken in the region where the uniform lower bound for F
is available; the outer disk is contained in Re z ≥ δ. -/
theorem energyArithmeticDiskZeroCount_jensen (δ : ℝ) (hδ : 0 < δ) :
    ∃ A M : ℝ, 1 ≤ A ∧ 1 ≤ M ∧
      ∀ (c : ℂ) (r R : ℝ), A ≤ c.re → 0 < r → r < R →
        R ≤ c.re - δ →
        (energyArithmeticDiskZeroCount c r : ℝ) ≤
          Real.log (24 * M) / Real.log (R/r) := by
  obtain ⟨A,hA,hcenter⟩ := energyArithmeticFactor_right_norm_lower
  obtain ⟨M,hM,hbound⟩ := energyArithmeticFactor_bounded_halfPlane δ hδ
  let L : ℝ := max 1 M
  have hL : 1 ≤ L := le_max_left _ _
  refine ⟨A,L,hA,hL,?_⟩
  intro c r R hc hr hrR hR
  have hRpos : 0 < R := hr.trans hrR
  have hlow : (1/24 : ℝ) ≤ ‖energyArithmeticFactor c‖ := hcenter c hc
  have hnorm : 0 < ‖energyArithmeticFactor c‖ := by linarith
  have hne : energyArithmeticFactor c ≠ 0 := norm_ne_zero_iff.mp hnorm.ne'
  have hana : AnalyticOnNhd ℂ energyArithmeticFactor (Metric.closedBall c |R|) := by
    apply energyArithmeticFactor_analyticOnNhd.mono
    intro z hz
    rw [abs_of_pos hRpos] at hz
    exact hδ.trans_le (energyClosedBall_re_lower c R δ hR z hz)
  have hsphere : ∀ z ∈ Metric.sphere c |R|, ‖energyArithmeticFactor z‖ ≤ L := by
    intro z hz
    have hz' : z ∈ Metric.closedBall c R := by
      rw [← abs_of_pos hRpos]
      exact Metric.sphere_subset_closedBall hz
    exact (hbound z (energyClosedBall_re_lower c R δ hR z hz')).trans
      (le_max_right _ _)
  have hj := AnalyticOnNhd.sum_divisor_le
    (c := c) (r := r) (R := R) (M := L)
    (by simpa only [abs_of_pos hr] using hr)
    (by simpa only [abs_of_pos hr, abs_of_pos hRpos] using hrR)
    hL hana hne hsphere
  have hlog : 0 < Real.log (R/r) := Real.log_pos ((one_lt_div hr).2 hrR)
  have hratio : L / ‖energyArithmeticFactor c‖ ≤ 24 * L := by
    calc
      _ ≤ L / (1/24 : ℝ) :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) hlow
      _ = _ := by ring
  have hlogratio : Real.log (L / ‖energyArithmeticFactor c‖) ≤
      Real.log (24 * L) :=
    Real.log_le_log (div_pos (by linarith) hnorm) hratio
  calc
    _ ≤ Real.log (L / ‖energyArithmeticFactor c‖) / Real.log (R/r) := by
      rw [abs_of_pos hr] at hj
      unfold energyArithmeticDiskZeroCount
      exact hj
    _ ≤ _ := div_le_div_of_nonneg_right hlogratio hlog.le

/-- Choose a fixed pair of concentric radii for a strip δ ≤ Re z ≤ b.
Each rectangle of height δ/2 centered at height t lies in the inner
disk, whose zero divisor is uniformly bounded in t by Jensen.
The outer disk remains in Re z ≥ δ/2. -/
theorem energyArithmeticDiskZeroCount_strip_cover (δ b : ℝ)
    (hδ : 0 < δ) (hδb : δ ≤ b) :
    ∃ a r K : ℝ, b ≤ a ∧ 0 < r ∧ 0 ≤ K ∧
      (∀ t : ℝ, (energyArithmeticDiskZeroCount (⟨a,t⟩ : ℂ) r : ℝ) ≤ K) ∧
      (∀ (t : ℝ) (z : ℂ), δ ≤ z.re → z.re ≤ b → |z.im-t| ≤ δ/4 →
        z ∈ Metric.closedBall (⟨a,t⟩ : ℂ) r) := by
  obtain ⟨A,M,hA,hM,hj⟩ :=
    energyArithmeticDiskZeroCount_jensen (δ/2) (by linarith)
  let a : ℝ := max A (max b (δ+1))
  let r : ℝ := a - 3*δ/4
  let R : ℝ := a - δ/2
  have hab : b ≤ a := (le_max_left _ _).trans (le_max_right _ _)
  have haA : A ≤ a := le_max_left _ _
  have haδ : δ+1 ≤ a := (le_max_right _ _).trans (le_max_right _ _)
  have hr : 0 < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r,R]; linarith
  let K : ℝ := max 0 (Real.log (24*M) / Real.log (R/r))
  refine ⟨a,r,K,hab,hr,le_max_left _ _,?_,?_⟩
  · intro t
    have hc : A ≤ (⟨a,t⟩ : ℂ).re := haA
    have hR : R ≤ (⟨a,t⟩ : ℂ).re - δ/2 := le_rfl
    exact (hj ⟨a,t⟩ r R hc hr hrR hR).trans (le_max_right _ _)
  · intro t z hzδ hzb hzIm
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hn := Complex.norm_le_abs_re_add_abs_im (z-(⟨a,t⟩ : ℂ))
    rw [Complex.sub_re, Complex.sub_im] at hn
    change ‖z-(⟨a,t⟩ : ℂ)‖ ≤ |z.re-a|+|z.im-t| at hn
    rw [abs_of_nonpos (sub_nonpos.mpr (hzb.trans hab))] at hn
    dsimp [r]
    linarith



/-! ## Global multiplicity bound in a fixed vertical strip -/

/-- The geometric cover can be chosen with its entire inner disk
contained in the closed half-plane Re z ≥ δ/2. -/
theorem energyArithmeticDiskZeroCount_strip_cover_inside (δ b : ℝ)
    (hδ : 0 < δ) (hδb : δ ≤ b) :
    ∃ a r K : ℝ, b ≤ a ∧ 0 < r ∧ r ≤ a - δ/2 ∧ 0 ≤ K ∧
      (∀ t : ℝ, (energyArithmeticDiskZeroCount (⟨a,t⟩ : ℂ) r : ℝ) ≤ K) ∧
      (∀ (t : ℝ) (z : ℂ), δ ≤ z.re → z.re ≤ b → |z.im-t| ≤ δ/4 →
        z ∈ Metric.closedBall (⟨a,t⟩ : ℂ) r) := by
  obtain ⟨A,M,hA,hM,hj⟩ :=
    energyArithmeticDiskZeroCount_jensen (δ/2) (by linarith)
  let a : ℝ := max A (max b (δ+1))
  let r : ℝ := a - 3*δ/4
  let R : ℝ := a - δ/2
  have hab : b ≤ a := (le_max_left _ _).trans (le_max_right _ _)
  have haA : A ≤ a := le_max_left _ _
  have haδ : δ+1 ≤ a := (le_max_right _ _).trans (le_max_right _ _)
  have hr : 0 < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r,R]; linarith
  let K : ℝ := max 0 (Real.log (24*M) / Real.log (R/r))
  refine ⟨a,r,K,hab,hr,by dsimp [r]; linarith,le_max_left _ _,?_,?_⟩
  · intro t
    have hc : A ≤ (⟨a,t⟩ : ℂ).re := haA
    have hR : R ≤ (⟨a,t⟩ : ℂ).re - δ/2 := le_rfl
    exact (hj ⟨a,t⟩ r R hc hr hrR hR).trans (le_max_right _ _)
  · intro t z hzδ hzb hzIm
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hn := Complex.norm_le_abs_re_add_abs_im (z-(⟨a,t⟩ : ℂ))
    rw [Complex.sub_re, Complex.sub_im] at hn
    change ‖z-(⟨a,t⟩ : ℂ)‖ ≤ |z.re-a|+|z.im-t| at hn
    rw [abs_of_nonpos (sub_nonpos.mpr (hzb.trans hab))] at hn
    dsimp [r]
    linarith

/-- The compact rectangle used to count zeros at nonnegative heights. -/
def energyArithmeticStrip (δ b T : ℝ) : Set ℂ :=
  {z : ℂ | δ ≤ z.re ∧ z.re ≤ b ∧ 0 ≤ z.im ∧ z.im ≤ T}

theorem energyArithmeticStrip_isCompact (δ b T : ℝ) (hδ : 0 < δ) :
    IsCompact (energyArithmeticStrip δ b T) := by
  have hc : IsClosed (energyArithmeticStrip δ b T) := by
    change IsClosed ({z : ℂ | δ ≤ z.re} ∩ ({z : ℂ | z.re ≤ b} ∩
      ({z : ℂ | 0 ≤ z.im} ∩ {z : ℂ | z.im ≤ T})))
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le Complex.continuous_im continuous_const)))
  apply (isCompact_closedBall (0 : ℂ) (b+T)).of_isClosed_subset hc
  intro z hz
  change δ ≤ z.re ∧ z.re ≤ b ∧ 0 ≤ z.im ∧ z.im ≤ T at hz
  rw [Metric.mem_closedBall, dist_zero_right]
  have hn := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg (hδ.le.trans hz.1), abs_of_nonneg hz.2.2.1] at hn
  linarith [hz.2.1, hz.2.2.2]

/-- Count the zeros, with their analytic multiplicities, in the closed
rectangle δ ≤ Re z ≤ b, 0 ≤ Im z ≤ T. -/
noncomputable def energyArithmeticStripZeroCount (δ b T : ℝ) : ℤ :=
  ∑ᶠ u, MeromorphicOn.divisor energyArithmeticFactor (energyArithmeticStrip δ b T) u

/-- A finite sum over points is bounded by the full sum of a
nonnegative divisor with finite support. -/
theorem energyDivisor_finset_sum_le (U : Set ℂ) (hU : IsCompact U)
    (hana : AnalyticOnNhd ℂ energyArithmeticFactor U) (S : Finset ℂ) :
    (∑ z ∈ S, MeromorphicOn.divisor energyArithmeticFactor U z) ≤
      ∑ᶠ z, MeromorphicOn.divisor energyArithmeticFactor U z := by
  classical
  let d := MeromorphicOn.divisor energyArithmeticFactor U
  have hd : ∀ z : ℂ, 0 ≤ d z := fun z => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hana z
  have hf := d.finiteSupport hU
  let H := S ∪ hf.toFinset
  have hsub : (Function.support (fun z : ℂ => d z)) ⊆ (H : Set ℂ) := by
    intro z hz
    change z ∈ H
    exact Finset.mem_union.mpr (Or.inr (hf.mem_toFinset.mpr hz))
  change (∑ z ∈ S, d z) ≤ ∑ᶠ z, d z
  rw [finsum_eq_sum_of_support_subset _ hsub]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun z _ _ => hd z)

/-- The floor-indexed grid covers every height between zero and T,
with at most ceil(T/h)+1 grid points. -/
theorem energyHeightGrid_cover (h T y : ℝ) (hh : 0 < h)
    (hy : 0 ≤ y) (hyT : y ≤ T) :
    ∃ j ∈ Finset.range (Nat.ceil (T/h)+1), |y-(j : ℝ)*h| ≤ h := by
  let j := Nat.floor (y/h)
  have hyh : 0 ≤ y/h := div_nonneg hy hh.le
  have hjle : (j : ℝ) ≤ y/h := Nat.floor_le hyh
  have hjlt : y/h < (j : ℝ)+1 := Nat.lt_floor_add_one _
  have hceil : y/h ≤ (Nat.ceil (T/h) : ℝ) :=
    (div_le_div_of_nonneg_right hyT hh.le).trans (Nat.le_ceil _)
  have hjN : j ≤ Nat.ceil (T/h) := by exact_mod_cast hjle.trans hceil
  refine ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hjN),?_⟩
  have hlo := (le_div_iff₀ hh).mp hjle
  have hhi := (div_lt_iff₀ hh).mp hjlt
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

/-- A finite disk cover bounds the zero count of a compact set by the
sum of the disk counts. Overlaps only enlarge the upper bound. -/
theorem energyArithmeticZeroCount_le_disk_cover
    (U : Set ℂ) (hU : IsCompact U)
    (hpos : U ⊆ {z : ℂ | 0 < z.re})
    (J : Finset ℕ) (c : ℕ → ℂ) (r : ℝ)
    (hdisks : ∀ j ∈ J, Metric.closedBall (c j) r ⊆ {z : ℂ | 0 < z.re})
    (hcover : ∀ z ∈ U, ∃ j ∈ J, z ∈ Metric.closedBall (c j) r) :
    (∑ᶠ z, MeromorphicOn.divisor energyArithmeticFactor U z) ≤
      ∑ j ∈ J, energyArithmeticDiskZeroCount (c j) r := by
  classical
  let d := MeromorphicOn.divisor energyArithmeticFactor U
  let D := fun j : ℕ =>
    MeromorphicOn.divisor energyArithmeticFactor (Metric.closedBall (c j) r)
  have hana := energyArithmeticFactor_analyticOnNhd.mono hpos
  have hDa (j : ℕ) (hj : j ∈ J) :=
    energyArithmeticFactor_analyticOnNhd.mono (hdisks j hj)
  have hf := d.finiteSupport hU
  let S := hf.toFinset
  have hsub : Function.support (fun z : ℂ => d z) ⊆ (S : Set ℂ) := by
    intro z hz
    exact hf.mem_toFinset.mpr hz
  change (∑ᶠ z, d z) ≤ ∑ j ∈ J, energyArithmeticDiskZeroCount (c j) r
  rw [finsum_eq_sum_of_support_subset _ hsub]
  calc
    _ ≤ ∑ z ∈ S, ∑ j ∈ J, D j z := by
      apply Finset.sum_le_sum
      intro z hz
      have hzU : z ∈ U := d.supportWithinDomain (hf.mem_toFinset.mp hz)
      obtain ⟨j,hj,hzj⟩ := hcover z hzU
      have he : d z = D j z := by
        dsimp only [d,D]
        rw [hana.meromorphicOn.divisor_apply hzU,
          (hDa j hj).meromorphicOn.divisor_apply hzj]
      rw [he]
      exact Finset.single_le_sum (fun i hi => MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hDa i hi) z) hj
    _ = ∑ j ∈ J, ∑ z ∈ S, D j z := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      exact energyDivisor_finset_sum_le _ (isCompact_closedBall _ _) (hDa j hj) S

/-- Global linear bound on the number of zeros of F in any fixed
closed strip in the positive half-plane, with multiplicities.
The constants are independent of T. -/
theorem energyArithmeticStripZeroCount_linear (δ b : ℝ) (hδ : 0 < δ)
    (hδb : δ ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 ≤ T →
      (energyArithmeticStripZeroCount δ b T : ℝ) ≤ C * (T+1) := by
  obtain ⟨a,r,K,hab,hr,hrinside,hK,hcount,hcover⟩ :=
    energyArithmeticDiskZeroCount_strip_cover_inside δ b hδ hδb
  let h : ℝ := δ/4
  have hh : 0 < h := by dsimp [h]; linarith
  refine ⟨K*(1/h+2), by positivity, ?_⟩
  intro T hT
  let N := Nat.ceil (T/h)+1
  let J := Finset.range N
  let c : ℕ → ℂ := fun j => ⟨a,(j : ℝ)*h⟩
  have hU : energyArithmeticStrip δ b T ⊆ {z : ℂ | 0 < z.re} :=
    fun z hz => hδ.trans_le hz.1
  have hdisk (j : ℕ) (_hj : j ∈ J) :
      Metric.closedBall (c j) r ⊆ {z : ℂ | 0 < z.re} := by
    intro z hz
    exact (show 0 < δ/2 by linarith).trans_le
      (energyClosedBall_re_lower (c j) r (δ/2) hrinside z hz)
  have hc : ∀ z ∈ energyArithmeticStrip δ b T,
      ∃ j ∈ J, z ∈ Metric.closedBall (c j) r := by
    intro z hz
    obtain ⟨j,hj,hzj⟩ := energyHeightGrid_cover h T z.im hh hz.2.2.1 hz.2.2.2
    exact ⟨j,hj,hcover ((j : ℝ)*h) z hz.1 hz.2.1 hzj⟩
  have hle := energyArithmeticZeroCount_le_disk_cover
    (energyArithmeticStrip δ b T) (energyArithmeticStrip_isCompact δ b T hδ)
    hU J c r hdisk hc
  have hleR : (energyArithmeticStripZeroCount δ b T : ℝ) ≤
      ∑ j ∈ J, (energyArithmeticDiskZeroCount (c j) r : ℝ) := by
    unfold energyArithmeticStripZeroCount
    exact_mod_cast hle
  have hN : (N : ℝ) ≤ T/h+2 := by
    dsimp [N]
    push_cast
    linarith [Nat.ceil_lt_add_one (div_nonneg hT hh.le)]
  calc
    _ ≤ ∑ j ∈ J, (energyArithmeticDiskZeroCount (c j) r : ℝ) := hleR
    _ ≤ ∑ _j ∈ J, K := Finset.sum_le_sum (fun j _ => hcount ((j : ℝ)*h))
    _ = (N : ℝ)*K := by simp [J, nsmul_eq_mul]
    _ ≤ (T/h+2)*K := mul_le_mul_of_nonneg_right hN hK
    _ ≤ K*(1/h+2)*(T+1) := by
      have hinv : 0 ≤ 1/h := by positivity
      have he : 0 ≤ K*(1/h + 2*T) := by positivity
      rw [div_eq_mul_inv, one_div] at *
      nlinarith


/-! ## Meromorphic continuation and the multiplicity budget -/

/-- The quotient expression agreeing with the initial Dirichlet series.
At singularities its meromorphic germ, not its totalized point value,
is the object of interest. -/
noncomputable def energyZetaContinuation (z : ℂ) : ℂ :=
  (riemannZeta z / riemannZeta (2*z)) * energyArithmeticFactor z

theorem energyZetaContinuation_eq_dirichletSeries (z : ℂ) (hz : 1 < z.re) :
    energyZetaContinuation z = energyDirichletSeries z :=
  (energyDirichletSeries_eq_zeta_mul_arithmeticFactor z hz).symm

/-- A nonzero value of an analytic function on a preconnected set
excludes identically zero germs everywhere on that set. -/
theorem analytic_meromorphicOrderAt_ne_top_of_nonzero
    (f : ℂ → ℂ) (U : Set ℂ) (hU : IsPreconnected U)
    (hf : AnalyticOnNhd ℂ f U) (x y : ℂ)
    (hx : x ∈ U) (hy : y ∈ U) (hn : f x ≠ 0) :
    meromorphicOrderAt f y ≠ ⊤ := by
  have ha := hf x hx
  have hzero : meromorphicOrderAt f x = 0 := by
    rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr hn]
    simp
  exact hf.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    hU hx hy (by rw [hzero]; exact WithTop.zero_ne_top)

/-- The order of F is finite at every point of the positive half-plane. -/
theorem energyArithmeticFactor_order_ne_top (z : ℂ) (hz : 0 < z.re) :
    meromorphicOrderAt energyArithmeticFactor z ≠ ⊤ := by
  obtain ⟨R,hR,hlower⟩ := energyArithmeticFactor_right_norm_lower
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hconv : Convex ℝ U := by
    change Convex ℝ (Complex.reLm ⁻¹' Set.Ioi (0 : ℝ))
    exact (convex_Ioi (0 : ℝ)).linear_preimage Complex.reLm
  have hx : (R : ℂ) ∈ U := by
    change 0 < (R : ℂ).re
    simpa only [Complex.ofReal_re] using (show 0 < R by linarith)
  have hlow : (1/24 : ℝ) ≤ ‖energyArithmeticFactor (R : ℂ)‖ :=
    hlower (R : ℂ) (by simp)
  have hn : energyArithmeticFactor (R : ℂ) ≠ 0 := by
    apply norm_ne_zero_iff.mp
    linarith
  exact analytic_meromorphicOrderAt_ne_top_of_nonzero energyArithmeticFactor U
    hconv.isPreconnected energyArithmeticFactor_analyticOnNhd (R : ℂ) z hx hz hn

/-- Zeta is analytic in the open upper half-plane. -/
theorem energyZeta_analytic_upper :
    AnalyticOnNhd ℂ riemannZeta {w : ℂ | 0 < w.im} := by
  apply analyticOn_riemannZeta.mono
  intro w hw
  change 0 < w.im at hw
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  intro he
  rw [he, Complex.one_im] at hw
  exact (lt_irrefl 0) hw

/-- Zeta has finite order at every point of the upper half-plane.
This uses nonvanishing at real part greater than one, not RH. -/
theorem energyZeta_order_ne_top (z : ℂ) (hz : 0 < z.im) :
    meromorphicOrderAt riemannZeta z ≠ ⊤ := by
  let U : Set ℂ := {w : ℂ | 0 < w.im}
  have hconv : Convex ℝ U := by
    change Convex ℝ (Complex.imLm ⁻¹' Set.Ioi (0 : ℝ))
    exact (convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm
  let x : ℂ := ⟨2,1⟩
  have hx : x ∈ U := by change (0 : ℝ) < 1; norm_num
  have hn : riemannZeta x ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by change (1 : ℝ) < 2; norm_num)
  exact analytic_meromorphicOrderAt_ne_top_of_nonzero riemannZeta U
    hconv.isPreconnected energyZeta_analytic_upper x z hx hz hn

/-- Doubling preserves the local order, because its derivative is two. -/
theorem energyZeta_double_order (z : ℂ) :
    meromorphicOrderAt (fun w : ℂ => riemannZeta (2*w)) z =
      meromorphicOrderAt riemannZeta (2*z) := by
  have ha : AnalyticAt ℂ (fun w : ℂ => 2*w) z := by fun_prop
  have hd : HasDerivAt (fun w : ℂ => 2*w) 2 z := by
    simpa using (hasDerivAt_id z).const_mul (2 : ℂ)
  exact meromorphicOrderAt_comp_of_deriv_ne_zero
    (f := riemannZeta) ha (by rw [hd.deriv]; norm_num)

/-- Away from the real axis in the positive half-plane, the quotient
expression is meromorphic, even at zeros of the denominator. -/
theorem energyZetaContinuation_meromorphicAt (z : ℂ)
    (hre : 0 < z.re) (him : 0 < z.im) :
    MeromorphicAt energyZetaContinuation z := by
  have h2im : 0 < (2*z).im := by
    rw [two_mul, Complex.add_im]
    linarith
  have hn := energyZeta_analytic_upper z him
  have hd := energyZeta_analytic_upper (2*z) h2im
  have hdouble : AnalyticAt ℂ (fun w : ℂ => 2*w) z := by fun_prop
  have hf := energyArithmeticFactor_analyticOnNhd z hre
  unfold energyZetaContinuation
  exact (hn.meromorphicAt.div (hd.meromorphicAt.comp_analyticAt hdouble)).mul hf.meromorphicAt

/-- The integer local order. In all subsequent uses finiteness
of the corresponding meromorphic order has been established. -/
noncomputable def energyLocalOrder (f : ℂ → ℂ) (z : ℂ) : ℤ :=
  (meromorphicOrderAt f z).untop₀

/-- The exact multiplicity balance of the quotient at every candidate
point. Negative order means a genuine nonremovable pole. -/
theorem energyZetaContinuation_order (z : ℂ) (hre : 0 < z.re) (him : 0 < z.im) :
    meromorphicOrderAt energyZetaContinuation z =
      ((energyLocalOrder riemannZeta z -
        energyLocalOrder riemannZeta (2*z) +
        energyLocalOrder energyArithmeticFactor z : ℤ) : WithTop ℤ) := by
  have h2im : 0 < (2*z).im := by
    rw [two_mul, Complex.add_im]
    linarith
  have hn := (energyZeta_analytic_upper z him).meromorphicAt
  have hdouble : AnalyticAt ℂ (fun w : ℂ => 2*w) z := by fun_prop
  have hd : MeromorphicAt (fun w : ℂ => riemannZeta (2*w)) z :=
    (energyZeta_analytic_upper (2*z) h2im).meromorphicAt.comp_analyticAt hdouble
  have hf := (energyArithmeticFactor_analyticOnNhd z hre).meromorphicAt
  change meromorphicOrderAt
      ((riemannZeta / (fun w : ℂ => riemannZeta (2*w))) * energyArithmeticFactor) z = _
  rw [meromorphicOrderAt_mul (hn.div hd) hf, meromorphicOrderAt_div hn hd,
    energyZeta_double_order]
  unfold energyLocalOrder
  push_cast
  rw [WithTop.coe_untop₀_of_ne_top (energyZeta_order_ne_top z him),
    WithTop.coe_untop₀_of_ne_top (energyZeta_order_ne_top (2*z) h2im),
    WithTop.coe_untop₀_of_ne_top (energyArithmeticFactor_order_ne_top z hre)]

/-- A finite collection of candidate points has an F-multiplicity
budget bounded by the strip count already established. -/
theorem energyArithmeticLocalOrder_sum_le_strip (δ b T : ℝ)
    (hδ : 0 < δ) (S : Finset ℂ)
    (hS : ∀ z ∈ S, z ∈ energyArithmeticStrip δ b T) :
    (∑ z ∈ S, energyLocalOrder energyArithmeticFactor z) ≤
      energyArithmeticStripZeroCount δ b T := by
  have hana : AnalyticOnNhd ℂ energyArithmeticFactor (energyArithmeticStrip δ b T) :=
    energyArithmeticFactor_analyticOnNhd.mono (fun z hz => hδ.trans_le hz.1)
  have he : (∑ z ∈ S, energyLocalOrder energyArithmeticFactor z) =
      ∑ z ∈ S, MeromorphicOn.divisor energyArithmeticFactor (energyArithmeticStrip δ b T) z := by
    apply Finset.sum_congr rfl
    intro z hz
    unfold energyLocalOrder
    rw [hana.meromorphicOn.divisor_apply (hS z hz)]
  rw [he]
  exact energyDivisor_finset_sum_le _ (energyArithmeticStrip_isCompact δ b T hδ) hana S

/-- A multiplicity surplus of denominator zeros over numerator zeta
zeros and the linear F-budget forces a genuine pole. The count gap
is an explicit premise, to be supplied by the zeta zero count. -/
theorem energyZetaContinuation_pole_of_count_gap :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ) (S : Finset ℂ), 0 ≤ T →
      (∀ z ∈ S, z ∈ energyArithmeticStrip (1/4) (1/2) T ∧ 0 < z.im) →
      (∑ z ∈ S, (energyLocalOrder riemannZeta z : ℝ)) + C*(T+1) <
        ∑ z ∈ S, (energyLocalOrder riemannZeta (2*z) : ℝ) →
      ∃ z ∈ S, meromorphicOrderAt energyZetaContinuation z < 0 := by
  classical
  obtain ⟨C,hC,hlinear⟩ := energyArithmeticStripZeroCount_linear (1/4) (1/2)
    (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro T S hT hS hgap
  by_contra! hno
  have hf := energyArithmeticLocalOrder_sum_le_strip (1/4) (1/2) T
    (by norm_num) S (fun z hz => (hS z hz).1)
  have hfR : (∑ z ∈ S, (energyLocalOrder energyArithmeticFactor z : ℝ)) ≤
      (energyArithmeticStripZeroCount (1/4) (1/2) T : ℝ) := by exact_mod_cast hf
  have hpoint (z : ℂ) (hz : z ∈ S) :
      energyLocalOrder riemannZeta (2*z) ≤
        energyLocalOrder riemannZeta z + energyLocalOrder energyArithmeticFactor z := by
    have h := hno z hz
    have hre : 0 < z.re := (by norm_num : (0 : ℝ) < 1/4).trans_le (hS z hz).1.1
    rw [energyZetaContinuation_order z hre (hS z hz).2] at h
    have hi : 0 ≤ energyLocalOrder riemannZeta z -
        energyLocalOrder riemannZeta (2*z) + energyLocalOrder energyArithmeticFactor z := by
      exact_mod_cast h
    omega
  have hsum : (∑ z ∈ S, (energyLocalOrder riemannZeta (2*z) : ℝ)) ≤
      ∑ z ∈ S, ((energyLocalOrder riemannZeta z : ℝ) +
        (energyLocalOrder energyArithmeticFactor z : ℝ)) :=
    Finset.sum_le_sum (fun z hz => by exact_mod_cast hpoint z hz)
  rw [Finset.sum_add_distrib] at hsum
  linarith [hlinear T hT]


/-! ## Finite zeta zero windows and their multiplicity comparison -/

/-- The closed rectangle containing the zero windows. -/
theorem energyZetaWindow_rectangle_compact (U : ℝ) :
    IsCompact (energyArithmeticStrip 0 1 U) := by
  have hc : IsClosed (energyArithmeticStrip 0 1 U) := by
    change IsClosed ({z : ℂ | 0 ≤ z.re} ∩ ({z : ℂ | z.re ≤ 1} ∩
      ({z : ℂ | 0 ≤ z.im} ∩ {z : ℂ | z.im ≤ U})))
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le Complex.continuous_im continuous_const)))
  apply (isCompact_closedBall (0 : ℂ) (1+U)).of_isClosed_subset hc
  intro z hz
  change 0 ≤ z.re ∧ z.re ≤ 1 ∧ 0 ≤ z.im ∧ z.im ≤ U at hz
  rw [Metric.mem_closedBall, dist_zero_right]
  have hn := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg hz.1, abs_of_nonneg hz.2.2.1] at hn
  linarith [hz.2.1, hz.2.2.2]

/-- Distinct zeta zero locations in the closed critical strip and
half-open positive height window (L,U]. -/
def energyZetaWindowSet (L U : ℝ) : Set ℂ :=
  {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ L < z.im ∧ z.im ≤ U ∧ riemannZeta z = 0}

theorem energyZetaWindowSet_finite (L U : ℝ) (hL : 0 ≤ L) :
    (energyZetaWindowSet L U).Finite := by
  apply ((energyZetaWindow_rectangle_compact U).inter_riemannZetaZeros_finite).subset
  intro z hz
  change 0 ≤ z.re ∧ z.re ≤ 1 ∧ L < z.im ∧ z.im ≤ U ∧ riemannZeta z = 0 at hz
  exact ⟨⟨hz.1,hz.2.1,hL.trans hz.2.2.1.le,hz.2.2.2.1⟩,
    mem_riemannZetaZeros.mpr hz.2.2.2.2⟩

noncomputable def energyZetaWindow (L U : ℝ) (hL : 0 ≤ L) : Finset ℂ :=
  (energyZetaWindowSet_finite L U hL).toFinset

theorem mem_energyZetaWindow (L U : ℝ) (hL : 0 ≤ L) (z : ℂ) :
    z ∈ energyZetaWindow L U hL ↔
      0 ≤ z.re ∧ z.re ≤ 1 ∧ L < z.im ∧ z.im ≤ U ∧ riemannZeta z = 0 := by
  unfold energyZetaWindow
  rw [Set.Finite.mem_toFinset]
  rfl

theorem energyZetaWindow_re_lt_one (L U : ℝ) (hL : 0 ≤ L) (z : ℂ)
    (hz : z ∈ energyZetaWindow L U hL) : z.re < 1 := by
  have hm := (mem_energyZetaWindow L U hL z).mp hz
  by_contra! h
  exact riemannZeta_ne_zero_of_one_le_re h hm.2.2.2.2

/-- Zeta's integer order is nonnegative at positive heights. -/
theorem energyZetaLocalOrder_nonneg (z : ℂ) (hz : 0 < z.im) :
    0 ≤ energyLocalOrder riemannZeta z := by
  have hn := (energyZeta_analytic_upper z hz).meromorphicOrderAt_nonneg
  have he := WithTop.coe_untop₀_of_ne_top (energyZeta_order_ne_top z hz)
  rw [← he] at hn
  unfold energyLocalOrder
  exact_mod_cast hn

theorem energyZetaLocalOrder_eq_zero_of_ne_zero (z : ℂ) (hz : 0 < z.im)
    (hn : riemannZeta z ≠ 0) : energyLocalOrder riemannZeta z = 0 := by
  have ha := energyZeta_analytic_upper z hz
  unfold energyLocalOrder
  rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr hn]
  simp

/-- Reflection in the critical line preserves height. -/
def energyZetaReflect (z : ℂ) : ℂ := ⟨1-z.re,z.im⟩

theorem energyZetaReflect_injective : Function.Injective energyZetaReflect := by
  intro z w h
  apply Complex.ext
  · have hr := congrArg Complex.re h
    change 1-z.re = 1-w.re at hr
    linarith
  · have hi := congrArg Complex.im h
    change z.im = w.im at hi
    exact hi

open scoped Classical in
/-- A finite collection with reflection symmetry has at least half its
multiplicity on the closed right side and at most half on the open left.
Symmetry of the locations and of the weights is an explicit premise. -/
theorem energyZetaWindow_half_counts (S : Finset ℂ) (w : ℂ → ℝ)
    (hn : ∀ z ∈ S, 0 ≤ w z)
    (hs : ∀ z ∈ S, z.re < 1/2 →
      energyZetaReflect z ∈ S ∧ w (energyZetaReflect z) = w z) :
    2 * (∑ z ∈ S.filter (fun z => z.re < 1/2), w z) ≤ ∑ z ∈ S, w z ∧
      (∑ z ∈ S, w z) ≤ 2 * (∑ z ∈ S.filter (fun z => 1/2 ≤ z.re), w z) := by
  classical
  let L := S.filter (fun z => z.re < 1/2)
  let R := S.filter (fun z => 1/2 ≤ z.re)
  have hsub : L.image energyZetaReflect ⊆ R := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    have hu' := Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨(hs u hu'.1 hu'.2).1,?_⟩
    change (1/2 : ℝ) ≤ 1-u.re
    linarith [hu'.2]
  have heq : (∑ z ∈ L.image energyZetaReflect, w z) = ∑ z ∈ L, w z := by
    rw [Finset.sum_image energyZetaReflect_injective.injOn]
    exact Finset.sum_congr rfl (fun z hz =>
      (hs z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2).2)
  have hle : (∑ z ∈ L, w z) ≤ ∑ z ∈ R, w z := by
    rw [← heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun z hz _ => hn z (Finset.mem_filter.mp hz).1)
  have htotal : (∑ z ∈ L, w z) + (∑ z ∈ R, w z) = ∑ z ∈ S, w z := by
    simpa only [L,R,not_lt] using
      Finset.sum_filter_add_sum_filter_not S (fun z => z.re < 1/2) w
  change 2 * (∑ z ∈ L, w z) ≤ ∑ z ∈ S, w z ∧
      (∑ z ∈ S, w z) ≤ 2 * (∑ z ∈ R, w z)
  constructor <;> linarith

/-- Window multiplicities, counted with analytic orders. -/
noncomputable def energyZetaWindowCount (L U : ℝ) (hL : 0 ≤ L) : ℝ :=
  ∑ z ∈ energyZetaWindow L U hL, (energyLocalOrder riemannZeta z : ℝ)

open scoped Classical in
/-- The actual zeta windows inherit the half-count inequalities from
reflection symmetry of zeta zeros with multiplicity. -/
theorem energyZetaWindowCount_half_counts (L U : ℝ) (hL : 0 ≤ L)
    (hsym : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → 0 < z.im → riemannZeta z = 0 →
      riemannZeta (energyZetaReflect z) = 0 ∧
        energyLocalOrder riemannZeta (energyZetaReflect z) =
          energyLocalOrder riemannZeta z) :
    2 * (∑ z ∈ (energyZetaWindow L U hL).filter (fun z => z.re < 1/2),
      (energyLocalOrder riemannZeta z : ℝ)) ≤ energyZetaWindowCount L U hL ∧
      energyZetaWindowCount L U hL ≤
        2 * (∑ z ∈ (energyZetaWindow L U hL).filter (fun z => 1/2 ≤ z.re),
          (energyLocalOrder riemannZeta z : ℝ)) := by
  classical
  apply energyZetaWindow_half_counts
  · intro z hz
    have hm := (mem_energyZetaWindow L U hL z).mp hz
    exact_mod_cast energyZetaLocalOrder_nonneg z (hL.trans_lt hm.2.2.1)
  · intro z hz _
    have hm := (mem_energyZetaWindow L U hL z).mp hz
    obtain ⟨hzero,hord⟩ := hsym z hm.1 hm.2.1 (hL.trans_lt hm.2.2.1) hm.2.2.2.2
    refine ⟨(mem_energyZetaWindow L U hL _).mpr ?_,by exact_mod_cast hord⟩
    change 0 ≤ 1-z.re ∧ 1-z.re ≤ 1 ∧ L < z.im ∧ z.im ≤ U ∧
      riemannZeta (energyZetaReflect z) = 0
    exact ⟨by linarith [hm.2.1],by linarith [hm.1],hm.2.2.1,hm.2.2.2.1,hzero⟩


/-! ## From dyadic zero windows to uncancelled poles -/

/-- Halving distinct right-half zeros preserves distinct locations. -/
theorem energyZetaHalf_injective : Function.Injective (fun z : ℂ => z/2) := by
  intro z w h
  calc
    z = 2*(z/2) := by ring
    _ = 2*(w/2) := congrArg (fun u : ℂ => 2*u) h
    _ = w := by ring

/-- Candidate pole locations obtained by halving the right-half zeta
zeros in the window (2T,4T]. -/
noncomputable def energyZetaCandidates (T : ℝ) (hT : 0 ≤ T) : Finset ℂ := by
  classical
  exact ((energyZetaWindow (2*T) (2*(2*T)) (by linarith)).filter
    (fun z => 1/2 ≤ z.re)).image (fun z => z/2)

theorem energyZetaCandidates_location (T : ℝ) (hT : 0 ≤ T) (z : ℂ)
    (hz : z ∈ energyZetaCandidates T hT) :
    (1/4 : ℝ) ≤ z.re ∧ z.re < 1/2 ∧ T < z.im ∧ z.im ≤ 2*T := by
  classical
  unfold energyZetaCandidates at hz
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
  have hw' := Finset.mem_filter.mp hw
  have hm := (mem_energyZetaWindow (2*T) (2*(2*T)) (by linarith) w).mp hw'.1
  have hr := energyZetaWindow_re_lt_one (2*T) (2*(2*T)) (by linarith) w hw'.1
  have he : 2*(w/2) = w := by ring
  have hre := congrArg Complex.re he
  have him := congrArg Complex.im he
  rw [two_mul, Complex.add_re] at hre
  rw [two_mul, Complex.add_im] at him
  exact ⟨by linarith [hw'.2],by linarith,by linarith [hm.2.2.1],
    by linarith [hm.2.2.2.1]⟩

open scoped Classical in
/-- The denominator multiplicity on the candidate set is exactly
the multiplicity of the right-half zeros of the higher window. -/
theorem energyZetaCandidates_denominator_count (T : ℝ) (hT : 0 ≤ T) :
    (∑ z ∈ energyZetaCandidates T hT, (energyLocalOrder riemannZeta (2*z) : ℝ)) =
      ∑ w ∈ (energyZetaWindow (2*T) (2*(2*T)) (by linarith)).filter
        (fun z => 1/2 ≤ z.re), (energyLocalOrder riemannZeta w : ℝ) := by
  classical
  unfold energyZetaCandidates
  rw [Finset.sum_image energyZetaHalf_injective.injOn]
  apply Finset.sum_congr rfl
  intro w _
  rw [show 2*(w/2 : ℂ) = w by ring]

open scoped Classical in
/-- Only zeros in the open left half of the lower window can
contribute to the numerator multiplicity on the candidate set. -/
theorem energyZetaCandidates_numerator_le (T : ℝ) (hT : 0 ≤ T) :
    (∑ z ∈ energyZetaCandidates T hT, (energyLocalOrder riemannZeta z : ℝ)) ≤
      ∑ z ∈ (energyZetaWindow T (2*T) hT).filter (fun z => z.re < 1/2),
        (energyLocalOrder riemannZeta z : ℝ) := by
  classical
  let S := energyZetaCandidates T hT
  let L := (energyZetaWindow T (2*T) hT).filter (fun z => z.re < 1/2)
  let w : ℂ → ℝ := fun z => energyLocalOrder riemannZeta z
  have heq : (∑ z ∈ S ∩ L, w z) = ∑ z ∈ S, w z := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro z hz hnot
    have hl := energyZetaCandidates_location T hT z hz
    have hn : riemannZeta z ≠ 0 := by
      intro hzero
      apply hnot
      refine Finset.mem_inter.mpr ⟨hz,Finset.mem_filter.mpr ⟨?_,hl.2.1⟩⟩
      exact (mem_energyZetaWindow T (2*T) hT z).mpr
        ⟨by linarith [hl.1],by linarith [hl.2.1],hl.2.2.1,hl.2.2.2,hzero⟩
    have hzero := energyZetaLocalOrder_eq_zero_of_ne_zero z (hT.trans_lt hl.2.2.1) hn
    simp [w,hzero]
  change (∑ z ∈ S, w z) ≤ ∑ z ∈ L, w z
  rw [← heq]
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
  intro z hz _
  have hm := (mem_energyZetaWindow T (2*T) hT z).mp (Finset.mem_filter.mp hz).1
  change 0 ≤ (energyLocalOrder riemannZeta z : ℝ)
  exact_mod_cast energyZetaLocalOrder_nonneg z (hT.trans_lt hm.2.2.1)

/-- The reflection hypothesis, stated with the actual local orders. -/
def energyZetaMultiplicitySymmetry : Prop :=
  ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → 0 < z.im → riemannZeta z = 0 →
    riemannZeta (energyZetaReflect z) = 0 ∧
      energyLocalOrder riemannZeta (energyZetaReflect z) =
        energyLocalOrder riemannZeta z

/-- A surplus between the full counts in consecutive dyadic windows,
together with multiplicity symmetry, gives an uncancelled pole. -/
theorem energyZetaContinuation_pole_of_dyadic_gap
    (hsym : energyZetaMultiplicitySymmetry) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ) (hT : 0 ≤ T),
      energyZetaWindowCount T (2*T) hT + 2*C*(2*T+1) <
        energyZetaWindowCount (2*T) (2*(2*T)) (by linarith) →
      ∃ z : ℂ, (1/4 : ℝ) ≤ z.re ∧ z.re < 1/2 ∧ T < z.im ∧
        z.im ≤ 2*T ∧ meromorphicOrderAt energyZetaContinuation z < 0 := by
  classical
  obtain ⟨C,hC,hcriterion⟩ := energyZetaContinuation_pole_of_count_gap
  refine ⟨C,hC,?_⟩
  intro T hT hgap
  let S := energyZetaCandidates T hT
  have hS : ∀ z ∈ S, z ∈ energyArithmeticStrip (1/4) (1/2) (2*T) ∧ 0 < z.im := by
    intro z hz
    have hl := energyZetaCandidates_location T hT z hz
    exact ⟨⟨hl.1,hl.2.1.le,hT.trans hl.2.2.1.le,hl.2.2.2⟩,
      hT.trans_lt hl.2.2.1⟩
  have hlow := (energyZetaWindowCount_half_counts T (2*T) hT hsym).1
  have hhigh := (energyZetaWindowCount_half_counts (2*T) (2*(2*T))
    (by linarith) hsym).2
  have hnum := energyZetaCandidates_numerator_le T hT
  have hden := energyZetaCandidates_denominator_count T hT
  have hg : (∑ z ∈ S, (energyLocalOrder riemannZeta z : ℝ)) + C*(2*T+1) <
      ∑ z ∈ S, (energyLocalOrder riemannZeta (2*z) : ℝ) := by
    dsimp only [S]
    linarith
  obtain ⟨z,hz,hpole⟩ := hcriterion (2*T) S (by linarith) hS hg
  have hl := energyZetaCandidates_location T hT z hz
  exact ⟨z,hl.1,hl.2.1,hl.2.2.1,hl.2.2.2,hpole⟩

/-- The leading dyadic-window asymptotic needed from Riemann--von
Mangoldt. A linear error is sufficient; the full logarithmic error
bound is not needed by this implication. -/
def energyZetaDyadicAsymptotic : Prop :=
  ∃ A B T₀ : ℝ, 0 < A ∧ 0 ≤ B ∧ 1 ≤ T₀ ∧
    ∀ (T : ℝ) (hT : 0 ≤ T), T₀ ≤ T →
      |energyZetaWindowCount T (2*T) hT - A*T*Real.log T| ≤ B*T

/-- The leading dyadic asymptotic supplies a count surplus dominating
any prescribed linear budget at all sufficiently large heights. -/
theorem energyZetaDyadicAsymptotic_gap (h : energyZetaDyadicAsymptotic)
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ T₁ : ℝ, 1 ≤ T₁ ∧ ∀ (T : ℝ) (hT : 0 ≤ T), T₁ ≤ T →
      energyZetaWindowCount T (2*T) hT + 2*C*(2*T+1) <
        energyZetaWindowCount (2*T) (2*(2*T)) (by linarith) := by
  obtain ⟨A,B,T₀,hA,hB,hT₀,hest⟩ := h
  let q : ℝ := (3*B+6*C+1)/A
  let T₁ : ℝ := max T₀ (Real.exp q)
  have h1 : 1 ≤ T₁ := hT₀.trans (le_max_left _ _)
  refine ⟨T₁,h1,?_⟩
  intro T hT hlarge
  have hT1 : 1 ≤ T := h1.trans hlarge
  have hTp : 0 < T := by linarith
  have hbase : T₀ ≤ T := (le_max_left _ _).trans hlarge
  have hbase2 : T₀ ≤ 2*T := by linarith
  have hlog : q ≤ Real.log T := by
    have ht : Real.exp q ≤ T := (le_max_right _ _).trans hlarge
    have hh := Real.log_le_log (Real.exp_pos q) ht
    rwa [Real.log_exp] at hh
  have hAlog : 3*B+6*C+1 ≤ A*Real.log T := by
    dsimp [q] at hlog
    have hh := (div_le_iff₀ hA).mp hlog
    linarith
  have hlog2 : Real.log T ≤ Real.log (2*T) :=
    Real.log_le_log hTp (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ A*(2*T) by positivity)
  have hmul2 := mul_le_mul_of_nonneg_right hAlog hT
  have hbudget : 0 ≤ 2*C*(T-1) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hT1)
  have hlo := (abs_le.mp (hest T hT hbase)).2
  have hhi := (abs_le.mp (hest (2*T) (by linarith) hbase2)).1
  nlinarith

/-- Conditional only on the two explicit analytic zero-counting
inputs, there are genuine poles in the target strip at arbitrarily
large positive heights. -/
theorem energyZetaContinuation_unbounded_poles_of_zeta_inputs
    (hsym : energyZetaMultiplicitySymmetry) (hcount : energyZetaDyadicAsymptotic) :
    ∀ H : ℝ, ∃ z : ℂ, (1/4 : ℝ) ≤ z.re ∧ z.re < 1/2 ∧ H < z.im ∧
      meromorphicOrderAt energyZetaContinuation z < 0 := by
  obtain ⟨C,hC,hpole⟩ := energyZetaContinuation_pole_of_dyadic_gap hsym
  obtain ⟨T₁,hT₁,hgap⟩ := energyZetaDyadicAsymptotic_gap hcount C hC
  intro H
  let T := max T₁ H
  have ht : T₁ ≤ T := le_max_left _ _
  have hT : 0 ≤ T := by linarith
  obtain ⟨z,hr,hr',hi,_,hp⟩ := hpole T hT (hgap T hT ht)
  exact ⟨z,hr,hr',(le_max_right T₁ H).trans_lt hi,hp⟩


/-! ## Transport of local orders by the functional equation -/

/-- The multiplier in Mathlib's uncompleted zeta functional equation. -/
noncomputable def energyZetaFunctionalFactor (z : ℂ) : ℂ :=
  2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z *
    Complex.cos ((Real.pi : ℂ)*z/2)

theorem energyZeta_two_pi_ne_zero : (2*(Real.pi : ℂ)) ≠ 0 :=
  mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

/-- Positive height avoids all nonpositive integer Gamma singularities. -/
theorem energyZeta_ne_neg_nat_of_im_pos (z : ℂ) (hz : 0 < z.im) :
    ∀ n : ℕ, z ≠ -(n : ℂ) := by
  intro n he
  rw [he, Complex.neg_im, Complex.natCast_im, neg_zero] at hz
  exact (lt_irrefl 0) hz

theorem energyZeta_ne_one_of_im_pos (z : ℂ) (hz : 0 < z.im) : z ≠ 1 := by
  intro he
  rw [he, Complex.one_im] at hz
  exact (lt_irrefl 0) hz

/-- The functional multiplier does not vanish at positive height.
The zeros of cosine and the exceptional Gamma arguments are real. -/
theorem energyZetaFunctionalFactor_ne_zero (z : ℂ) (hz : 0 < z.im) :
    energyZetaFunctionalFactor z ≠ 0 := by
  have hp : (2*(Real.pi : ℂ)) ^ (-z) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero energyZeta_two_pi_ne_zero]
    exact Complex.exp_ne_zero _
  have hg : Complex.Gamma z ≠ 0 :=
    Complex.Gamma_ne_zero (energyZeta_ne_neg_nat_of_im_pos z hz)
  have hc : Complex.cos ((Real.pi : ℂ)*z/2) ≠ 0 := by
    intro he
    obtain ⟨k,hk⟩ := Complex.cos_eq_zero_iff.mp he
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hmul : (Real.pi : ℂ)*z = (Real.pi : ℂ)*(2*(k : ℂ)+1) := by
      linear_combination (2 : ℂ)*hk
    have hval : z = ((2*k+1 : ℤ) : ℂ) := by
      rw [mul_left_cancel₀ hπ hmul]
      push_cast
      ring
    rw [hval, Complex.intCast_im] at hz
    exact (lt_irrefl 0) hz
  unfold energyZetaFunctionalFactor
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp) hg) hc

/-- The multiplier is analytic throughout the upper half-plane. -/
theorem energyZetaFunctionalFactor_analyticAt (z : ℂ) (hz : 0 < z.im) :
    AnalyticAt ℂ energyZetaFunctionalFactor z := by
  have hp : AnalyticAt ℂ (fun w : ℂ => (2*(Real.pi : ℂ)) ^ (-w)) z := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards with w
    exact (differentiableAt_id.neg).const_cpow (Or.inl energyZeta_two_pi_ne_zero)
  have hg : AnalyticAt ℂ Complex.Gamma z := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    have hopen : IsOpen {w : ℂ | 0 < w.im} :=
      isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact Complex.differentiableAt_Gamma w (energyZeta_ne_neg_nat_of_im_pos w hw)
  have hc : AnalyticAt ℂ (fun w : ℂ => Complex.cos ((Real.pi : ℂ)*w/2)) z := by
    have hl : AnalyticAt ℂ (fun w : ℂ => (Real.pi : ℂ)*w/2) z := by fun_prop
    exact Complex.analyticAt_cos.comp hl
  have h2 : AnalyticAt ℂ (fun w : ℂ => 2 * (2*(Real.pi : ℂ)) ^ (-w)) z :=
    analyticAt_const.mul hp
  exact (h2.mul hg).mul hc

theorem energyZeta_functionalEquation (z : ℂ) (hz : 0 < z.im) :
    riemannZeta (1-z) = energyZetaFunctionalFactor z * riemannZeta z := by
  rw [riemannZeta_one_sub (energyZeta_ne_neg_nat_of_im_pos z hz)
    (energyZeta_ne_one_of_im_pos z hz)]
  unfold energyZetaFunctionalFactor
  ring

/-- The holomorphic substitution w ↦ 1-w and the nonvanishing
functional multiplier preserve the meromorphic local order. -/
theorem energyZeta_order_one_sub (z : ℂ) (hz : 0 < z.im) :
    meromorphicOrderAt riemannZeta (1-z) = meromorphicOrderAt riemannZeta z := by
  have hmap : AnalyticAt ℂ (fun w : ℂ => 1-w) z := by fun_prop
  have hd : HasDerivAt (fun w : ℂ => 1-w) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
  have horder := meromorphicOrderAt_comp_of_deriv_ne_zero
    (f := riemannZeta) hmap (by rw [hd.deriv]; norm_num)
  have hlocal : (riemannZeta ∘ (fun w : ℂ => 1-w)) =ᶠ[nhds z]
      (energyZetaFunctionalFactor * riemannZeta) := by
    have hopen : IsOpen {w : ℂ | 0 < w.im} :=
      isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact energyZeta_functionalEquation w hw
  have hpunct : (riemannZeta ∘ (fun w : ℂ => 1-w)) =ᶠ[nhdsWithin z {z}ᶜ]
      (energyZetaFunctionalFactor * riemannZeta) :=
    hlocal.filter_mono nhdsWithin_le_nhds
  calc
    meromorphicOrderAt riemannZeta (1-z) =
        meromorphicOrderAt (riemannZeta ∘ (fun w : ℂ => 1-w)) z := horder.symm
    _ = meromorphicOrderAt (energyZetaFunctionalFactor * riemannZeta) z :=
      meromorphicOrderAt_congr hpunct
    _ = meromorphicOrderAt riemannZeta z :=
      meromorphicOrderAt_mul_of_ne_zero (energyZetaFunctionalFactor_analyticAt z hz)
        (energyZetaFunctionalFactor_ne_zero z hz)


/-! ## Conjugation symmetry and reflection in the critical line

Proof strategy informed by Zeta23/ZetaReflect.lean (Anthropic, PBC,
Copyright 2026, Apache-2.0), archived at commit
cec57f919ccf34e5fa5372b4ba332f7c848bbb6e.
The lemmas below are adapted to Mathlib's meromorphic order and to
our closed-strip windows. No Zeta23 module is imported.
-/

open scoped ComplexConjugate

/-- Schwarz symmetry in the half-plane of absolute convergence. -/
theorem energyZeta_conj_right (z : ℂ) (hz : 1 < z.re) :
    conj (riemannZeta (conj z)) = riemannZeta z := by
  have hz' : 1 < (conj z).re := by simpa only [Complex.conj_re] using hz
  rw [zeta_eq_tsum_one_div_nat_cpow hz', zeta_eq_tsum_one_div_nat_cpow hz]
  change star (∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ (conj z)) = _
  rw [tsum_star]
  apply tsum_congr
  intro n
  have harg : (n : ℂ).arg ≠ Real.pi := by
    rw [Complex.natCast_arg]
    exact Ne.symm Real.pi_ne_zero
  have hp := Complex.cpow_conj (n : ℂ) z harg
  rw [Complex.conj_natCast] at hp
  rw [star_div₀, star_one, hp]
  simp

theorem energyZeta_conj_ne_one (z : ℂ) (hz : z ≠ 1) : conj z ≠ 1 := by
  intro he
  have hc := congrArg (starRingEnd ℂ) he
  simp only [Complex.conj_conj, map_one] at hc
  exact hz hc

/-- The identity theorem extends Schwarz symmetry away from the pole. -/
theorem energyZeta_conj (z : ℂ) (hz : z ≠ 1) :
    riemannZeta (conj z) = conj (riemannZeta z) := by
  let U : Set ℂ := ({(1 : ℂ)}ᶜ)
  have hc : IsPreconnected U := by
    apply (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have ha : AnalyticOnNhd ℂ (fun w : ℂ => conj (riemannZeta (conj w))) U := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_compl_singleton
    intro w hw
    have hw' : w ≠ 1 := by simpa [U] using hw
    have hd := (differentiableAt_riemannZeta (energyZeta_conj_ne_one w hw')).conj_conj
    rw [Complex.conj_conj] at hd
    exact hd.differentiableWithinAt
  have h2 : (2 : ℂ) ∈ U := by
    change (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ)
    simp
  have he : (fun w : ℂ => conj (riemannZeta (conj w))) =ᶠ[nhds (2 : ℂ)]
      riemannZeta := by
    have hopen : IsOpen {w : ℂ | 1 < w.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {w : ℂ | 1 < w.re} := by norm_num
    filter_upwards [hopen.mem_nhds hmem] with w hw
    exact energyZeta_conj_right w hw
  have hEq := ha.eqOn_of_preconnected_of_eventuallyEq
    analyticOn_riemannZeta hc h2 he
  have hval : conj (riemannZeta (conj z)) = riemannZeta z := hEq (by simpa [U] using hz)
  calc
    riemannZeta (conj z) = conj (conj (riemannZeta (conj z))) :=
      (Complex.conj_conj _).symm
    _ = conj (riemannZeta z) := by rw [hval]

theorem energyConj_tendsto (z : ℂ) :
    Filter.Tendsto (fun w : ℂ => conj w) (nhds (conj z)) (nhds z) := by
  have h := Complex.continuous_conj.tendsto (conj z)
  rwa [Complex.conj_conj] at h

/-- Double conjugation transports analyticity. -/
theorem energyAnalyticAt_conj_conj (f : ℂ → ℂ) (z : ℂ) (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun w : ℂ => conj (f (conj w))) (conj z) := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at hf ⊢
  filter_upwards [(energyConj_tendsto z).eventually hf] with w hw
  have hd := hw.conj_conj
  rw [Complex.conj_conj] at hd
  exact hd

/-- Conjugating a local analytic factorization leaves its integer
vanishing exponent unchanged. This includes the identically-zero case. -/
theorem energyAnalyticOrderAt_conj_conj (f : ℂ → ℂ) (z : ℂ) (hf : AnalyticAt ℂ f z) :
    analyticOrderAt (fun w : ℂ => conj (f (conj w))) (conj z) = analyticOrderAt f z := by
  by_cases ht : analyticOrderAt f z = ⊤
  · rw [ht, analyticOrderAt_eq_top]
    filter_upwards [(energyConj_tendsto z).eventually (analyticOrderAt_eq_top.mp ht)] with w hw
    simp [hw]
  · obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp ht
    have he : analyticOrderAt f z = (n : ℕ∞) := hn.symm
    obtain ⟨g,hg,hgne,hfac⟩ := hf.analyticOrderAt_eq_natCast.mp he
    rw [he, (energyAnalyticAt_conj_conj f z hf).analyticOrderAt_eq_natCast]
    refine ⟨fun w => conj (g (conj w)),energyAnalyticAt_conj_conj g z hg,by simpa using hgne,?_⟩
    filter_upwards [(energyConj_tendsto z).eventually hfac] with w hw
    change conj (f (conj w)) = (w-conj z)^n • conj (g (conj w))
    rw [hw]
    simp only [smul_eq_mul, map_mul, map_pow, map_sub, Complex.conj_conj]

/-- The zeta analytic order is invariant under conjugation. -/
theorem energyZeta_analyticOrder_conj (z : ℂ) (hz : z ≠ 1) :
    analyticOrderAt riemannZeta (conj z) = analyticOrderAt riemannZeta z := by
  have ha : AnalyticAt ℂ riemannZeta z := analyticOn_riemannZeta z (by simpa using hz)
  have hn := energyZeta_conj_ne_one z hz
  have he : (fun w : ℂ => conj (riemannZeta (conj w))) =ᶠ[nhds (conj z)] riemannZeta := by
    filter_upwards [isOpen_compl_singleton.mem_nhds
      (by simpa using hn : conj z ∈ ({(1 : ℂ)}ᶜ : Set ℂ))] with w hw
    rw [energyZeta_conj w (by simpa using hw), Complex.conj_conj]
  exact (analyticOrderAt_congr he).symm.trans (energyAnalyticOrderAt_conj_conj riemannZeta z ha)

/-- Meromorphic orders agree as well, because both germs are analytic. -/
theorem energyZeta_order_conj (z : ℂ) (hz : z ≠ 1) :
    meromorphicOrderAt riemannZeta (conj z) = meromorphicOrderAt riemannZeta z := by
  have ha : AnalyticAt ℂ riemannZeta z := analyticOn_riemannZeta z (by simpa using hz)
  have hb : AnalyticAt ℂ riemannZeta (conj z) :=
    analyticOn_riemannZeta (conj z) (by simpa using energyZeta_conj_ne_one z hz)
  rw [hb.meromorphicOrderAt_eq, ha.meromorphicOrderAt_eq, energyZeta_analyticOrder_conj z hz]

theorem energyZetaReflect_eq_conj_one_sub (z : ℂ) :
    energyZetaReflect z = conj (1-z) := by
  apply Complex.ext
  · simp [energyZetaReflect, Complex.sub_re]
  · simp [energyZetaReflect, Complex.sub_im]

/-- Unconditional multiplicity symmetry of the actual zeta zero windows,
including any possible boundary location. -/
theorem energyZetaMultiplicitySymmetry_proved : energyZetaMultiplicitySymmetry := by
  intro z _ _ hz hzero
  have hn : (1 : ℂ)-z ≠ 1 := by
    intro he
    have hi := congrArg Complex.im he
    rw [Complex.sub_im, Complex.one_im] at hi
    linarith
  constructor
  · rw [energyZetaReflect_eq_conj_one_sub, energyZeta_conj (1-z) hn,
      energyZeta_functionalEquation z hz, hzero]
    simp
  · unfold energyLocalOrder
    rw [energyZetaReflect_eq_conj_one_sub, energyZeta_order_conj (1-z) hn,
      energyZeta_order_one_sub z hz]

/-- Only the leading dyadic count remains as a premise for unbounded poles. -/
theorem energyZetaContinuation_unbounded_poles_of_count
    (hcount : energyZetaDyadicAsymptotic) :
    ∀ H : ℝ, ∃ z : ℂ, (1/4 : ℝ) ≤ z.re ∧ z.re < 1/2 ∧ H < z.im ∧
      meromorphicOrderAt energyZetaContinuation z < 0 :=
  energyZetaContinuation_unbounded_poles_of_zeta_inputs
    energyZetaMultiplicitySymmetry_proved hcount


/-! ## Compatibility with the classical open-strip zero count -/

/-- The left boundary also contains no positive-height zeros,
by the proved reflection and nonvanishing on the right boundary. -/
theorem energyZetaWindow_re_pos (L U : ℝ) (hL : 0 ≤ L) (z : ℂ)
    (hz : z ∈ energyZetaWindow L U hL) : 0 < z.re := by
  have hm := (mem_energyZetaWindow L U hL z).mp hz
  by_contra! h
  have hs := (energyZetaMultiplicitySymmetry_proved z hm.1 hm.2.1
    (hL.trans_lt hm.2.2.1) hm.2.2.2.2).1
  have hr : 1 ≤ (energyZetaReflect z).re := by
    change 1 ≤ 1-z.re
    linarith
  exact riemannZeta_ne_zero_of_one_le_re hr hs

/-- The window defined with closed real-part bounds equals the usual
open-strip window at nonnegative lower heights. -/
theorem energyZetaWindowSet_eq_open (L U : ℝ) (hL : 0 ≤ L) :
    energyZetaWindowSet L U =
      {z : ℂ | riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ L < z.im ∧ z.im ≤ U} := by
  ext z
  change (0 ≤ z.re ∧ z.re ≤ 1 ∧ L < z.im ∧ z.im ≤ U ∧ riemannZeta z = 0) ↔ _
  constructor
  · intro hm
    have hz := (mem_energyZetaWindow L U hL z).mpr hm
    exact ⟨hm.2.2.2.2,energyZetaWindow_re_pos L U hL z hz,
      energyZetaWindow_re_lt_one L U hL z hz,hm.2.2.1,hm.2.2.2.1⟩
  · rintro ⟨hz,hr,hr',hi,hi'⟩
    exact ⟨hr.le,hr'.le,hi,hi',hz⟩

/-- At positive height the integer meromorphic order agrees with
the natural analytic multiplicity used in classical zero counts. -/
theorem energyZetaLocalOrder_eq_analyticOrder_toNat (z : ℂ) (hz : 0 < z.im) :
    energyLocalOrder riemannZeta z = ((analyticOrderAt riemannZeta z).toNat : ℤ) := by
  have ha := energyZeta_analytic_upper z hz
  have ht : analyticOrderAt riemannZeta z ≠ ⊤ := by
    intro he
    have hn := energyZeta_order_ne_top z hz
    rw [ha.meromorphicOrderAt_eq, he, ENat.map_top] at hn
    exact hn rfl
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp ht
  unfold energyLocalOrder
  rw [ha.meromorphicOrderAt_eq, ← hn, ENat.map_natCast]
  simp

/-- Exact agreement with the natural multiplicity sum over the open
critical strip. This is the interface for a classical zero-count theorem. -/
theorem energyZetaWindowCount_eq_open_finsum (L U : ℝ) (hL : 0 ≤ L) :
    energyZetaWindowCount L U hL =
      ((∑ᶠ z ∈ {z : ℂ | riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧
        L < z.im ∧ z.im ≤ U}, (analyticOrderAt riemannZeta z).toNat) : ℝ) := by
  classical
  rw [← energyZetaWindowSet_eq_open L U hL]
  rw [finsum_mem_eq_finite_toFinset_sum _ (energyZetaWindowSet_finite L U hL)]
  unfold energyZetaWindowCount
  push_cast
  change (∑ z ∈ energyZetaWindow L U hL, (energyLocalOrder riemannZeta z : ℝ)) =
    ∑ z ∈ energyZetaWindow L U hL, ((analyticOrderAt riemannZeta z).toNat : ℝ)
  apply Finset.sum_congr rfl
  intro z hz
  have hm := (mem_energyZetaWindow L U hL z).mp hz
  exact_mod_cast energyZetaLocalOrder_eq_analyticOrder_toNat z (hL.trans_lt hm.2.2.1)

/-- A logarithmic-error dyadic estimate with a fixed constant in
the logarithm implies the weaker leading asymptotic needed here. -/
theorem energyZetaDyadicAsymptotic_of_log_error
    (A k C T₀ : ℝ) (hA : 0 < A)
    (hest : ∀ (T : ℝ) (hT : 0 ≤ T), T₀ ≤ T →
      |energyZetaWindowCount T (2*T) hT - A*T*(Real.log T+k)| ≤ C*Real.log T) :
    energyZetaDyadicAsymptotic := by
  refine ⟨A,(abs C)+A*(abs k),max T₀ 1,hA,by positivity,le_max_right _ _,?_⟩
  intro T hT hlarge
  have hbase : T₀ ≤ T := (le_max_left _ _).trans hlarge
  have h1 : 1 ≤ T := (le_max_right T₀ (1 : ℝ)).trans hlarge
  have hlog := Real.log_nonneg h1
  have hlogle := Real.log_le_self hT
  have hC : C*Real.log T ≤ (abs C)*T :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) hlog).trans
      (mul_le_mul_of_nonneg_left hlogle (abs_nonneg C))
  have he : energyZetaWindowCount T (2*T) hT - A*T*Real.log T =
      (energyZetaWindowCount T (2*T) hT - A*T*(Real.log T+k)) + A*T*k := by ring
  rw [he]
  calc
    |(energyZetaWindowCount T (2*T) hT - A*T*(Real.log T+k)) + A*T*k| ≤
        |energyZetaWindowCount T (2*T) hT - A*T*(Real.log T+k)| + |A*T*k| :=
      abs_add_le _ _
    _ ≤ (abs C)*T + |A*T*k| := add_le_add ((hest T hT hbase).trans hC) (le_refl _)
    _ = ((abs C)+A*(abs k))*T := by
      rw [abs_mul, abs_mul, abs_of_pos hA, abs_of_nonneg hT]
      ring


/-! ## Exact interface for the classical dyadic Riemann--von Mangoldt estimate -/

/-- The classical natural multiplicity count on the half-open height window. -/
noncomputable def energyZetaClassicalCount (L U : ℝ) : ℕ :=
  ∑ᶠ z ∈ {z : ℂ | riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧
    L < z.im ∧ z.im ≤ U}, (analyticOrderAt riemannZeta z).toNat

theorem energyZetaWindowCount_eq_classical (L U : ℝ) (hL : 0 ≤ L) :
    energyZetaWindowCount L U hL = (energyZetaClassicalCount L U : ℝ) := by
  classical
  unfold energyZetaClassicalCount
  rw [← energyZetaWindowSet_eq_open L U hL]
  rw [finsum_mem_eq_finite_toFinset_sum _ (energyZetaWindowSet_finite L U hL)]
  unfold energyZetaWindowCount
  push_cast
  change (∑ z ∈ energyZetaWindow L U hL, (energyLocalOrder riemannZeta z : ℝ)) =
    ∑ z ∈ energyZetaWindow L U hL, ((analyticOrderAt riemannZeta z).toNat : ℝ)
  apply Finset.sum_congr rfl
  intro z hz
  have hm := (mem_energyZetaWindow L U hL z).mp hz
  exact_mod_cast energyZetaLocalOrder_eq_analyticOrder_toNat z (hL.trans_lt hm.2.2.1)

/-- The precise classical dyadic estimate implies our leading asymptotic.
Its hypothesis is a theorem-shaped interface, not an additional foundation. -/
theorem energyZetaDyadicAsymptotic_of_classical_RvM
    (hRvM : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(energyZetaClassicalCount T (2*T) : ℝ) -
        T / (2*Real.pi) * (Real.log (T/(2*Real.pi)) + 2*Real.log 2 - 1)| ≤
        C*Real.log T) :
    energyZetaDyadicAsymptotic := by
  obtain ⟨C,T₀,hest⟩ := hRvM
  have hp : 0 < 2*Real.pi := by positivity
  apply energyZetaDyadicAsymptotic_of_log_error
    (1/(2*Real.pi)) (-Real.log (2*Real.pi)+2*Real.log 2-1) C (max T₀ 1)
    (by positivity)
  intro T hT hlarge
  have hbase : T₀ ≤ T := (le_max_left _ _).trans hlarge
  have h1 : 1 ≤ T := (le_max_right T₀ (1 : ℝ)).trans hlarge
  have hpos : 0 < T := by linarith
  have hm := hest T hbase
  rw [← energyZetaWindowCount_eq_classical T (2*T) hT] at hm
  have he : T / (2*Real.pi) * (Real.log (T/(2*Real.pi)) + 2*Real.log 2 - 1) =
      (1/(2*Real.pi))*T*(Real.log T+(-Real.log (2*Real.pi)+2*Real.log 2-1)) := by
    rw [Real.log_div hpos.ne' hp.ne']
    ring
  rwa [he] at hm

/-- The classical dyadic estimate alone implies unbounded genuine poles
of the energy quotient in the target strip. -/
theorem energyZetaContinuation_unbounded_poles_of_classical_RvM
    (hRvM : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(energyZetaClassicalCount T (2*T) : ℝ) -
        T / (2*Real.pi) * (Real.log (T/(2*Real.pi)) + 2*Real.log 2 - 1)| ≤
        C*Real.log T) :
    ∀ H : ℝ, ∃ z : ℂ, (1/4 : ℝ) ≤ z.re ∧ z.re < 1/2 ∧ H < z.im ∧
      meromorphicOrderAt energyZetaContinuation z < 0 :=
  energyZetaContinuation_unbounded_poles_of_count
    (energyZetaDyadicAsymptotic_of_classical_RvM hRvM)

/-- Public definition equation for the classical count, including the
precise window and natural analytic multiplicities. -/
theorem energyZetaClassicalCount_eq_finsum (L U : ℝ) :
    energyZetaClassicalCount L U =
      ∑ᶠ z ∈ {z : ℂ | riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧
        L < z.im ∧ z.im ≤ U}, (analyticOrderAt riemannZeta z).toNat := by
  rfl


/-! ## Growth of the averaged energy remainder -/

/-- The square-root energy error follows from the verified variance
bound and the uniformly bounded harmonic correction. -/
theorem scaledGcdEnergy_sub_linear_le (B : ℕ) :
    |scaledGcdEnergy B - varianceDensity * (B : ℝ)| ≤
      (8 * gcdEnergyMajorantTotal / 12) * Real.sqrt (B : ℝ) + 2 / 3 := by
  have hv := periodicVariance_sub_density_le B B.factorial
    (Nat.factorial_pos B)
    (fun d hd => Nat.dvd_factorial (Finset.mem_Icc.mp hd).1
      (Finset.mem_Icc.mp hd).2)
  change |canonicalVariance B - varianceDensity * (B : ℝ)| ≤ _ at hv
  rw [show (8 * Real.sqrt (B : ℝ) * gcdEnergyMajorantTotal + 4) / 12 =
    (8 * gcdEnergyMajorantTotal / 12) * Real.sqrt (B : ℝ) + 1 / 3 by ring] at hv
  have he := scaledEnergy_sub_canonicalVariance B
  have hh := varianceHarmonicCorrection_sq_le_four B
  have hn := sq_nonneg (varianceHarmonicCorrection B)
  rw [abs_le] at hv ⊢
  constructor <;> linarith [hv.1, hv.2]

/-- A uniform error on a finite real cutoff interval, including the
loss from replacing the real argument by its natural floor. -/
theorem scaledGcdEnergy_floor_sub_linear_le (X t : ℝ)
    (ht : 0 ≤ t) (htX : t ≤ X) :
    |scaledGcdEnergy (Nat.floor t) - varianceDensity * t| ≤
      (8 * gcdEnergyMajorantTotal / 12) * Real.sqrt X + 2 / 3 + varianceDensity := by
  have hfloor := Nat.floor_le ht
  have hlt := Nat.lt_floor_add_one t
  have hk : 0 ≤ 8 * gcdEnergyMajorantTotal / 12 := by
    exact div_nonneg (mul_nonneg (by norm_num) gcdEnergyMajorantTotal_nonneg) (by norm_num)
  have hc := varianceDensity_pos
  have hroot := Real.sqrt_le_sqrt (hfloor.trans htX)
  have hm := mul_le_mul_of_nonneg_left hroot hk
  have hdiff : 0 ≤ varianceDensity * (t - (Nat.floor t : ℝ)) :=
    mul_nonneg hc.le (sub_nonneg.mpr hfloor)
  have hdiff' : varianceDensity * (t - (Nat.floor t : ℝ)) ≤ varianceDensity := by
    calc
      _ ≤ varianceDensity * 1 := mul_le_mul_of_nonneg_left (by linarith) hc.le
      _ = _ := mul_one _
  have h := scaledGcdEnergy_sub_linear_le (Nat.floor t)
  rw [abs_le] at h ⊢
  have he : scaledGcdEnergy (Nat.floor t) - varianceDensity * t =
    scaledGcdEnergy (Nat.floor t) - varianceDensity * (Nat.floor t : ℝ) -
      varianceDensity * (t - (Nat.floor t : ℝ)) := by ring
  constructor <;> linarith [h.1, h.2]

/-- The averaged energy remainder has the inherited square-root
growth bound. This does not claim a matching upper bound at exponent
one quarter. -/
theorem averagedEnergyRemainder_growth (X : ℝ) (hX : 0 < X) :
    |averagedEnergyRemainder X| ≤
      (8 * gcdEnergyMajorantTotal / 12) * Real.sqrt X + 2 / 3 + varianceDensity := by
  let f : ℝ → ℝ := fun t => scaledGcdEnergy (Nat.floor t) - varianceDensity * t
  let M : ℝ := (8 * gcdEnergyMajorantTotal / 12) * Real.sqrt X + 2 / 3 + varianceDensity
  have hE := (floorSequence_integrable_integral scaledGcdEnergy X hX.le).1
  have hlin : IntervalIntegrable (fun t : ℝ => varianceDensity * t) volume 0 X :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hf : IntervalIntegrable f volume 0 X := hE.sub hlin
  have hM : IntervalIntegrable (fun _ : ℝ => M) volume 0 X := intervalIntegrable_const
  have hb : ∀ t ∈ Set.Icc (0 : ℝ) X, |f t| ≤ M := by
    intro t ht
    exact scaledGcdEnergy_floor_sub_linear_le X t ht.1 ht.2
  have hi := (intervalIntegral.abs_integral_le_integral_abs (f := f) (μ := volume)
    hX.le).trans (intervalIntegral.integral_mono_on hX.le hf.abs hM hb)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
  have hre : averagedEnergyRemainder X = (∫ t in (0 : ℝ)..X, f t) / X := by
    rw [averagedEnergyRemainder_eq_integral X hX.le]
    dsimp [f]
    rw [intervalIntegral.integral_sub hE hlin, intervalIntegral.integral_const_mul,
      _root_.integral_id]
    field_simp [hX.ne'] <;> ring
  rw [hre, abs_div, abs_of_pos hX]
  apply (div_le_iff₀ hX).2
  change |∫ t in (0 : ℝ)..X, f t| ≤ M * X
  simpa only [mul_comm] using hi


/-! ## Mellin kernel for the first Riesz mean -/

/-- The two complex powers in the expanded Mellin kernel are integrable
on the positive half-line starting at the cutoff. -/
theorem energyRieszKernel_integrableOn (n : ℝ) (hn : 0 < n)
    (z : ℂ) (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-z - 1) -
      (n : ℂ) * (t : ℂ) ^ (-z - 2)) (Set.Ioi n) := by
  have h1 : (-z - 1 : ℂ).re < -1 := by
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    linarith
  have h2 : (-z - 2 : ℂ).re < -1 := by
    rw [Complex.sub_re, Complex.neg_re, show (2 : ℂ) = 1 + 1 by norm_num,
      Complex.add_re, Complex.one_re]
    linarith
  exact (integrableOn_Ioi_cpow_of_lt h1 hn).sub
    ((integrableOn_Ioi_cpow_of_lt h2 hn).const_mul (n : ℂ))

/-- The Mellin integral of a single expanded first-Riesz kernel.
The cutoff may be any positive real number. -/
theorem energyRieszKernel_integral (n : ℝ) (hn : 0 < n)
    (z : ℂ) (hz : 0 < z.re) :
    (∫ t : ℝ in Set.Ioi n, (t : ℂ) ^ (-z - 1) -
      (n : ℂ) * (t : ℂ) ^ (-z - 2)) =
      (n : ℂ) ^ (-z) / (z * (z + 1)) := by
  have h1 : (-z - 1 : ℂ).re < -1 := by
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    linarith
  have h2 : (-z - 2 : ℂ).re < -1 := by
    rw [Complex.sub_re, Complex.neg_re, show (2 : ℂ) = 1 + 1 by norm_num,
      Complex.add_re, Complex.one_re]
    linarith
  have hi1 := integrableOn_Ioi_cpow_of_lt h1 hn
  have hi2 := integrableOn_Ioi_cpow_of_lt h2 hn
  have hnC : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hz
    exact (lt_irrefl 0) hz
  have hz1 : z + 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hh
    linarith
  have hp : (n : ℂ) * (n : ℂ) ^ (-z - 1) = (n : ℂ) ^ (-z) := by
    calc
      _ = (n : ℂ) ^ (-z - 1) * (n : ℂ) ^ (1 : ℂ) := by
        rw [Complex.cpow_one, mul_comm]
      _ = (n : ℂ) ^ ((-z - 1) + 1) :=
        (Complex.cpow_add (-z - 1) 1 hnC).symm
      _ = _ := by rw [sub_add_cancel]
  rw [MeasureTheory.integral_sub hi1 (hi2.const_mul (n : ℂ)),
    MeasureTheory.integral_const_mul, integral_Ioi_cpow_of_lt h1 hn,
    integral_Ioi_cpow_of_lt h2 hn]
  rw [show -z - 1 + 1 = -z by ring,
      show -z - 2 + 1 = -z - 1 by ring]
  rw [show -z - 1 = -(z + 1) by ring] at *
  have hm : (n : ℂ) * (n : ℂ) ^ (-(z + 1)) = (n : ℂ) ^ (-z) := hp
  simp only [neg_div_neg_eq]
  rw [← mul_div_assoc, hm]
  field_simp [hz0, hz1] <;> ring


/-! ## Absolute integral control of the Riesz kernel -/

/-- Above the cutoff the expanded complex kernel factors into a real
weight between zero and one and the first complex power. -/
theorem energyRieszKernel_norm_le (n t : ℝ) (hn : 0 < n) (hnt : n ≤ t)
    (z : ℂ) :
    ‖(t : ℂ) ^ (-z - 1) - (n : ℂ) * (t : ℂ) ^ (-z - 2)‖ ≤
      t ^ (-z.re - 1) := by
  have ht : 0 < t := hn.trans_le hnt
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hp : (t : ℂ) ^ (-z - 2) = (t : ℂ) ^ (-z - 1) / (t : ℂ) := by
    rw [show -z - 2 = (-z - 1) - 1 by ring,
      Complex.cpow_sub _ _ htC, Complex.cpow_one]
  have hfac : (t : ℂ) ^ (-z - 1) - (n : ℂ) * (t : ℂ) ^ (-z - 2) =
      ((1 - n / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
    rw [hp, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div]
    simp only [div_eq_mul_inv]
    ring
  have hw : 0 ≤ 1 - n / t := sub_nonneg.mpr ((div_le_iff₀ ht).2 (by simpa using hnt))
  have hw' : 1 - n / t ≤ 1 := by linarith [div_nonneg hn.le ht.le]
  rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw,
    Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.neg_re,
    Complex.one_re]
  calc
    _ ≤ 1 * t ^ (-z.re - 1) := mul_le_mul_of_nonneg_right hw'
      (Real.rpow_nonneg ht.le _)
    _ = _ := one_mul _

/-- An absolute integral bound with precisely the Dirichlet weight
at the cutoff. This supplies a majorant for the later sum-integral
exchange. -/
theorem energyRieszKernel_integral_norm_le (n : ℝ) (hn : 0 < n)
    (z : ℂ) (hz : 0 < z.re) :
    (∫ t : ℝ in Set.Ioi n, ‖(t : ℂ) ^ (-z - 1) -
      (n : ℂ) * (t : ℂ) ^ (-z - 2)‖) ≤ n ^ (-z.re) / z.re := by
  have ha : -z.re - 1 < -1 := by linarith
  have h := setIntegral_mono_on (energyRieszKernel_integrableOn n hn z hz).norm
    (integrableOn_Ioi_rpow_of_lt ha hn) measurableSet_Ioi
    (fun t ht => energyRieszKernel_norm_le n t hn (le_of_lt ht) z)
  rw [integral_Ioi_rpow_of_lt ha hn,
    show -z.re - 1 + 1 = -z.re by ring, neg_div_neg_eq] at h
  exact h

/-- Extend the kernel by zero up to the cutoff. The endpoint itself
has zero Riesz weight, so using a strict half-line is convenient. -/
noncomputable def energyRieszKernel (n : ℝ) (z : ℂ) : ℝ → ℂ :=
  (Set.Ioi n).indicator (fun t : ℝ =>
    (t : ℂ) ^ (-z - 1) - (n : ℂ) * (t : ℂ) ^ (-z - 2))

theorem energyRieszKernel_integrable (n : ℝ) (hn : 0 < n)
    (z : ℂ) (hz : 0 < z.re) :
    Integrable (energyRieszKernel n z) := by
  unfold energyRieszKernel
  exact (integrable_indicator_iff measurableSet_Ioi).2
    (energyRieszKernel_integrableOn n hn z hz)

theorem energyRieszKernel_integral_univ (n : ℝ) (hn : 0 < n)
    (z : ℂ) (hz : 0 < z.re) :
    (∫ t : ℝ, energyRieszKernel n z t) = (n : ℂ) ^ (-z) / (z * (z + 1)) := by
  unfold energyRieszKernel
  rw [integral_indicator measurableSet_Ioi]
  exact energyRieszKernel_integral n hn z hz

theorem energyRieszKernel_integral_norm_univ_le (n : ℝ) (hn : 0 < n)
    (z : ℂ) (hz : 0 < z.re) :
    (∫ t : ℝ, ‖energyRieszKernel n z t‖) ≤ n ^ (-z.re) / z.re := by
  classical
  have he : (fun t : ℝ => ‖energyRieszKernel n z t‖) =
      (Set.Ioi n).indicator (fun t : ℝ =>
        ‖(t : ℂ) ^ (-z - 1) - (n : ℂ) * (t : ℂ) ^ (-z - 2)‖) := by
    funext t
    by_cases ht : t ∈ Set.Ioi n <;> simp [energyRieszKernel, ht]
  rw [he, integral_indicator measurableSet_Ioi]
  exact energyRieszKernel_integral_norm_le n hn z hz


/-! ## Absolute summability and exchange of the Riesz integrals -/

/-- Absolute convergence survives grouping the triple expansion by its
boundary index. The norm series is controlled by the grouped nonnegative
majorant, rather than by a possibly conditionally convergent series. -/
theorem energyDirichletSeries_norm_summable (z : ℂ) (hz : 1 < z.re) :
    Summable (fun b : ℕ => ‖(energyDirichletCoefficient b : ℂ) *
      ((b + 1 : ℕ) : ℂ) ^ (-z)‖) := by
  let M := energyTripleMajorant z.re
  let G : ℕ → ℝ := fun b =>
    ∑' p : energyBoundaryIndex ⁻¹' ({b} : Set ℕ), M (p : ℕ × ℕ × ℕ)
  have hM : Summable M := energyTripleMajorant_summable z.re hz
  have hG : Summable G := (hM.hasSum.tsum_fiberwise energyBoundaryIndex).summable
  apply Summable.of_norm_bounded (hG.div_const 12)
  intro b
  have hb := tsum_of_norm_bounded
    (hM.subtype (energyBoundaryIndex ⁻¹' ({b} : Set ℕ))).hasSum
    (fun p : energyBoundaryIndex ⁻¹' ({b} : Set ℕ) =>
      energyDirichletTripleTerm_norm_le z hz (p : ℕ × ℕ × ℕ))
  change ‖∑' p : energyBoundaryIndex ⁻¹' ({b} : Set ℕ),
      energyDirichletTripleTerm z (p : ℕ × ℕ × ℕ)‖ ≤ G b at hb
  rw [energyDirichletTripleTerm_tsum_fiber z b, norm_mul] at hb
  have h12 : ‖(12 : ℂ)‖ = (12 : ℝ) := by
    rw [show (12 : ℂ) = ((12 : ℝ) : ℂ) by norm_num,
      Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [h12] at hb
  change 12 * ‖(energyDirichletCoefficient b : ℂ) *
    ((b + 1 : ℕ) : ℂ) ^ (-z)‖ ≤ G b at hb
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 12)).2 (by linarith)

/-- Each weighted, zero-extended Riesz kernel is integrable. -/
theorem energyRieszWeightedKernel_integrable (z : ℂ) (hz : 0 < z.re) (b : ℕ) :
    Integrable (fun t : ℝ => (energyDirichletCoefficient b : ℂ) *
      energyRieszKernel ((b : ℝ) + 1) z t) :=
  (energyRieszKernel_integrable ((b : ℝ) + 1) (by positivity) z hz).const_mul _

/-- The sum of the absolute integrals is finite in the initial
Dirichlet half-plane. -/
theorem energyRieszWeightedKernel_integral_norm_summable (z : ℂ) (hz : 1 < z.re) :
    Summable (fun b : ℕ => ∫ t : ℝ, ‖(energyDirichletCoefficient b : ℂ) *
      energyRieszKernel ((b : ℝ) + 1) z t‖) := by
  have hz0 : 0 < z.re := by linarith
  apply Summable.of_norm_bounded ((energyDirichletSeries_norm_summable z hz).div_const z.re)
  intro b
  have hn : 0 < (b : ℝ) + 1 := by positivity
  have hnC : ((b + 1 : ℕ) : ℂ) = (((b : ℝ) + 1 : ℝ) : ℂ) := by push_cast <;> rfl
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  simp only [norm_mul, MeasureTheory.integral_const_mul, hnC,
    Complex.norm_cpow_eq_rpow_re_of_pos hn, Complex.neg_re]
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (energyRieszKernel_integral_norm_univ_le ((b : ℝ) + 1) hn z hz0)
    (norm_nonneg _)

/-- The absolutely integrable coefficient kernels may be integrated
termwise. This evaluates the integral of the infinite kernel sum
before its pointwise identification with the normalized Riesz mean. -/
theorem energyRieszWeightedKernel_tsum_integral (z : ℂ) (hz : 1 < z.re) :
    (∫ t : ℝ, ∑' b : ℕ, (energyDirichletCoefficient b : ℂ) *
      energyRieszKernel ((b : ℝ) + 1) z t) =
      energyDirichletSeries z / (z * (z + 1)) := by
  have hz0 : 0 < z.re := by linarith
  rw [← integral_tsum_of_summable_integral_norm
    (energyRieszWeightedKernel_integrable z hz0)
    (energyRieszWeightedKernel_integral_norm_summable z hz)]
  calc
    _ = ∑' b : ℕ, ((energyDirichletCoefficient b : ℂ) *
        ((b + 1 : ℕ) : ℂ) ^ (-z)) / (z * (z + 1)) := by
      apply tsum_congr
      intro b
      have hnC : ((b + 1 : ℕ) : ℂ) = (((b : ℝ) + 1 : ℝ) : ℂ) := by push_cast <;> rfl
      rw [MeasureTheory.integral_const_mul,
        energyRieszKernel_integral_univ ((b : ℝ) + 1) (by positivity) z hz0,
        hnC, mul_div_assoc]
    _ = _ := by rw [tsum_div_const]; rfl


/-! ## Identification of the Mellin transform of the averaged energy -/

/-- The extended kernel vanishes beyond its allowed cutoff. -/
theorem energyRieszKernel_eq_zero_of_le (n t : ℝ) (z : ℂ) (ht : t ≤ n) :
    energyRieszKernel n z t = 0 := by
  unfold energyRieszKernel
  exact Set.indicator_of_notMem (not_lt_of_ge ht) _

/-- At every positive argument at or above the cutoff the kernel is
the linear Riesz weight times the shifted complex power. The equality
also holds at the cutoff itself, where both sides vanish. -/
theorem energyRieszKernel_eq_weight (n t : ℝ) (z : ℂ)
    (ht : 0 < t) (hn : n ≤ t) :
    energyRieszKernel n z t = ((t - n : ℝ) : ℂ) * (t : ℂ) ^ (-z - 2) := by
  rcases hn.eq_or_lt with he | he
  · subst n
    rw [energyRieszKernel_eq_zero_of_le t t z le_rfl, sub_self, Complex.ofReal_zero,
      zero_mul]
  · have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hp : (t : ℂ) ^ (-z - 1) = (t : ℂ) * (t : ℂ) ^ (-z - 2) := by
      rw [show -z - 1 = 1 + (-z - 2) by ring, Complex.cpow_add _ _ htC,
        Complex.cpow_one]
    rw [energyRieszKernel, Set.indicator_of_mem (show t ∈ Set.Ioi n from he),
      hp, Complex.ofReal_sub]
    ring

/-- For a fixed positive real argument the infinite series of kernels
is a finite sum. It includes an integral cutoff endpoint only with
zero weight. -/
theorem energyRieszWeightedKernel_tsum_eq_mean (z : ℂ) (t : ℝ) (ht : 0 < t) :
    (∑' b : ℕ, (energyDirichletCoefficient b : ℂ) *
      energyRieszKernel ((b : ℝ) + 1) z t) =
      ((averagedEnergyRemainder t + varianceDensity * t / 2 : ℝ) : ℂ) *
        (t : ℂ) ^ (-z - 1) := by
  classical
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hp : (t : ℂ) ^ (-z - 1) = (t : ℂ) * (t : ℂ) ^ (-z - 2) := by
    rw [show -z - 1 = 1 + (-z - 2) by ring, Complex.cpow_add _ _ htC,
      Complex.cpow_one]
  rw [tsum_eq_sum (s := Finset.range (Nat.floor t))]
  · calc
      _ = ∑ b ∈ Finset.range (Nat.floor t),
          ((energyDirichletCoefficient b * (t - ((b : ℝ) + 1)) : ℝ) : ℂ) *
            (t : ℂ) ^ (-z - 2) := by
        apply Finset.sum_congr rfl
        intro b hb
        have hn : (b : ℝ) + 1 ≤ t := by
          have h : b + 1 ≤ Nat.floor t := Nat.succ_le_of_lt (Finset.mem_range.mp hb)
          have h' := (Nat.le_floor_iff ht.le).1 h
          simpa only [Nat.cast_add, Nat.cast_one] using h'
        rw [energyRieszKernel_eq_weight ((b : ℝ) + 1) t z ht hn, Complex.ofReal_mul]
        ring
      _ = _ := by
        rw [← Finset.sum_mul, ← Complex.ofReal_sum,
          averagedEnergyRemainder_eq_rieszSum t ht.le, hp]
        push_cast
        field_simp [htC] <;> ring
  · intro b hb
    have h : Nat.floor t ≤ b := Nat.le_of_not_gt (fun h => hb (Finset.mem_range.mpr h))
    have h' : (Nat.floor t : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
    have hn : t ≤ (b : ℝ) + 1 := (Nat.lt_floor_add_one t).le.trans (by linarith)
    rw [energyRieszKernel_eq_zero_of_le _ _ z hn, mul_zero]

/-- Every weighted kernel vanishes at arguments at most one. -/
theorem energyRieszWeightedKernel_tsum_eq_zero (z : ℂ) (t : ℝ) (ht : t ≤ 1) :
    (∑' b : ℕ, (energyDirichletCoefficient b : ℂ) *
      energyRieszKernel ((b : ℝ) + 1) z t) = 0 := by
  have he (b : ℕ) : energyRieszKernel ((b : ℝ) + 1) z t = 0 :=
    energyRieszKernel_eq_zero_of_le _ _ z
      (ht.trans (by linarith [Nat.cast_nonneg (α := ℝ) b]))
  simp [he]

/-- The integral of the normalized, uncentered energy mean agrees
with the coefficient Dirichlet series divided by the Riesz factor. -/
theorem energyRieszMean_mellin (z : ℂ) (hz : 1 < z.re) :
    (∫ t : ℝ in Set.Ioi 1,
      ((averagedEnergyRemainder t + varianceDensity * t / 2 : ℝ) : ℂ) *
        (t : ℂ) ^ (-z - 1)) =
      energyDirichletSeries z / (z * (z + 1)) := by
  rw [← integral_indicator measurableSet_Ioi, ← energyRieszWeightedKernel_tsum_integral z hz]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : 1 < t
  · rw [Set.indicator_of_mem (show t ∈ Set.Ioi (1 : ℝ) from ht)]
    exact (energyRieszWeightedKernel_tsum_eq_mean z t (by linarith)).symm
  · rw [Set.indicator_of_notMem (show t ∉ Set.Ioi (1 : ℝ) from ht),
      energyRieszWeightedKernel_tsum_eq_zero z t (le_of_not_gt ht)]

/-- The main linear term has an integrable Mellin kernel and its
integral is exactly the principal subtraction. -/
theorem energyLinearTerm_mellin (z : ℂ) (hz : 1 < z.re) :
    (∫ t : ℝ in Set.Ioi 1,
      ((varianceDensity * t / 2 : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) =
      (varianceDensity : ℂ) / (2 * (z - 1)) := by
  have hpow : ∀ t : ℝ, t ∈ Set.Ioi (1 : ℝ) →
      ((varianceDensity * t / 2 : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) =
        ((varianceDensity : ℂ) / 2) * (t : ℂ) ^ (-z) := by
    intro t ht
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [show 1 < t from ht])
    have hp : (t : ℂ) ^ (-z) = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-z - 1) := by
      rw [← Complex.cpow_add _ _ htC]
      congr 1 <;> ring
    rw [hp, Complex.cpow_one]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpow, MeasureTheory.integral_const_mul,
    integral_Ioi_cpow_of_lt (show (-z).re < -1 by rw [Complex.neg_re]; linarith)
      (by norm_num : (0 : ℝ) < 1)]
  norm_num [Complex.one_cpow]
  have hne : z - 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hh
    linarith
  field_simp [hne, show -z + 1 ≠ 0 by
    intro h
    apply hne
    linear_combination -h] <;> ring

open scoped ENNReal Topology


/-- A series of integrable complex-valued functions with summable norm
integrals has an integrable pointwise sum. This explicitly establishes
integrability, not merely an identity between totalized integrals. -/
theorem energy_integrable_tsum_of_summable_integral_norm
    (F : ℕ → ℝ → ℂ) (hF : ∀ b, Integrable (F b))
    (hS : Summable (fun b => ∫ t : ℝ, ‖F b t‖)) :
    Integrable (fun t : ℝ => ∑' b : ℕ, F b t) := by
  have he (b : ℕ) : (∫⁻ t : ℝ, ‖F b t‖ₑ) = ‖∫ t : ℝ, ‖F b t‖‖ₑ := by
    dsimp [enorm]
    rw [lintegral_coe_eq_integral _ (hF b).norm, ENNReal.coe_nnreal_eq, coe_nnnorm,
      Real.norm_of_nonneg (integral_nonneg (fun t => norm_nonneg (F b t)))]
    simp only [coe_nnnorm]
  have hfinite : (∑' b : ℕ, ∫⁻ t : ℝ, ‖F b t‖ₑ) ≠ ⊤ := by
    rw [funext he]
    apply tsum_enorm_ne_top_iff_summable_norm.2
    simpa only [Real.norm_eq_abs] using hS.abs
  have hm (b : ℕ) : AEMeasurable (fun t : ℝ => ‖F b t‖ₑ) volume :=
    (hF b).aestronglyMeasurable.enorm
  have hb : (∫⁻ t : ℝ, ∑' b : ℕ, ‖F b t‖ₑ) < ⊤ := by
    rw [lintegral_tsum hm]
    exact lt_top_iff_ne_top.mpr hfinite
  have hs : ∀ᵐ t : ℝ ∂volume, Summable (fun b : ℕ => ‖F b t‖) := by
    have hh := ae_lt_top' (AEMeasurable.tsum hm) hb.ne
    filter_upwards [hh] with t ht
    exact tsum_enorm_ne_top_iff_summable_norm.1 ht.ne
  have hmeas : AEStronglyMeasurable (fun t : ℝ => ∑' b : ℕ, F b t) volume := by
    apply aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (f := fun N : ℕ => fun t : ℝ => ∑ b ∈ Finset.range N, F b t)
    · intro N
      exact (integrable_finsetSum (Finset.range N) (fun b _ => hF b)).aestronglyMeasurable
    · filter_upwards [hs] with t ht
      exact ht.of_norm.tendsto_sum_tsum_nat
  refine ⟨hmeas, hasFiniteIntegral_iff_enorm.2 ?_⟩
  exact lt_of_le_of_lt (lintegral_mono (fun t => enorm_tsum_le_tsum_enorm)) hb

/-- The uncentered averaged energy Mellin integrand is genuinely
integrable in the initial half-plane. -/
theorem energyRieszMean_mellin_integrable (z : ℂ) (hz : 1 < z.re) :
    IntegrableOn (fun t : ℝ =>
      ((averagedEnergyRemainder t + varianceDensity * t / 2 : ℝ) : ℂ) *
        (t : ℂ) ^ (-z - 1)) (Set.Ioi 1) := by
  have hz0 : 0 < z.re := by linarith
  have hi := energy_integrable_tsum_of_summable_integral_norm _
    (energyRieszWeightedKernel_integrable z hz0)
    (energyRieszWeightedKernel_integral_norm_summable z hz)
  apply (integrable_indicator_iff measurableSet_Ioi).1
  apply hi.congr
  filter_upwards with t
  by_cases ht : 1 < t
  · rw [Set.indicator_of_mem (show t ∈ Set.Ioi (1 : ℝ) from ht)]
    exact energyRieszWeightedKernel_tsum_eq_mean z t (by linarith)
  · rw [Set.indicator_of_notMem (show t ∉ Set.Ioi (1 : ℝ) from ht),
      energyRieszWeightedKernel_tsum_eq_zero z t (le_of_not_gt ht)]

/-- The linear main term is also genuinely integrable. -/
theorem energyLinearTerm_mellin_integrable (z : ℂ) (hz : 1 < z.re) :
    IntegrableOn (fun t : ℝ =>
      ((varianceDensity * t / 2 : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) (Set.Ioi 1) := by
  have hi := (integrableOn_Ioi_cpow_of_lt (show (-z).re < -1 by
    rw [Complex.neg_re]; linarith) (by norm_num : (0 : ℝ) < 1)).const_mul
      ((varianceDensity : ℂ) / 2)
  apply IntegrableOn.congr_fun hi _ measurableSet_Ioi
  intro t ht
  change ((varianceDensity : ℂ) / 2) * (t : ℂ) ^ (-z) =
    ((varianceDensity * t / 2 : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [show 1 < t from ht])
  have hp : (t : ℂ) ^ (-z) = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-z - 1) := by
    rw [← Complex.cpow_add _ _ htC]
    congr 1 <;> ring
  rw [hp, Complex.cpow_one]
  push_cast
  ring

/-- The centered averaged energy has its exact initial Mellin
representation, with the same leading coefficient as the variance
asymptotic. Both integrability and the identity are asserted. -/
theorem averagedEnergyRemainder_mellin (z : ℂ) (hz : 1 < z.re) :
    IntegrableOn (fun t : ℝ => (averagedEnergyRemainder t : ℂ) *
      (t : ℂ) ^ (-z - 1)) (Set.Ioi 1) ∧
    (∫ t : ℝ in Set.Ioi 1, (averagedEnergyRemainder t : ℂ) *
      (t : ℂ) ^ (-z - 1)) =
      energyDirichletSeries z / (z * (z + 1)) -
        (varianceDensity : ℂ) / (2 * (z - 1)) := by
  have hm := energyRieszMean_mellin_integrable z hz
  have hl := energyLinearTerm_mellin_integrable z hz
  have he : (fun t : ℝ => (averagedEnergyRemainder t : ℂ) *
      (t : ℂ) ^ (-z - 1)) =
      (fun t : ℝ =>
        ((averagedEnergyRemainder t + varianceDensity * t / 2 : ℝ) : ℂ) *
          (t : ℂ) ^ (-z - 1) -
        ((varianceDensity * t / 2 : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by
    funext t
    push_cast
    ring
  rw [he]
  refine ⟨hm.sub hl, ?_⟩
  rw [MeasureTheory.integral_sub hm hl, energyRieszMean_mellin z hz,
    energyLinearTerm_mellin z hz]


/-! ## Holomorphy in the half-plane of square-root growth -/

open Filter Asymptotics

/-- Shift the Mellin exponent by three so that the zero-extended
input is itself integrable, using the already proved identity at two. -/
noncomputable def energyMellinInput : ℝ → ℂ :=
  (Set.Ioi (1 : ℝ)).indicator (fun t : ℝ =>
    (averagedEnergyRemainder t : ℂ) * (t : ℂ) ^ (-(2 : ℂ) - 1))

theorem energyMellinInput_integrable : Integrable energyMellinInput := by
  unfold energyMellinInput
  exact (integrable_indicator_iff measurableSet_Ioi).2
    (averagedEnergyRemainder_mellin (2 : ℂ) (by norm_num)).1

/-- The uniform square-root bound implies a pure power bound above one. -/
theorem averagedEnergyRemainder_sqrt_bound (t : ℝ) (ht : 1 ≤ t) :
    |averagedEnergyRemainder t| ≤
      (8 * gcdEnergyMajorantTotal / 12 + 2 / 3 + varianceDensity) * Real.sqrt t := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hs : 1 ≤ Real.sqrt t := by
    simpa using Real.sqrt_le_sqrt ht
  have hC : 0 ≤ 2 / 3 + varianceDensity := by
    linarith [varianceDensity_pos]
  calc
    _ ≤ (8 * gcdEnergyMajorantTotal / 12) * Real.sqrt t + 2 / 3 +
        varianceDensity := averagedEnergyRemainder_growth t ht0
    _ ≤ (8 * gcdEnergyMajorantTotal / 12) * Real.sqrt t +
        (2 / 3 + varianceDensity) * Real.sqrt t := by
      have hh := mul_le_mul_of_nonneg_left hs hC
      linarith
    _ = _ := by ring

theorem energyMellinInput_isBigO_top :
    energyMellinInput =O[atTop] (fun t : ℝ => t ^ (-(5 / 2 : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound
    (8 * gcdEnergyMajorantTotal / 12 + 2 / 3 + varianceDensity) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have ht0 : 0 < t := zero_lt_one.trans ht
  have he : (-(2 : ℂ) - 1).re = (-3 : ℝ) := by norm_num
  rw [energyMellinInput, Set.indicator_of_mem (show t ∈ Set.Ioi (1 : ℝ) from ht),
    norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos ht0, he,
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
  calc
    _ ≤ (8 * gcdEnergyMajorantTotal / 12 + 2 / 3 + varianceDensity) *
        Real.sqrt t * t ^ (-3 : ℝ) :=
      mul_le_mul_of_nonneg_right (averagedEnergyRemainder_sqrt_bound t ht.le)
        (Real.rpow_nonneg ht0.le _)
    _ = _ := by
      rw [mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add ht0]
      congr 1 <;> norm_num

/-- The input vanishes near zero, so any power bound holds there. -/
theorem energyMellinInput_isBigO_zero (b : ℝ) :
    energyMellinInput =O[𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)] (fun t : ℝ => t ^ (-b)) := by
  refine Asymptotics.IsBigO.of_bound 0 ?_
  have h : ∀ᶠ t : ℝ in 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ), t < 1 :=
    (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h] with t ht
  rw [energyMellinInput, Set.indicator_of_notMem
    (show t ∉ Set.Ioi (1 : ℝ) from not_lt_of_ge ht.le)]
  simp

/-- The actual remainder transform, written as a shifted Mellin
transform of the integrable input. -/
noncomputable def energyRemainderMellin (z : ℂ) : ℂ :=
  mellin energyMellinInput (3 - z)

theorem energyRemainderMellin_eq_integral (z : ℂ) :
    energyRemainderMellin z =
      ∫ t : ℝ in Set.Ioi 1, (averagedEnergyRemainder t : ℂ) *
        (t : ℂ) ^ (-z - 1) := by
  unfold energyRemainderMellin mellin
  have he : Set.EqOn (fun t : ℝ => (t : ℂ) ^ (3 - z - 1) • energyMellinInput t)
      ((Set.Ioi (1 : ℝ)).indicator (fun t : ℝ =>
        (averagedEnergyRemainder t : ℂ) * (t : ℂ) ^ (-z - 1))) (Set.Ioi 0) := by
    intro t ht
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    by_cases h : t ∈ Set.Ioi (1 : ℝ)
    · simp only [energyMellinInput, Set.indicator_of_mem h, smul_eq_mul]
      rw [← mul_assoc, mul_comm ((t : ℂ) ^ (3 - z - 1))
        (averagedEnergyRemainder t : ℂ), mul_assoc, ← Complex.cpow_add _ _ htC]
      congr 1 <;> ring
    · simp [energyMellinInput, h]
  rw [setIntegral_congr_fun measurableSet_Ioi he, setIntegral_indicator measurableSet_Ioi]
  have hset : Set.Ioi (0 : ℝ) ∩ Set.Ioi 1 = Set.Ioi 1 :=
    Set.inter_eq_right.mpr (fun t ht => zero_lt_one.trans ht)
  rw [hset]

/-- Holomorphy follows from the Mellin theorem in the entire
half-plane Re z > 1/2, in particular across the real point one. -/
theorem energyRemainderMellin_differentiableAt (z : ℂ) (hz : 1 / 2 < z.re) :
    DifferentiableAt ℂ energyRemainderMellin z := by
  have hw : (3 - z : ℂ).re < (5 / 2 : ℝ) := by
    rw [Complex.sub_re]
    have h3 : (3 : ℂ).re = (3 : ℝ) := by norm_num
    rw [h3]
    linarith
  have hd := mellin_differentiableAt_of_isBigO_rpow
    (a := (5 / 2 : ℝ)) (b := (3 - z : ℂ).re - 1)
    (s := (3 - z : ℂ))
    (energyMellinInput_integrable.locallyIntegrable.locallyIntegrableOn (Set.Ioi 0))
    energyMellinInput_isBigO_top hw (energyMellinInput_isBigO_zero _)
    (by linarith)
  have hshift : DifferentiableAt ℂ (fun w : ℂ => 3 - w) z := by fun_prop
  exact hd.comp z hshift

/-- The holomorphic transform agrees with the explicit Dirichlet
formula in its initial half-plane. -/
theorem energyRemainderMellin_eq_dirichlet (z : ℂ) (hz : 1 < z.re) :
    energyRemainderMellin z = energyDirichletSeries z / (z * (z + 1)) -
      (varianceDensity : ℂ) / (2 * (z - 1)) := by
  rw [energyRemainderMellin_eq_integral]
  exact (averagedEnergyRemainder_mellin z hz).2


/-! ## Meromorphic continuation of the centered transform -/

/-- The explicit continuation of the centered Mellin transform.
Values at singular points are understood through punctured germs. -/
noncomputable def energyRemainderContinuation (z : ℂ) : ℂ :=
  energyZetaContinuation z / (z * (z + 1)) -
    (varianceDensity : ℂ) / (2 * (z - 1))

theorem energyRemainderContinuation_eq_mellin (z : ℂ) (hz : 1 < z.re) :
    energyRemainderContinuation z = energyRemainderMellin z := by
  rw [energyRemainderContinuation, energyZetaContinuation_eq_dirichletSeries z hz,
    energyRemainderMellin_eq_dirichlet z hz]

/-- At every point of the positive upper half-plane the centered
continuation is meromorphic. -/
theorem energyRemainderContinuation_meromorphicAt_upper (z : ℂ)
    (hre : 0 < z.re) (him : 0 < z.im) :
    MeromorphicAt energyRemainderContinuation z := by
  have ha : AnalyticAt ℂ (fun w : ℂ => w * (w + 1)) z := by fun_prop
  have hb : AnalyticAt ℂ (fun w : ℂ => 2 * (w - 1)) z := by fun_prop
  have hc : AnalyticAt ℂ (fun _ : ℂ => (varianceDensity : ℂ)) z := analyticAt_const
  change MeromorphicAt (energyZetaContinuation / (fun w : ℂ => w * (w + 1)) -
    ((fun _ : ℂ => (varianceDensity : ℂ)) / (fun w : ℂ => 2 * (w - 1)))) z
  exact ((energyZetaContinuation_meromorphicAt z hre him).div ha.meromorphicAt).sub
    (hc.meromorphicAt.div hb.meromorphicAt)

/-- An analytic, nonvanishing Riesz divisor cannot remove a pole;
nor can subtraction of the analytic principal term at a nonreal point. -/
theorem energyRemainderContinuation_order_of_pole (z : ℂ)
    (hre : 0 < z.re) (him : 0 < z.im)
    (hp : meromorphicOrderAt energyZetaContinuation z < 0) :
    meromorphicOrderAt energyRemainderContinuation z =
      meromorphicOrderAt energyZetaContinuation z := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hre
    linarith
  have hz1 : z + 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hh
    linarith
  have hzm : z - 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.one_im, Complex.zero_im, sub_zero] at hh
    linarith
  have ha : AnalyticAt ℂ (fun w : ℂ => w * (w + 1)) z := by fun_prop
  have ha0 : meromorphicOrderAt (fun w : ℂ => w * (w + 1)) z = 0 := by
    rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr (mul_ne_zero hz0 hz1)]
    simp
  have hb : AnalyticAt ℂ (fun w : ℂ => 2 * (w - 1)) z := by fun_prop
  have hc : AnalyticAt ℂ (fun _ : ℂ => (varianceDensity : ℂ)) z := analyticAt_const
  have hmain : AnalyticAt ℂ
      (fun w : ℂ => -((varianceDensity : ℂ) / (2 * (w - 1)))) z :=
    (hc.div hb (mul_ne_zero (by norm_num) hzm)).neg
  have hq : meromorphicOrderAt
      (energyZetaContinuation / (fun w : ℂ => w * (w + 1))) z =
        meromorphicOrderAt energyZetaContinuation z := by
    rw [meromorphicOrderAt_div (energyZetaContinuation_meromorphicAt z hre him)
      ha.meromorphicAt, ha0, sub_zero]
  change meromorphicOrderAt
    (energyZetaContinuation / (fun w : ℂ => w * (w + 1)) +
      (fun w : ℂ => -((varianceDensity : ℂ) / (2 * (w - 1))))) z = _
  rw [meromorphicOrderAt_add_eq_left_of_lt hmain.meromorphicAt, hq]
  rw [hq]
  exact hp.trans_le hmain.meromorphicOrderAt_nonneg

/-- The actual Mellin transform is analytic at all points of its
square-root half-plane. -/
theorem energyRemainderMellin_analyticAt (z : ℂ) (hz : 1 / 2 < z.re) :
    AnalyticAt ℂ energyRemainderMellin z := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have h : {w : ℂ | (1 / 2 : ℝ) < w.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz
  filter_upwards [h] with w hw
  exact energyRemainderMellin_differentiableAt w hw

/-- The zeta function is meromorphic also at its principal pole.
The normalized numerator is repaired at one using the verified residue. -/
theorem energyZeta_meromorphicAt_all (z : ℂ) : MeromorphicAt riemannZeta z := by
  by_cases hz : z = 1
  · subst z
    classical
    let g : ℂ → ℂ := Function.update (fun w : ℂ => (w - 1) * riemannZeta w) 1 1
    have hgC : ContinuousAt g 1 := by
      unfold g
      exact continuousAt_update_same.mpr riemannZeta_residue_one
    have hgD : ∀ᶠ w : ℂ in 𝓝[≠] (1 : ℂ), DifferentiableAt ℂ g w := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hw1 : w ≠ (1 : ℂ) := hw
      have hbase : DifferentiableAt ℂ (fun v : ℂ => (v - 1) * riemannZeta v) w := by
        have hlin : DifferentiableAt ℂ (fun v : ℂ => v - 1) w := by fun_prop
        exact hlin.mul (differentiableAt_riemannZeta hw1)
      apply hbase.congr_of_eventuallyEq
      filter_upwards [(isOpen_ne.mem_nhds hw1 : {v : ℂ | v ≠ 1} ∈ 𝓝 w)] with v hv
      simp [g, Function.update_of_ne hv]
    have hg : AnalyticAt ℂ g 1 :=
      Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hgD hgC
    have hlin : AnalyticAt ℂ (fun w : ℂ => w - 1) 1 := by fun_prop
    apply (hg.meromorphicAt.div hlin.meromorphicAt).congr
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw1 : w ≠ (1 : ℂ) := hw
    change g w / (w - 1) = riemannZeta w
    simp only [g, Function.update_of_ne hw1]
    field_simp [sub_ne_zero.mpr hw1]
    <;> ring
  · exact (analyticOn_riemannZeta z (by simpa using hz)).meromorphicAt

/-- The centered expression is meromorphic on the entire positive
half-plane, including the real points one and one half. -/
theorem energyRemainderContinuation_meromorphicAt (z : ℂ)
    (hre : 0 < z.re) : MeromorphicAt energyRemainderContinuation z := by
  have hdouble : AnalyticAt ℂ (fun w : ℂ => 2*w) z := by fun_prop
  have hd : MeromorphicAt (fun w : ℂ => riemannZeta (2*w)) z :=
    (energyZeta_meromorphicAt_all (2*z)).comp_analyticAt hdouble
  have hf := (energyArithmeticFactor_analyticOnNhd z hre).meromorphicAt
  have hG : MeromorphicAt energyZetaContinuation z := by
    unfold energyZetaContinuation
    exact ((energyZeta_meromorphicAt_all z).div hd).mul hf
  have ha : AnalyticAt ℂ (fun w : ℂ => w * (w + 1)) z := by fun_prop
  have hb : AnalyticAt ℂ (fun w : ℂ => 2 * (w - 1)) z := by fun_prop
  have hc : AnalyticAt ℂ (fun _ : ℂ => (varianceDensity : ℂ)) z := analyticAt_const
  change MeromorphicAt (energyZetaContinuation / (fun w : ℂ => w * (w + 1)) -
    ((fun _ : ℂ => (varianceDensity : ℂ)) / (fun w : ℂ => 2 * (w - 1)))) z
  exact (hG.div ha.meromorphicAt).sub (hc.meromorphicAt.div hb.meromorphicAt)


/-! ## Identity of meromorphic germs and the removable real singularities -/

/-- Meromorphic uniqueness extends the initial identity to every
point of the half-plane of holomorphy, including the principal pole. -/
theorem energyRemainderContinuation_eventuallyEq_mellin (z : ℂ)
    (hz : 1 / 2 < z.re) :
    energyRemainderContinuation =ᶠ[𝓝[≠] z] energyRemainderMellin := by
  let U : Set ℂ := {w : ℂ | (1 / 2 : ℝ) < w.re}
  let f : ℂ → ℂ := energyRemainderContinuation - energyRemainderMellin
  have hU : IsPreconnected U := by
    change IsPreconnected (Complex.reLm ⁻¹' Set.Ioi (1 / 2 : ℝ))
    exact ((convex_Ioi (1 / 2 : ℝ)).linear_preimage Complex.reLm).isPreconnected
  have hf : MeromorphicOn f U := by
    intro w hw
    have hw' : 1 / 2 < w.re := hw
    exact (energyRemainderContinuation_meromorphicAt w (by linarith)).sub
      (energyRemainderMellin_analyticAt w hw').meromorphicAt
  have h2 : (2 : ℂ) ∈ U := by norm_num [U]
  have htop : meromorphicOrderAt f (2 : ℂ) = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    have h : {w : ℂ | (1 : ℝ) < w.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [show ∀ᶠ w : ℂ in 𝓝[≠] (2 : ℂ), 1 < w.re from
      nhdsWithin_le_nhds h] with w hw
    change energyRemainderContinuation w - energyRemainderMellin w = 0
    rw [energyRemainderContinuation_eq_mellin w hw, sub_self]
  have ho := hf.meromorphicOrderAt_eq_top_of_isPreconnected hU h2
    (show z ∈ U from hz) htop
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp ho] with w hw
  exact sub_eq_zero.mp hw

/-- In particular, centering removes the principal singularity. -/
theorem energyRemainderContinuation_order_nonneg_right (z : ℂ)
    (hz : 1 / 2 < z.re) : 0 ≤ meromorphicOrderAt energyRemainderContinuation z := by
  rw [meromorphicOrderAt_congr (energyRemainderContinuation_eventuallyEq_mellin z hz)]
  exact (energyRemainderMellin_analyticAt z hz).meromorphicOrderAt_nonneg

theorem energyRemainderContinuation_principal_removable :
    0 ≤ meromorphicOrderAt energyRemainderContinuation 1 :=
  energyRemainderContinuation_order_nonneg_right 1 (by norm_num)

/-- At one half the reciprocal of zeta has an analytic representative
because zeta has a simple pole, not a zero, at one. -/
theorem energyRemainderContinuation_half_removable :
    0 ≤ meromorphicOrderAt energyRemainderContinuation (1 / 2 : ℂ) := by
  let z : ℂ := 1 / 2
  let j : ℂ → ℂ := fun w => (2*w - 1) * (riemannZeta₁ (2*w))⁻¹
  have hz : z.re = 1 / 2 := by norm_num [z]
  have h2 : 2*z = 1 := by norm_num [z]
  have hjd : Differentiable ℂ (fun w : ℂ => riemannZeta₁ (2*w)) :=
    differentiable_riemannZeta₁.comp (by fun_prop)
  have hja : AnalyticAt ℂ (fun w : ℂ => riemannZeta₁ (2*w)) z := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    exact Eventually.of_forall (fun w => hjd w)
  have hjn : riemannZeta₁ (2*z) ≠ 0 := by rw [h2, riemannZeta₁_one]; norm_num
  have hlin : AnalyticAt ℂ (fun w : ℂ => 2*w - 1) z := by fun_prop
  have hj : AnalyticAt ℂ j z := hlin.mul (hja.inv hjn)
  have hzn : z ≠ 1 := by norm_num [z]
  have hz0 : z ≠ 0 := by norm_num [z]
  have hzp : z + 1 ≠ 0 := by norm_num [z]
  have hzm : z - 1 ≠ 0 := sub_ne_zero.mpr hzn
  have hn := analyticOn_riemannZeta z (by simpa using hzn)
  have hF := energyArithmeticFactor_analyticOnNhd z (by change 0 < z.re; rw [hz]; norm_num)
  have ha : AnalyticAt ℂ (fun w : ℂ => w * (w + 1)) z := by fun_prop
  have hb : AnalyticAt ℂ (fun w : ℂ => 2 * (w - 1)) z := by fun_prop
  have hc : AnalyticAt ℂ (fun _ : ℂ => (varianceDensity : ℂ)) z := analyticAt_const
  let g : ℂ → ℂ := fun w =>
    (riemannZeta w * j w * energyArithmeticFactor w) / (w * (w + 1)) -
      (varianceDensity : ℂ) / (2 * (w - 1))
  have hg : AnalyticAt ℂ g z :=
    (((hn.mul hj).mul hF).div ha (mul_ne_zero hz0 hzp)).sub
      (hc.div hb (mul_ne_zero (by norm_num) hzm))
  have he : energyRemainderContinuation =ᶠ[𝓝[≠] z] g := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : w ≠ z := hw
    have hw2 : 2*w ≠ 1 := by
      intro h
      apply hw'
      dsimp [z]
      linear_combination h / 2
    simp only [energyRemainderContinuation, energyZetaContinuation, g, j, div_eq_mul_inv,
      inv_riemannZeta_eq_sub_mul_of_ne_one hw2]
  change 0 ≤ meromorphicOrderAt energyRemainderContinuation z
  rw [meromorphicOrderAt_congr he]
  exact hg.meromorphicOrderAt_nonneg

/-- Outside the two exceptional real points the formula is analytic
whenever the denominator zeta value is nonzero. -/
theorem energyRemainderContinuation_analyticAt_regular (z : ℂ)
    (hre : 0 < z.re) (h1 : z ≠ 1) (h2 : 2*z ≠ 1)
    (hζ : riemannZeta (2*z) ≠ 0) : AnalyticAt ℂ energyRemainderContinuation z := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hre
    linarith
  have hzp : z + 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hh
    linarith
  have hn := analyticOn_riemannZeta z (by simpa using h1)
  have hd0 := analyticOn_riemannZeta (2*z) (by simpa using h2)
  have hd1 : AnalyticAt ℂ (fun w : ℂ => 2*w) z := by fun_prop
  have hd : AnalyticAt ℂ (fun w : ℂ => riemannZeta (2*w)) z := hd0.comp hd1
  have hF := energyArithmeticFactor_analyticOnNhd z hre
  have ha : AnalyticAt ℂ (fun w : ℂ => w * (w + 1)) z := by fun_prop
  have hb : AnalyticAt ℂ (fun w : ℂ => 2 * (w - 1)) z := by fun_prop
  have hc : AnalyticAt ℂ (fun _ : ℂ => (varianceDensity : ℂ)) z := analyticAt_const
  unfold energyRemainderContinuation energyZetaContinuation
  exact (((hn.div hd hζ).mul hF).div ha (mul_ne_zero hz0 hzp)).sub
    (hc.div hb (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h1)))


/-! ## Positive Laplace transforms: foundations of Landau's argument

Use the positive measure formulation of the exponential transform.
After the logarithmic change of variable, the Mellin transform of a
nonnegative tail is such a transform. The lemmas below establish the
monotone convergence domain, holomorphy, and the positive-moment
criterion that will be used to exclude a regular finite boundary.
-/

open ProbabilityTheory

section LandauPositiveMeasure

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- For a nonnegative random variable, exponential integrability is
downward closed. No normalization of the positive measure is needed. -/
theorem energyLandau_integrableExpSet_mono {X : Ω → ℝ}
    (hX : AEMeasurable X μ) (hpos : ∀ᵐ x ∂μ, 0 ≤ X x)
    {a b : ℝ} (hab : a ≤ b) (hb : b ∈ integrableExpSet X μ) :
    a ∈ integrableExpSet X μ := by
  have hi := integrable_of_mem_integrableExpSet hb
  change Integrable (fun x => Real.exp (a * X x)) μ
  have hm : AEStronglyMeasurable (fun x => Real.exp (a * X x)) μ := by
    fun_prop
  apply hi.mono' hm
  filter_upwards [hpos] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hx)

/-- Every exponent strictly below a convergent exponent belongs to
the interior of the convergence interval. -/
theorem energyLandau_mem_interior {X : Ω → ℝ}
    (hX : AEMeasurable X μ) (hpos : ∀ᵐ x ∂μ, 0 ≤ X x)
    {a b : ℝ} (hab : a < b) (hb : b ∈ integrableExpSet X μ) :
    a ∈ interior (integrableExpSet X μ) := by
  rw [mem_interior_iff_mem_nhds]
  apply Filter.mem_of_superset (Iio_mem_nhds hab)
  intro t ht
  exact energyLandau_integrableExpSet_mono hX hpos (le_of_lt ht) hb

/-- Holomorphy throughout the open half-plane to the left of any
real exponent at which the positive exponential integral converges. -/
theorem energyLandau_complexMGF_analyticAt {X : Ω → ℝ}
    (hX : AEMeasurable X μ) (hpos : ∀ᵐ x ∂μ, 0 ≤ X x)
    {b : ℝ} (hb : b ∈ integrableExpSet X μ) (z : ℂ) (hz : z.re < b) :
    AnalyticAt ℂ (complexMGF X μ) z :=
  analyticAt_complexMGF (energyLandau_mem_interior hX hpos hz hb)

/-- The real Taylor coefficients at an interior exponent are the
exponentially weighted moments, and each moment is integrable. -/
theorem energyLandau_weighted_moments {X : Ω → ℝ}
    {v : ℝ} (hv : v ∈ interior (integrableExpSet X μ)) (n : ℕ) :
    Integrable (fun x => X x ^ n * Real.exp (v * X x)) μ ∧
      iteratedDeriv n (mgf X μ) v =
        ∫ x, X x ^ n * Real.exp (v * X x) ∂μ :=
  ⟨integrable_pow_mul_exp_of_mem_interior_integrableExpSet hv n,
    iteratedDeriv_mgf hv n⟩

/-- Absolute summability of the integrals controls an infinite sum
over an arbitrary positive measure. This is the real-valued
version of the earlier Riesz-kernel integration lemma. -/
theorem energyLandau_integrable_tsum
    (F : ℕ → Ω → ℝ) (hF : ∀ n, Integrable (F n) μ)
    (hS : Summable (fun n => ∫ x, ‖F n x‖ ∂μ)) :
    Integrable (fun x => ∑' n : ℕ, F n x) μ := by
  have he (n : ℕ) : (∫⁻ x, ‖F n x‖ₑ ∂μ) = ‖∫ x, ‖F n x‖ ∂μ‖ₑ := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hF n), ← ofReal_norm,
      Real.norm_of_nonneg (integral_nonneg (fun x => norm_nonneg (F n x)))]
  have hfinite : (∑' n : ℕ, ∫⁻ x, ‖F n x‖ₑ ∂μ) ≠ ⊤ := by
    rw [funext he]
    apply tsum_enorm_ne_top_iff_summable_norm.2
    simpa only [Real.norm_eq_abs] using hS.abs
  have hm (n : ℕ) : AEMeasurable (fun x => ‖F n x‖ₑ) μ :=
    (hF n).aestronglyMeasurable.enorm
  have hb : (∫⁻ x, ∑' n : ℕ, ‖F n x‖ₑ ∂μ) < ⊤ := by
    rw [lintegral_tsum hm]
    exact lt_top_iff_ne_top.mpr hfinite
  have hs : ∀ᵐ x ∂μ, Summable (fun n : ℕ => ‖F n x‖) := by
    have hh := ae_lt_top' (AEMeasurable.tsum hm) hb.ne
    filter_upwards [hh] with x hx
    exact tsum_enorm_ne_top_iff_summable_norm.1 hx.ne
  have hmeas : AEStronglyMeasurable (fun x => ∑' n : ℕ, F n x) μ := by
    apply aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (f := fun N : ℕ => fun x => ∑ n ∈ Finset.range N, F n x)
    · intro N
      exact (integrable_finsetSum (Finset.range N) (fun n _ => hF n)).aestronglyMeasurable
    · filter_upwards [hs] with x hx
      exact hx.of_norm.tendsto_sum_tsum_nat
  refine ⟨hmeas, hasFiniteIntegral_iff_enorm.2 ?_⟩
  exact lt_of_le_of_lt (lintegral_mono (fun x => enorm_tsum_le_tsum_enorm)) hb

/-- Positive Taylor coefficients recover genuine exponential
integrability beyond the expansion center whenever their series
converges. This is the positivity step in Landau's principle. -/
theorem energyLandau_exp_integrable_of_moment_series
    {X : Ω → ℝ} (hpos : ∀ᵐ x ∂μ, 0 ≤ X x)
    (v d : ℝ) (hd : 0 ≤ d)
    (hm : ∀ n : ℕ, Integrable (fun x => X x ^ n * Real.exp (v * X x)) μ)
    (hS : Summable (fun n : ℕ => (d ^ n / (n.factorial : ℝ)) *
      ∫ x, X x ^ n * Real.exp (v * X x) ∂μ)) :
    (v + d) ∈ integrableExpSet X μ := by
  let F : ℕ → Ω → ℝ := fun n x =>
    (d ^ n / (n.factorial : ℝ)) * (X x ^ n * Real.exp (v * X x))
  have hF (n : ℕ) : Integrable (F n) μ := (hm n).const_mul _
  have hn (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖ = F n x := by
    filter_upwards [hpos] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg]
    dsimp [F]
    positivity
  have hi (n : ℕ) : (∫ x, ‖F n x‖ ∂μ) =
      (d ^ n / (n.factorial : ℝ)) * ∫ x, X x ^ n * Real.exp (v * X x) ∂μ := by
    rw [integral_congr_ae (hn n)]
    exact integral_const_mul _ _
  have hsum : Summable (fun n => ∫ x, ‖F n x‖ ∂μ) := by
    rw [funext hi]
    exact hS
  have hI := energyLandau_integrable_tsum F hF hsum
  change Integrable (fun x => Real.exp ((v + d) * X x)) μ
  apply hI.congr
  filter_upwards with x
  have h := (NormedSpace.expSeries_div_hasSum_exp (d * X x)).mul_right
    (Real.exp (v * X x))
  rw [← Real.exp_eq_exp_ℝ] at h
  have hEq : (fun n : ℕ => (d * X x) ^ n / (n.factorial : ℝ) *
      Real.exp (v * X x)) = (fun n => F n x) := by
    funext n
    dsimp [F]
    rw [mul_pow]
    ring
  rw [hEq] at h
  rw [h.tsum_eq, add_mul, Real.exp_add, mul_comm]


/-- A Taylor expansion around a nearby interior exponent gives actual
convergence at a positive displacement within its radius. -/
theorem energyLandau_exp_integrable_of_powerSeries
    {X : Ω → ℝ} (hpos : ∀ᵐ x ∂μ, 0 ≤ X x)
    {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ}
    {v d : ℝ} {r : ℝ≥0∞}
    (hv : v ∈ interior (integrableExpSet X μ)) (hd : 0 ≤ d)
    (hf : HasFPowerSeriesOnBall f p v r)
    (he : f =ᶠ[𝓝 v] mgf X μ) (hr : ‖d‖ₑ < r) :
    v + d ∈ integrableExpSet X μ := by
  have hp := hf.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
    (hasFPowerSeriesAt_mgf hv) he
  have hb : d ∈ Metric.eball (0 : ℝ) r := by
    simpa [Metric.mem_eball, edist_eq_enorm_sub] using hr
  have hs := (hf.hasSum hb).summable
  rw [hp] at hs
  apply energyLandau_exp_integrable_of_moment_series hpos v d hd
    (fun n => (energyLandau_weighted_moments hv n).1)
  convert hs using 1
  funext n
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  ring

/-- Landau's boundary principle for a positive exponential transform:
a finite upper convergence boundary cannot have a real analytic
continuation agreeing on an interval immediately to its left. -/
theorem energyLandau_no_analytic_boundary
    {X : Ω → ℝ} (hpos : ∀ᵐ x ∂μ, 0 ≤ X x)
    (b : ℝ)
    (hbelow : ∀ v : ℝ, v < b → v ∈ integrableExpSet X μ)
    (habove : ∀ v : ℝ, b < v → v ∉ integrableExpSet X μ)
    {f : ℝ → ℝ} (hf : AnalyticAt ℝ f b)
    (ε : ℝ) (hε : 0 < ε)
    (he : ∀ v ∈ Set.Ioo (b - ε) b, f v = mgf X μ v) : False := by
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨q, hq0, hqr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have hq : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  let δ : ℝ := min (q : ℝ) ε / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδq : 3 * δ < (q : ℝ) := by
    have hh := min_le_left (q : ℝ) ε
    dsimp [δ]
    linarith
  have hδε : δ < ε := by
    have hh := min_le_right (q : ℝ) ε
    dsimp [δ]
    linarith
  let v : ℝ := b - δ
  have hvb : v < b := by dsimp [v]; linarith
  have hvε : b - ε < v := by dsimp [v]; linarith
  have hv : v ∈ interior (integrableExpSet X μ) := by
    rw [mem_interior_iff_mem_nhds]
    exact Filter.mem_of_superset (Iio_mem_nhds hvb) (fun w hw => hbelow w hw)
  have heq : f =ᶠ[𝓝 v] mgf X μ := by
    filter_upwards [Ioo_mem_nhds hvε hvb] with w hw
    exact he w hw
  have hsum : ‖-δ‖ₑ + ‖2 * δ‖ₑ < r := by
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_neg, abs_of_pos hδ, abs_of_pos (by positivity : 0 < 2 * δ),
      ← ENNReal.ofReal_add hδ.le (by positivity)]
    calc
      ENNReal.ofReal (δ + 2 * δ) < ENNReal.ofReal (q : ℝ) :=
        ENNReal.ofReal_lt_ofReal_iff hq |>.2 (by linarith)
      _ = (q : ℝ≥0∞) := by simp
      _ < r := hqr
  have hshift : (‖-δ‖₊ : ℝ≥0∞) < r := by
    exact (le_self_add).trans_lt hsum
  have hnew := hp.changeOrigin hshift
  have hcenter : b + -δ = v := by dsimp [v]; ring
  rw [hcenter] at hnew
  have hstep : ‖2 * δ‖ₑ < r - (‖-δ‖₊ : ℝ≥0∞) := by
    rw [lt_tsub_iff_right]
    change ‖2 * δ‖ₑ + ‖-δ‖ₑ < r
    rw [add_comm]
    exact hsum
  have hc := energyLandau_exp_integrable_of_powerSeries hpos hv
    (show 0 ≤ 2 * δ by positivity) hnew heq hstep
  exact habove (v + 2 * δ) (by dsimp [v]; linarith) hc


/-- Meromorphic uniqueness on a left half-plane for a positive
exponential integral with a known open convergence interval. -/
theorem energyLandau_eventuallyEq_on_left
    {X : Ω → ℝ} (hX : AEMeasurable X μ) (hpos : ∀ᵐ x ∂μ, 0 ≤ X x)
    {G : ℂ → ℂ} {b : ℝ}
    (hbelow : ∀ v : ℝ, v < b → v ∈ integrableExpSet X μ)
    (hG : ∀ z : ℂ, z.re < b → MeromorphicAt G z)
    (z₀ : ℂ) (hz₀ : z₀.re < b)
    (he : G =ᶠ[𝓝[≠] z₀] complexMGF X μ)
    (z : ℂ) (hz : z.re < b) :
    G =ᶠ[𝓝[≠] z] complexMGF X μ := by
  let U : Set ℂ := {w : ℂ | w.re < b}
  let f : ℂ → ℂ := G - complexMGF X μ
  have hU : IsPreconnected U := by
    change IsPreconnected (Complex.reLm ⁻¹' Set.Iio b)
    exact ((convex_Iio b).linear_preimage Complex.reLm).isPreconnected
  have hf : MeromorphicOn f U := by
    intro w hw
    have hw' : w.re < b := hw
    let a : ℝ := (w.re + b) / 2
    have ha : a < b := by dsimp [a]; linarith
    have hwa : w.re < a := by dsimp [a]; linarith
    exact (hG w hw').sub
      (energyLandau_complexMGF_analyticAt hX hpos (hbelow a ha) w hwa).meromorphicAt
  have htop : meromorphicOrderAt f z₀ = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [he] with w hw
    change G w - complexMGF X μ w = 0
    exact sub_eq_zero.mpr hw
  have ho := hf.meromorphicOrderAt_eq_top_of_isPreconnected hU
    (show z₀ ∈ U from hz₀) (show z ∈ U from hz) htop
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp ho] with w hw
  exact sub_eq_zero.mp hw

/-- A meromorphic continuation with no real poles before a specified
threshold forces convergence at every real exponent below it.
The continuation need only agree initially as a punctured germ. -/
theorem energyLandau_convergent_below_of_regular
    {X : Ω → ℝ} (hX : AEMeasurable X μ) (hpos : ∀ᵐ x ∂μ, 0 ≤ X x)
    {G : ℂ → ℂ} {a c : ℝ} (hca : c < a)
    (hc : c ∈ integrableExpSet X μ)
    (hG : ∀ z : ℂ, z.re < a → MeromorphicAt G z)
    (hreg : ∀ u : ℝ, u < a → 0 ≤ meromorphicOrderAt G (u : ℂ))
    (z₀ : ℂ) (hz₀ : z₀.re < c)
    (he : G =ᶠ[𝓝[≠] z₀] complexMGF X μ)
    (v : ℝ) (hv : v < a) : v ∈ integrableExpSet X μ := by
  by_contra hn
  let S := integrableExpSet X μ
  have hne : S.Nonempty := ⟨c, hc⟩
  have hbd : BddAbove S := by
    refine ⟨v, ?_⟩
    intro w hw
    by_contra! h
    exact hn (energyLandau_integrableExpSet_mono hX hpos h.le hw)
  let b := sSup S
  have hcb : c ≤ b := le_csSup hbd hc
  have hbv : b ≤ v := by
    apply csSup_le hne
    intro w hw
    by_contra! h
    exact hn (energyLandau_integrableExpSet_mono hX hpos h.le hw)
  have hba : b < a := hbv.trans_lt hv
  have hbelow : ∀ w : ℝ, w < b → w ∈ S := by
    intro w hw
    obtain ⟨u, hu, hwu⟩ := exists_lt_of_lt_csSup hne hw
    exact energyLandau_integrableExpSet_mono hX hpos hwu.le hu
  have habove : ∀ w : ℝ, b < w → w ∉ S := by
    intro w hw hws
    exact (not_lt_of_ge (le_csSup hbd hws)) hw
  have hag := (hG (b : ℂ) (by simpa using hba)).meromorphicOrderAt_nonneg_iff.mp
    (hreg b hba)
  obtain ⟨g, hg, heg⟩ := hag
  have heq : ∀ z : ℂ, z.re < b → G =ᶠ[𝓝[≠] z] complexMGF X μ := by
    intro z hz
    exact energyLandau_eventuallyEq_on_left hX hpos hbelow
      (fun w hw => hG w (hw.trans hba)) z₀ (hz₀.trans_le hcb) he z hz
  have hlocal : ∀ᶠ w : ℂ in 𝓝 (b : ℂ),
      w ≠ (b : ℂ) → G w = g w := by
    simpa only [eventuallyEq_nhdsWithin_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
      using heg
  have hboth : {w : ℂ | (w ≠ (b : ℂ) → G w = g w) ∧ ContinuousAt g w} ∈
      𝓝 (b : ℂ) := hlocal.and hg.eventually_continuousAt
  obtain ⟨W, hWsub, hWopen, hbW⟩ := mem_nhds_iff.mp hboth
  have hreal : {u : ℝ | (u : ℂ) ∈ W} ∈ 𝓝 b :=
    Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (hWopen.mem_nhds hbW)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hreal
  apply energyLandau_no_analytic_boundary hpos b hbelow habove hg.re_ofReal ε hε
  intro u hu
  have huW : (u : ℂ) ∈ W := hεsub (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hu.2)]
    linarith [hu.1])
  have huC : (u : ℂ) ≠ (b : ℂ) := by exact_mod_cast hu.2.ne
  have huN : W ∩ {w : ℂ | w ≠ (b : ℂ)} ∈ 𝓝 (u : ℂ) :=
    inter_mem (hWopen.mem_nhds huW) (isOpen_ne.mem_nhds huC)
  have hegu : G =ᶠ[𝓝 (u : ℂ)] g := by
    filter_upwards [huN] with w hw
    exact (hWsub hw.1).1 hw.2
  have hgm : g =ᶠ[𝓝[≠] (u : ℂ)] complexMGF X μ :=
    (hegu.filter_mono nhdsWithin_le_nhds).symm.trans
      (heq (u : ℂ) (by simpa using hu.2))
  have hgc : ContinuousAt g (u : ℂ) := (hWsub huW).2
  let d : ℝ := (u + b) / 2
  have hd : d < b := by dsimp [d]; linarith [hu.2]
  have hud : u < d := by dsimp [d]; linarith [hu.2]
  have hmc := (energyLandau_complexMGF_analyticAt hX hpos
    (hbelow d hd) (u : ℂ) (by simpa using hud)).continuousAt
  have hvEq : g (u : ℂ) = complexMGF X μ (u : ℂ) :=
    tendsto_nhds_unique (hgc.tendsto.mono_left nhdsWithin_le_nhds)
      ((hmc.tendsto.mono_left nhdsWithin_le_nhds).congr' hgm.symm)
  rw [hvEq, re_complexMGF_ofReal]

/-- With convergence forced below the threshold, the continuation has
no nonreal poles strictly inside that half-plane either. -/
theorem energyLandau_order_nonneg_below
    {X : Ω → ℝ} (hX : AEMeasurable X μ) (hpos : ∀ᵐ x ∂μ, 0 ≤ X x)
    {G : ℂ → ℂ} {a c : ℝ} (hca : c < a)
    (hc : c ∈ integrableExpSet X μ)
    (hG : ∀ z : ℂ, z.re < a → MeromorphicAt G z)
    (hreg : ∀ u : ℝ, u < a → 0 ≤ meromorphicOrderAt G (u : ℂ))
    (z₀ : ℂ) (hz₀ : z₀.re < c)
    (he : G =ᶠ[𝓝[≠] z₀] complexMGF X μ)
    (z : ℂ) (hz : z.re < a) :
    0 ≤ meromorphicOrderAt G z := by
  have hbelow := energyLandau_convergent_below_of_regular hX hpos hca hc hG hreg z₀ hz₀ he
  have hg := energyLandau_eventuallyEq_on_left hX hpos hbelow hG z₀
    (hz₀.trans hca) he z hz
  rw [meromorphicOrderAt_congr hg]
  let b : ℝ := (z.re + a) / 2
  have hb : b < a := by dsimp [b]; linarith
  have hzb : z.re < b := by dsimp [b]; linarith
  exact (energyLandau_complexMGF_analyticAt hX hpos (hbelow b hb) z hzb).meromorphicOrderAt_nonneg

end LandauPositiveMeasure


/-! ## The positive measure attached to a one-sided remainder bound -/

/-- The finite-cell remainder is measurable even at integer cutoffs. -/
theorem averagedEnergyRemainder_measurable : Measurable averagedEnergyRemainder := by
  have hn : Measurable (Nat.floor : ℝ → ℕ) := Nat.measurable_floor
  have hs : Measurable (fun t : ℝ =>
      ∑ b ∈ Finset.range (Nat.floor t), scaledGcdEnergy b) :=
    (measurable_of_countable (fun n : ℕ =>
      ∑ b ∈ Finset.range n, scaledGcdEnergy b)).comp hn
  have he : Measurable (fun t : ℝ => scaledGcdEnergy (Nat.floor t)) :=
    (measurable_of_countable scaledGcdEnergy).comp hn
  have hc : Measurable (fun t : ℝ => (Nat.floor t : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hn
  unfold averagedEnergyRemainder cutoffAverage
  fun_prop

/-- An eventual one-sided inequality is converted to a global
nonnegative weight above one by adding a constant. This avoids
any need to continue a finite-interval correction separately. -/
theorem energyLandau_exists_global_shift (e c a T : ℝ)
    (hc : 0 ≤ c) (hT : 1 ≤ T)
    (he : |e| = 1)
    (h : ∀ t : ℝ, T ≤ t → 0 ≤ e * averagedEnergyRemainder t + c * t ^ a) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ t : ℝ, 1 < t →
      0 ≤ e * averagedEnergyRemainder t + c * t ^ a + d := by
  let K := 8 * gcdEnergyMajorantTotal / 12 + 2 / 3 + varianceDensity
  have hK : 0 ≤ K := by
    dsimp [K]
    linarith [gcdEnergyMajorantTotal_nonneg, varianceDensity_pos]
  refine ⟨K * Real.sqrt T, mul_nonneg hK (Real.sqrt_nonneg _), ?_⟩
  intro t ht
  have ht0 : 0 ≤ t := by linarith
  by_cases htT : T ≤ t
  · exact add_nonneg (h t htT) (mul_nonneg hK (Real.sqrt_nonneg _))
  have hr := averagedEnergyRemainder_sqrt_bound t ht.le
  have hbound : |e * averagedEnergyRemainder t| ≤ K * Real.sqrt T := by
    rw [abs_mul, he, one_mul]
    exact hr.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_of_not_ge htT)) hK)
  have hc' : 0 ≤ c * t ^ a := mul_nonneg hc (Real.rpow_nonneg ht0 _)
  linarith [neg_abs_le (e * averagedEnergyRemainder t)]

noncomputable def energyLandauWeight (e c a d t : ℝ) : ℝ :=
  e * averagedEnergyRemainder t + c * t ^ a + d

/-- The nonnegative modified weight divided by the argument is the
density on the strict half-line. The logarithm is the nonnegative
variable for the exponential transform. -/
noncomputable def energyLandauMeasure (e c a d : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioi 1)).withDensity
    (fun t => ENNReal.ofReal (energyLandauWeight e c a d t / t))

theorem energyLandauWeight_measurable (e c a d : ℝ) :
    Measurable (energyLandauWeight e c a d) := by
  unfold energyLandauWeight
  have h := averagedEnergyRemainder_measurable
  fun_prop

theorem energyLandauMeasure_log_nonneg (e c a d : ℝ) :
    ∀ᵐ t ∂energyLandauMeasure e c a d, 0 ≤ Real.log t := by
  have h : ∀ᵐ t ∂volume.restrict (Set.Ioi (1 : ℝ)), 0 ≤ Real.log t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact Real.log_nonneg (le_of_lt ht)
  exact (withDensity_absolutelyContinuous _ _).ae_le h

/-- The weighted complex exponential is exactly the Mellin integrand
on the supporting half-line. -/
theorem energyLandau_density_smul_exp (e c a d : ℝ)
    (h : ∀ t : ℝ, 1 < t → 0 ≤ energyLandauWeight e c a d t)
    (w : ℂ) (t : ℝ) (ht : 1 < t) :
    (ENNReal.ofReal (energyLandauWeight e c a d t / t)).toReal •
      Complex.exp (w * (Real.log t : ℂ)) =
      (energyLandauWeight e c a d t : ℂ) * (t : ℂ) ^ (w - 1) := by
  have ht0 : 0 < t := by linarith
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  rw [ENNReal.toReal_ofReal (div_nonneg (h t ht) ht0.le),
    Complex.real_smul, Complex.ofReal_div, Complex.ofReal_log ht0.le]
  have hw : Complex.exp (w * Complex.log (t : ℂ)) = (t : ℂ) ^ w := by
    rw [Complex.cpow_def_of_ne_zero htC, mul_comm]
  rw [hw]
  have hp : (t : ℂ) ^ (w - 1) * (t : ℂ) = (t : ℂ) ^ w := by
    calc
      (t : ℂ) ^ (w - 1) * (t : ℂ) =
          (t : ℂ) ^ (w - 1) * (t : ℂ) ^ (1 : ℂ) := by rw [Complex.cpow_one]
      _ = (t : ℂ) ^ w := by
        rw [← Complex.cpow_add _ _ htC]
        congr 1 <;> ring
  rw [← hp]
  field_simp [htC]

/-- Equality of the exponential transform and the weighted Mellin
integral, with no change-of-variables or normalization assumption. -/
theorem energyLandau_complexMGF_eq_integral (e c a d : ℝ)
    (h : ∀ t : ℝ, 1 < t → 0 ≤ energyLandauWeight e c a d t) (w : ℂ) :
    complexMGF Real.log (energyLandauMeasure e c a d) w =
      ∫ t : ℝ in Set.Ioi 1,
        (energyLandauWeight e c a d t : ℂ) * (t : ℂ) ^ (w - 1) := by
  have hm : Measurable (fun t : ℝ =>
      ENNReal.ofReal (energyLandauWeight e c a d t / t)) := by
    have hh := energyLandauWeight_measurable e c a d
    fun_prop
  unfold complexMGF energyLandauMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact energyLandau_density_smul_exp e c a d h w t ht

/-- Integrability also transfers, independently of the equality
between totalized integrals. -/
theorem energyLandau_complexExp_integrable_iff (e c a d : ℝ)
    (h : ∀ t : ℝ, 1 < t → 0 ≤ energyLandauWeight e c a d t) (w : ℂ) :
    Integrable (fun t : ℝ => Complex.exp (w * (Real.log t : ℂ)))
        (energyLandauMeasure e c a d) ↔
      IntegrableOn (fun t : ℝ =>
        (energyLandauWeight e c a d t : ℂ) * (t : ℂ) ^ (w - 1)) (Set.Ioi 1) := by
  have hm : Measurable (fun t : ℝ =>
      ENNReal.ofReal (energyLandauWeight e c a d t / t)) := by
    have hh := energyLandauWeight_measurable e c a d
    fun_prop
  unfold energyLandauMeasure
  rw [integrable_withDensity_iff_integrable_smul' hm
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  exact integrableOn_congr_fun
    (fun t ht => energyLandau_density_smul_exp e c a d h w t ht) measurableSet_Ioi


/-- Mellin integrability and evaluation of a real power correction. -/
theorem energyLandau_power_mellin (k a : ℝ) (w : ℂ)
    (hw : w.re + a < 0) :
    IntegrableOn (fun t : ℝ => ((k * t ^ a : ℝ) : ℂ) *
      (t : ℂ) ^ (w - 1)) (Set.Ioi 1) ∧
    (∫ t : ℝ in Set.Ioi 1, ((k * t ^ a : ℝ) : ℂ) *
      (t : ℂ) ^ (w - 1)) = (k : ℂ) / (-w - (a : ℂ)) := by
  have hp : (w + (a : ℂ) - 1).re < -1 := by
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re]
    linarith
  have hi := (integrableOn_Ioi_cpow_of_lt hp (by norm_num : (0 : ℝ) < 1)).const_mul
    (k : ℂ)
  have he : Set.EqOn (fun t : ℝ => (k : ℂ) * (t : ℂ) ^ (w + (a : ℂ) - 1))
      (fun t : ℝ => ((k * t ^ a : ℝ) : ℂ) * (t : ℂ) ^ (w - 1)) (Set.Ioi 1) := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    change (k : ℂ) * (t : ℂ) ^ (w + (a : ℂ) - 1) =
      ((k * t ^ a : ℝ) : ℂ) * (t : ℂ) ^ (w - 1)
    rw [Complex.ofReal_mul, Complex.ofReal_cpow ht0.le, mul_assoc,
      ← Complex.cpow_add _ _ htC]
    congr 2 <;> ring
  refine ⟨IntegrableOn.congr_fun hi he measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi he, MeasureTheory.integral_const_mul,
    integral_Ioi_cpow_of_lt hp (by norm_num : (0 : ℝ) < 1)]
  rw [show w + (a : ℂ) - 1 + 1 = w + (a : ℂ) by ring,
    Complex.ofReal_one, Complex.one_cpow]
  have hne : w + (a : ℂ) ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hh
    linarith
  field_simp [hne, show -w - (a : ℂ) ≠ 0 by
    intro h
    apply hne
    linear_combination -h] <;> ring

/-- The constant correction is the power correction with exponent zero. -/
theorem energyLandau_constant_mellin (d : ℝ) (w : ℂ) (hw : w.re < 0) :
    IntegrableOn (fun t : ℝ => (d : ℂ) * (t : ℂ) ^ (w - 1)) (Set.Ioi 1) ∧
    (∫ t : ℝ in Set.Ioi 1, (d : ℂ) * (t : ℂ) ^ (w - 1)) = (d : ℂ) / (-w) := by
  simpa using energyLandau_power_mellin d 0 w (by simpa using hw)

/-- The reflected Mellin continuation in the exponential variable w. -/
noncomputable def energyLandauContinuation (e c a d : ℝ) (w : ℂ) : ℂ :=
  (e : ℂ) * energyRemainderContinuation (-w) +
    (c : ℂ) / (-w - (a : ℂ)) + (d : ℂ) / (-w)

theorem energyLandauWeight_mellin (e c a d : ℝ) (w : ℂ)
    (hw : w.re < -1) (ha : w.re + a < 0) :
    IntegrableOn (fun t : ℝ => (energyLandauWeight e c a d t : ℂ) *
      (t : ℂ) ^ (w - 1)) (Set.Ioi 1) ∧
    (∫ t : ℝ in Set.Ioi 1, (energyLandauWeight e c a d t : ℂ) *
      (t : ℂ) ^ (w - 1)) = energyLandauContinuation e c a d w := by
  have hn : 1 < (-w).re := by rw [Complex.neg_re]; linarith
  have hR := averagedEnergyRemainder_mellin (-w) hn
  have hR' : IntegrableOn (fun t : ℝ => (averagedEnergyRemainder t : ℂ) *
      (t : ℂ) ^ (w - 1)) (Set.Ioi 1) := by simpa only [neg_neg] using hR.1
  have hP := energyLandau_power_mellin c a w ha
  have hD := energyLandau_constant_mellin d w (by linarith)
  have heq : (fun t : ℝ => (energyLandauWeight e c a d t : ℂ) * (t : ℂ) ^ (w - 1)) =
      (fun t : ℝ => (e : ℂ) * ((averagedEnergyRemainder t : ℂ) * (t : ℂ) ^ (w - 1)) +
        ((c * t ^ a : ℝ) : ℂ) * (t : ℂ) ^ (w - 1) +
        (d : ℂ) * (t : ℂ) ^ (w - 1)) := by
    funext t
    unfold energyLandauWeight
    push_cast
    ring
  rw [heq]
  refine ⟨((hR'.const_mul (e : ℂ)).add hP.1).add hD.1, ?_⟩
  have hRP : IntegrableOn (fun t : ℝ =>
      (e : ℂ) * ((averagedEnergyRemainder t : ℂ) * (t : ℂ) ^ (w - 1)) +
      ((c * t ^ a : ℝ) : ℂ) * (t : ℂ) ^ (w - 1)) (Set.Ioi 1) :=
    (hR'.const_mul (e : ℂ)).add hP.1
  rw [MeasureTheory.integral_add hRP hD.1,
    MeasureTheory.integral_add (hR'.const_mul (e : ℂ)) hP.1,
    MeasureTheory.integral_const_mul, hP.2, hD.2,
    energyLandauContinuation, energyRemainderContinuation_eq_mellin (-w) hn,
    energyRemainderMellin_eq_integral]
  simp only [neg_neg]

/-- Initial agreement and genuine convergence for the positive measure. -/
theorem energyLandau_initial (e c a d : ℝ)
    (h : ∀ t : ℝ, 1 < t → 0 ≤ energyLandauWeight e c a d t) (w : ℂ)
    (hw : w.re < -1) (ha : w.re + a < 0) :
    Integrable (fun t : ℝ => Complex.exp (w * (Real.log t : ℂ)))
      (energyLandauMeasure e c a d) ∧
    complexMGF Real.log (energyLandauMeasure e c a d) w =
      energyLandauContinuation e c a d w := by
  have hi := energyLandauWeight_mellin e c a d w hw ha
  exact ⟨(energyLandau_complexExp_integrable_iff e c a d h w).2 hi.1,
    (energyLandau_complexMGF_eq_integral e c a d h w).trans hi.2⟩

theorem energyLandau_initial_real (e c a d u : ℝ)
    (h : ∀ t : ℝ, 1 < t → 0 ≤ energyLandauWeight e c a d t)
    (hu : u < -1) (ha : u + a < 0) :
    u ∈ integrableExpSet Real.log (energyLandauMeasure e c a d) := by
  have hi := (energyLandau_initial e c a d h (u : ℂ)
    (by simpa using hu) (by simpa using ha)).1.norm
  change Integrable (fun t : ℝ => Real.exp (u * Real.log t))
    (energyLandauMeasure e c a d)
  simpa only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] using hi

/-- Reflection preserves meromorphicity; the two rational
corrections are meromorphic everywhere. -/
theorem energyLandauContinuation_meromorphicAt (e c a d : ℝ) (w : ℂ)
    (hw : w.re < 0) : MeromorphicAt (energyLandauContinuation e c a d) w := by
  have hn : 0 < (-w).re := by rw [Complex.neg_re]; linarith
  have hneg : AnalyticAt ℂ (fun z : ℂ => -z) w := by fun_prop
  have hR : MeromorphicAt (fun z : ℂ => energyRemainderContinuation (-z)) w :=
    (energyRemainderContinuation_meromorphicAt (-w) hn).comp_analyticAt hneg
  have h1 : AnalyticAt ℂ (fun z : ℂ => -z - (a : ℂ)) w := by fun_prop
  have he : AnalyticAt ℂ (fun _ : ℂ => (e : ℂ)) w := analyticAt_const
  have hc : AnalyticAt ℂ (fun _ : ℂ => (c : ℂ)) w := analyticAt_const
  have hd : AnalyticAt ℂ (fun _ : ℂ => (d : ℂ)) w := analyticAt_const
  change MeromorphicAt ((fun _ : ℂ => (e : ℂ)) *
    (fun z : ℂ => energyRemainderContinuation (-z)) +
    (fun _ : ℂ => (c : ℂ)) / (fun z : ℂ => -z - (a : ℂ)) +
    (fun _ : ℂ => (d : ℂ)) / (fun z : ℂ => -z)) w
  exact ((he.meromorphicAt.mul hR).add (hc.meromorphicAt.div h1.meromorphicAt)).add
    (hd.meromorphicAt.div hneg.meromorphicAt)

/-- Reflection in the exponential variable preserves orders. -/
theorem energyLandau_reflected_order (w : ℂ) :
    meromorphicOrderAt (fun z : ℂ => energyRemainderContinuation (-z)) w =
      meromorphicOrderAt energyRemainderContinuation (-w) := by
  have h : AnalyticAt ℂ (fun z : ℂ => -z) w := by fun_prop
  have hd : deriv (fun z : ℂ => -z) w ≠ 0 := by
    rw [show deriv (fun z : ℂ => -z) w = -1 from
      (hasDerivAt_id w).neg.deriv]
    norm_num
  exact meromorphicOrderAt_comp_of_deriv_ne_zero (f := energyRemainderContinuation) h hd

end TruncatedSieveFlux
