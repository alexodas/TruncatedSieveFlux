module

public import VarianceResearch
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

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

end TruncatedSieveFlux
