module

public import SieveSupport

public section

namespace TruncatedSieveFlux

/-!
# Periodic Möbius rounding errors: positive linear variance asymptotic

This module proves the exact variance identity, the square-root error
for the GCD energy, the bounded harmonic correction, and positivity of
the leading coefficient. The final theorem is
periodicVariance_positive_linear_asymptotic, with the explicit lower
bound in varianceDensity_ge_one_over_384.

Supporting results include earlier fourth-moment identities and bounds.
The stronger uniform O(B^2) fourth-moment question is not proved.
SieveSupport supplies the finite arithmetic identities used below.
-/

/-- The finite rounding error, equal to the Möbius fractional-part sum. -/
noncomputable def roundingError (M B : ℕ) : ℝ :=
  (M : ℝ) * harmonicMoebiusMass B - floorWeightedMoebiusMass M B

/-- Exact expression as a Möbius-weighted sum of rational fractional parts.
For positive d, (M % d) / d is exactly the fractional part of M / d. -/
theorem roundingError_eq_mod_sum (M B : ℕ) :
    roundingError M B =
      ∑ d ∈ Finset.Icc 1 B,
        moebiusReal d * (((M % d : ℕ) : ℝ) / (d : ℝ)) := by
  unfold roundingError
  exact harmonic_floor_discrepancy_eq_mod_sum M B


/-! ## Exact arithmetic periodicity of the rounding error -/

/-- A common multiple of all positive d ≤ B is a period of the
Möbius-weighted rounding discrepancy. -/
theorem roundingError_add_common_period
    (M B T : ℕ)
    (hT : ∀ d ∈ Finset.Icc 1 B, d ∣ T) :
    roundingError (M + T) B = roundingError M B := by
  rw [roundingError_eq_mod_sum, roundingError_eq_mod_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hmod : T % d = 0 := Nat.mod_eq_zero_of_dvd (hT d hd)
  have hadd : (M + T) % d = M % d := by
    simp [Nat.add_mod, hmod]
  rw [hadd]

/-- In particular, B! is a valid period for every integer cutoff B. -/
theorem roundingError_add_factorial (M B : ℕ) :
    roundingError (M + B.factorial) B = roundingError M B := by
  apply roundingError_add_common_period
  intro d hd
  exact Nat.dvd_factorial (Finset.mem_Icc.mp hd).1
    (Finset.mem_Icc.mp hd).2

/-- The normalized mean over a finite interval starting at zero. -/
noncomputable def empiricalErrorMean (B H : ℕ) : ℝ :=
  (∑ m ∈ Finset.range H, roundingError m B) / (H : ℝ)

/-- The corresponding centered fourth empirical moment. -/
noncomputable def empiricalFourthMoment (B H : ℕ) : ℝ :=
  (∑ m ∈ Finset.range H,
    (roundingError m B - empiricalErrorMean B H) ^ 4) / (H : ℝ)


/-! ## Centering as a sum of centered modular fractions -/

/-- The empirical mean of a single rational fractional-part summand. -/
noncomputable def modularFractionMean (d H : ℕ) : ℝ :=
  (∑ n ∈ Finset.range H, (((n % d : ℕ) : ℝ) / (d : ℝ))) / (H : ℝ)

/-- The exact average of a rational fractional part over one complete
modulus: 0, 1/d, ..., (d-1)/d. -/
theorem modularFractionMean_self (d : ℕ) (hd : 0 < d) :
    modularFractionMean d d =
      (((d - 1 : ℕ) : ℝ) / (2 * (d : ℝ))) := by
  have hne : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hsum :
      (∑ n ∈ Finset.range d, (n : ℝ)) * 2 =
        (d : ℝ) * (((d - 1 : ℕ) : ℝ)) := by
    have hnat := congrArg (fun z : ℕ => (z : ℝ))
      (Finset.sum_range_id_mul_two d)
    simpa using hnat
  have hmod :
      (∑ n ∈ Finset.range d, (((n % d : ℕ) : ℝ) / (d : ℝ))) =
        ∑ n ∈ Finset.range d, ((n : ℝ) / (d : ℝ)) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hn)]
  unfold modularFractionMean
  rw [hmod, ← Finset.sum_div]
  have hsum' := congrArg (fun z : ℝ => z * (d : ℝ)) hsum
  calc
    ((∑ n ∈ Finset.range d, (n : ℝ)) / (d : ℝ)) / (d : ℝ) =
        (∑ n ∈ Finset.range d, (n : ℝ)) / ((d : ℝ) * (d : ℝ)) := by
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
    _ = (((d - 1 : ℕ) : ℝ) / (2 * (d : ℝ))) := by
          apply (div_eq_div_iff (mul_ne_zero hne hne)
            (mul_ne_zero (by norm_num) hne)).2
          nlinarith [hsum']

/-- Summing the fractional parts over q complete cycles gives q copies
of the sum over the basic modulus. -/
private theorem modularFraction_sum_mul (d q : ℕ) :
    (∑ n ∈ Finset.range (q * d), (((n % d : ℕ) : ℝ) / (d : ℝ))) =
      (q : ℝ) * ∑ n ∈ Finset.range d, (((n % d : ℕ) : ℝ) / (d : ℝ)) := by
  let f : ℕ → ℝ := fun n => (((n % d : ℕ) : ℝ) / (d : ℝ))
  change (∑ n ∈ Finset.range (q * d), f n) =
    (q : ℝ) * ∑ n ∈ Finset.range d, f n
  induction q with
  | zero => simp
  | succ q ih =>
      calc
        (∑ n ∈ Finset.range (q.succ * d), f n) =
            (∑ n ∈ Finset.range (q * d), f n) +
            (∑ n ∈ Finset.range d, f (q * d + n)) := by
              simpa only [Nat.succ_mul] using
                (Finset.sum_range_add f (q * d) d)
        _ = (∑ n ∈ Finset.range (q * d), f n) +
            (∑ n ∈ Finset.range d, f n) := by
              congr 1
              apply Finset.sum_congr rfl
              intro n hn
              simp [f, Nat.add_mod, Nat.mul_mod]
        _ = (q.succ : ℝ) * ∑ n ∈ Finset.range d, f n := by
              rw [ih]
              push_cast
              ring

/-- Every positive integer multiple of d has the same average fractional
part as one basic d-period. -/
theorem modularFractionMean_multiple (d q : ℕ) (hd : 0 < d) (hq : 0 < q) :
    modularFractionMean d (q * d) =
      (((d - 1 : ℕ) : ℝ) / (2 * (d : ℝ))) := by
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hbase := modularFractionMean_self d hd
  unfold modularFractionMean at hbase ⊢
  rw [modularFraction_sum_mul d q, Nat.cast_mul]
  calc
    ((q : ℝ) *
      (∑ n ∈ Finset.range d, (((n % d : ℕ) : ℝ) / (d : ℝ)))) /
        ((q : ℝ) * (d : ℝ)) =
      (∑ n ∈ Finset.range d, (((n % d : ℕ) : ℝ) / (d : ℝ))) / (d : ℝ) := by
        field_simp [hqne, hdne]
    _ = (((d - 1 : ℕ) : ℝ) / (2 * (d : ℝ))) := hbase

/-- Exact regrouping: averaging the Möbius sum amounts to summing the
averages of its individual rational fractional-part terms. -/
theorem empiricalErrorMean_eq_weighted_modular_means (B H : ℕ) :
    empiricalErrorMean B H =
      ∑ d ∈ Finset.Icc 1 B, moebiusReal d * modularFractionMean d H := by
  classical
  unfold empiricalErrorMean modularFractionMean
  simp_rw [roundingError_eq_mod_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  simp only [div_eq_mul_inv]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  ring

/-- Exact Möbius rounding-error mean on any positive common period.
The mean is independent of which common multiple is chosen. -/
theorem empiricalErrorMean_common_period
    (B T : ℕ) (hTpos : 0 < T)
    (hT : ∀ d ∈ Finset.Icc 1 B, d ∣ T) :
    empiricalErrorMean B T =
      ∑ d ∈ Finset.Icc 1 B,
        moebiusReal d * (((d - 1 : ℕ) : ℝ) / (2 * (d : ℝ))) := by
  rw [empiricalErrorMean_eq_weighted_modular_means]
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨q, hq⟩ := hT d hd
  have hqpos : 0 < q := by
    by_contra hn
    have hqzero : q = 0 := by omega
    have hTzero : T = 0 := by simpa [hqzero] using hq
    omega
  rw [hq, Nat.mul_comm d q, modularFractionMean_multiple d q
    (Finset.mem_Icc.mp hd).1 hqpos]

/-- B! is a concrete common period, so its mean has a fully explicit
expression in the Möbius coefficients and the divisor indices. -/
theorem empiricalErrorMean_factorial (B : ℕ) :
    empiricalErrorMean B B.factorial =
      ∑ d ∈ Finset.Icc 1 B,
        moebiusReal d * (((d - 1 : ℕ) : ℝ) / (2 * (d : ℝ))) := by
  apply empiricalErrorMean_common_period B B.factorial (Nat.factorial_pos B)
  intro d hd
  exact Nat.dvd_factorial (Finset.mem_Icc.mp hd).1
    (Finset.mem_Icc.mp hd).2

/-- Exact centering formula for the Möbius error on every positive
common period. The subtracted mean is independent of the chosen period. -/
theorem centered_roundingError_common_period (M B T : ℕ)
    (hTpos : 0 < T) (hT : ∀ d ∈ Finset.Icc 1 B, d ∣ T) :
    roundingError M B - empiricalErrorMean B T =
      ∑ d ∈ Finset.Icc 1 B,
        moebiusReal d *
          ((((M % d : ℕ) : ℝ) / (d : ℝ)) -
            (((d - 1 : ℕ) : ℝ) / (2 * (d : ℝ)))) := by
  rw [roundingError_eq_mod_sum,
    empiricalErrorMean_common_period B T hTpos hT,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  ring

/-- Each centered error is a weighted sum of centered modular fractions.
This is the direct starting point for a fourth-order correlation expansion. -/
theorem centered_roundingError_eq_modular_sum (M B H : ℕ) :
    roundingError M B - empiricalErrorMean B H =
      ∑ d ∈ Finset.Icc 1 B,
        moebiusReal d *
          ((((M % d : ℕ) : ℝ) / (d : ℝ)) - modularFractionMean d H) := by
  rw [roundingError_eq_mod_sum, empiricalErrorMean_eq_weighted_modular_means]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  ring


/-! ## Fourth-order expansion of a finite weighted sum -/

/-- A purely algebraic expansion of a fourth power as an ordered
four-fold sum. It does not impose any cancellation. -/
private theorem fourth_power_finset_sum (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ s, f d) ^ 4 =
      ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s,
        f a * f b * f c * f d := by
  simp only [pow_succ, pow_zero, mul_one,
    Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]


/-- The local centered rational fractional part at a fixed divisor. -/
noncomputable def centeredModularFraction (M d H : ℕ) : ℝ :=
  (((M % d : ℕ) : ℝ) / (d : ℝ)) - modularFractionMean d H

/-- Public centered-signal expansion in terms of the modular summands.
This form avoids unfolding the centered fraction in other modules. -/
theorem centered_roundingError_eq_centeredModular_sum (M B T : ℕ) :
    roundingError M B - empiricalErrorMean B T =
      ∑ d ∈ Finset.Icc 1 B, moebiusReal d * centeredModularFraction M d T := by
  simpa only [centeredModularFraction] using centered_roundingError_eq_modular_sum M B T

/-- The exact fourth-moment tensor prior to any analytic cancellation:
this identity isolates the four-divisor correlations that would need
to be bounded to obtain O(B²) instead of the trivial O(B⁴). -/
theorem empiricalFourthMoment_eq_fourfold_sum (B H : ℕ) :
    empiricalFourthMoment B H =
      (∑ m ∈ Finset.range H,
        ∑ a ∈ Finset.Icc 1 B,
        ∑ b ∈ Finset.Icc 1 B,
        ∑ c ∈ Finset.Icc 1 B,
        ∑ d ∈ Finset.Icc 1 B,
          (moebiusReal a * centeredModularFraction m a H) *
          (moebiusReal b * centeredModularFraction m b H) *
          (moebiusReal c * centeredModularFraction m c H) *
          (moebiusReal d * centeredModularFraction m d H)) / (H : ℝ) := by
  unfold empiricalFourthMoment
  apply congrArg (fun y : ℝ => y / (H : ℝ))
  apply Finset.sum_congr rfl
  intro m hm
  rw [centered_roundingError_eq_modular_sum]
  change (∑ d ∈ Finset.Icc 1 B,
      moebiusReal d * centeredModularFraction m d H) ^ 4 = _
  exact fourth_power_finset_sum (Finset.Icc 1 B)
    (fun d => moebiusReal d * centeredModularFraction m d H)


/-! ## Second moment and two-divisor correlations -/

/-- The empirical centered second moment (variance) of the rounding error. -/
noncomputable def empiricalSecondMoment (B H : ℕ) : ℝ :=
  (∑ m ∈ Finset.range H,
    (roundingError m B - empiricalErrorMean B H) ^ 2) / (H : ℝ)

/-- Finite empirical covariance of the modular fractions for two moduli. -/
noncomputable def empiricalModularCovariance (a b H : ℕ) : ℝ :=
  (∑ m ∈ Finset.range H,
    centeredModularFraction m a H * centeredModularFraction m b H) / (H : ℝ)

/-- Public finite-sum expansion of the modular covariance, allowing
research modules to use the empirical definition without unfolding it. -/
theorem empiricalModularCovariance_eq_sum (a b H : ℕ) :
    empiricalModularCovariance a b H =
      (∑ m ∈ Finset.range H,
        centeredModularFraction m a H * centeredModularFraction m b H) / (H : ℝ) := by
  rfl

/-- Exact pairwise expansion of the centered second moment. This exposes the
two-modulus correlations to be evaluated in the next arithmetic step. -/
theorem empiricalSecondMoment_eq_pairwise_sum (B H : ℕ) :
    empiricalSecondMoment B H =
      (∑ m ∈ Finset.range H,
        ∑ a ∈ Finset.Icc 1 B,
        ∑ b ∈ Finset.Icc 1 B,
          (moebiusReal a * centeredModularFraction m a H) *
          (moebiusReal b * centeredModularFraction m b H)) / (H : ℝ) := by
  unfold empiricalSecondMoment
  apply congrArg (fun y : ℝ => y / (H : ℝ))
  apply Finset.sum_congr rfl
  intro m hm
  rw [centered_roundingError_eq_modular_sum]
  change (∑ d ∈ Finset.Icc 1 B,
      moebiusReal d * centeredModularFraction m d H) ^ 2 = _
  simpa only [pow_two] using
    (Finset.sum_mul_sum (Finset.Icc 1 B) (Finset.Icc 1 B)
      (fun d => moebiusReal d * centeredModularFraction m d H)
      (fun d => moebiusReal d * centeredModularFraction m d H))


/-- Exact expression for the finite centered variance as a quadratic form
in the pairwise modular covariances. -/
theorem empiricalSecondMoment_eq_covariance_sum (B H : ℕ) :
    empiricalSecondMoment B H =
      ∑ a ∈ Finset.Icc 1 B,
      ∑ b ∈ Finset.Icc 1 B,
        (moebiusReal a * moebiusReal b) *
          empiricalModularCovariance a b H := by
  classical
  rw [empiricalSecondMoment_eq_pairwise_sum]
  calc
    (∑ m ∈ Finset.range H,
        ∑ a ∈ Finset.Icc 1 B,
        ∑ b ∈ Finset.Icc 1 B,
          (moebiusReal a * centeredModularFraction m a H) *
            (moebiusReal b * centeredModularFraction m b H)) / (H : ℝ) =
      (∑ a ∈ Finset.Icc 1 B,
        ∑ b ∈ Finset.Icc 1 B,
        ∑ m ∈ Finset.range H,
          (moebiusReal a * centeredModularFraction m a H) *
            (moebiusReal b * centeredModularFraction m b H)) / (H : ℝ) := by
        apply congrArg (fun z : ℝ => z / (H : ℝ))
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_comm]
    _ = ∑ a ∈ Finset.Icc 1 B,
        ∑ b ∈ Finset.Icc 1 B,
        (moebiusReal a * moebiusReal b) *
          empiricalModularCovariance a b H := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro b hb
        unfold empiricalModularCovariance
        calc
          (∑ m ∈ Finset.range H,
              (moebiusReal a * centeredModularFraction m a H) *
                (moebiusReal b * centeredModularFraction m b H)) / (H : ℝ) =
            ((moebiusReal a * moebiusReal b) *
              ∑ m ∈ Finset.range H,
                centeredModularFraction m a H *
                  centeredModularFraction m b H) / (H : ℝ) := by
                congr 1
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro m hm
                ring
          _ = (moebiusReal a * moebiusReal b) *
                ((∑ m ∈ Finset.range H,
                  centeredModularFraction m a H *
                    centeredModularFraction m b H) / (H : ℝ)) := by ring

/-- A centered second moment is nonnegative on every finite interval,
with no arithmetic hypotheses. -/
theorem empiricalSecondMoment_nonneg (B H : ℕ) :
    0 ≤ empiricalSecondMoment B H := by
  unfold empiricalSecondMoment
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro m hm
    positivity
  · positivity

/-- Empirical modular covariance is symmetric. -/
theorem empiricalModularCovariance_comm (a b H : ℕ) :
    empiricalModularCovariance a b H =
      empiricalModularCovariance b a H := by
  unfold empiricalModularCovariance
  apply congrArg (fun y : ℝ => y / (H : ℝ))
  apply Finset.sum_congr rfl
  intro m hm
  ring

/-- Real form of the classical finite sum of squares. -/
private theorem sum_range_square_real (d : ℕ) :
    (∑ m ∈ Finset.range d, (m : ℝ) ^ 2) * 6 =
      (d : ℝ) * ((d : ℝ) - 1) * (2 * (d : ℝ) - 1) := by
  induction d with
  | zero => norm_num
  | succ d ih =>
      simp only [Finset.sum_range_succ, Nat.cast_succ]
      nlinarith [ih]


/-- Diagonal modular covariance over one complete modulus.
This is the classical variance (d²-1)/(12d²) of the discrete uniform grid. -/
theorem empiricalModularCovariance_diagonal (d : ℕ) (hd : 0 < d) :
    empiricalModularCovariance d d d =
      (((d : ℝ) ^ 2 - 1) / (12 * (d : ℝ) ^ 2)) := by
  let D : ℝ := (d : ℝ)
  let C : ℝ := (((d - 1 : ℕ) : ℝ) / (2 * D))
  let S₁ : ℝ := ∑ m ∈ Finset.range d, (m : ℝ)
  let S₂ : ℝ := ∑ m ∈ Finset.range d, (m : ℝ) ^ 2
  have hD : D ≠ 0 := by
    dsimp [D]
    exact_mod_cast (Nat.ne_of_gt hd)
  have hsubNat : 1 ≤ d := hd
  have hsub : (((d - 1 : ℕ) : ℝ)) = D - 1 := by
    dsimp [D]
    rw [Nat.cast_sub hsubNat]
    norm_num
  have hS₁ : S₁ * 2 = D * (D - 1) := by
    dsimp [S₁, D]
    have hnat := congrArg (fun z : ℕ => (z : ℝ))
      (Finset.sum_range_id_mul_two d)
    simpa [hsub] using hnat
  have hS₂ : S₂ * 6 = D * (D - 1) * (2 * D - 1) := by
    exact sum_range_square_real d
  have hC : C = (D - 1) / (2 * D) := by
    dsimp [C]
    rw [hsub]
  have hcov :
      empiricalModularCovariance d d d =
        (∑ m ∈ Finset.range d, ((m : ℝ) / D - C) ^ 2) / D := by
    unfold empiricalModularCovariance
    apply congrArg (fun y : ℝ => y / (d : ℝ))
    apply Finset.sum_congr rfl
    intro m hm
    simp only [centeredModularFraction, modularFractionMean_self d hd,
      Nat.mod_eq_of_lt (Finset.mem_range.mp hm)]
    dsimp [D, C]
    ring
  have hsum :
      (∑ m ∈ Finset.range d, ((m : ℝ) / D - C) ^ 2) =
        S₂ / D ^ 2 - (2 * C / D) * S₁ + D * C ^ 2 := by
    have hterm (m : ℕ) :
        ((m : ℝ) / D - C) ^ 2 =
          (m : ℝ) ^ 2 / D ^ 2 - (2 * C / D) * (m : ℝ) + C ^ 2 := by ring
    calc
      (∑ m ∈ Finset.range d, ((m : ℝ) / D - C) ^ 2) =
          ∑ m ∈ Finset.range d,
            ((m : ℝ) ^ 2 / D ^ 2 - (2 * C / D) * (m : ℝ) + C ^ 2) := by
              apply Finset.sum_congr rfl
              intro m hm
              exact hterm m
      _ = S₂ / D ^ 2 - (2 * C / D) * S₁ + D * C ^ 2 := by
              dsimp [S₁, S₂, D]
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
                div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum,
                Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hcov, hsum, hC]
  dsimp [D]
  field_simp
  nlinarith [hS₁, hS₂,
    congrArg (fun x : ℝ => x * (D - 1)) hS₁]

/-- Reuse of the already verified quantitative rounding bound. -/
theorem abs_roundingError_le (M B : ℕ) :
    |roundingError M B| ≤ (B : ℝ) := by
  unfold roundingError
  simpa only [abs_sub_comm] using
    (moebius_floor_rounding_error_le M B)

/-- Bounding the empirical mean by the uniform pointwise bound. -/
theorem abs_empiricalErrorMean_le (B H : ℕ) (hH : 0 < H) :
    |empiricalErrorMean B H| ≤ (B : ℝ) := by
  have hpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  unfold empiricalErrorMean
  rw [abs_div, abs_of_nonneg (le_of_lt hpos)]
  apply (div_le_iff₀ hpos).2
  calc
    |∑ m ∈ Finset.range H, roundingError m B| ≤
      ∑ m ∈ Finset.range H, |roundingError m B| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range H, (B : ℝ) := by
      apply Finset.sum_le_sum
      intro m hm
      exact abs_roundingError_le m B
    _ = (B : ℝ) * (H : ℝ) := by simp [mul_comm]

/-! ## Quantitative fourth-moment reductions -/

/-- The centered rational fractional part is bounded by one half.
Unlike an empirical centering, the midpoint of a full modulus is explicit. -/
private theorem abs_centered_modular_fraction_le_half
    (M d : ℕ) (hd : 0 < d) :
    |((M % d : ℕ) : ℝ) / (d : ℝ) -
       (((d - 1 : ℕ) : ℝ) / (2 * (d : ℝ)))| ≤ (1 / 2 : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hle : M % d ≤ d - 1 := by
    have hmod := Nat.mod_lt M hd
    omega
  have hleR : (((M % d : ℕ) : ℝ)) ≤ (((d - 1 : ℕ) : ℝ)) := by
    exact_mod_cast hle
  have htop : (((d - 1 : ℕ) : ℝ)) ≤ (d : ℝ) := by
    exact_mod_cast Nat.sub_le d 1
  have hfrac0 : (0 : ℝ) ≤ (((M % d : ℕ) : ℝ) / (d : ℝ)) := by
    positivity
  have hfrac_le :
      (((M % d : ℕ) : ℝ) / (d : ℝ)) ≤
        (((d - 1 : ℕ) : ℝ) / (d : ℝ)) := by
    apply (div_le_div_iff₀ hdR hdR).2
    nlinarith [hleR]
  have hcenter :
      (((d - 1 : ℕ) : ℝ) / (2 * (d : ℝ))) ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))).2
    nlinarith [htop]
  have hdouble :
      (((d - 1 : ℕ) : ℝ) / (d : ℝ)) =
        2 * (((d - 1 : ℕ) : ℝ) / (2 * (d : ℝ))) := by
    field_simp [ne_of_gt hdR] <;> ring
  apply abs_le.mpr
  constructor <;> linarith

/-- Sharp uniform half-size upper bound for the centered rounding error
on every positive common period. -/
theorem abs_centered_roundingError_common_period_le_half
    (M B T : ℕ) (hTpos : 0 < T)
    (hT : ∀ d ∈ Finset.Icc 1 B, d ∣ T) :
    |roundingError M B - empiricalErrorMean B T| ≤ (B : ℝ) / 2 := by
  rw [centered_roundingError_common_period M B T hTpos hT]
  calc
    |∑ d ∈ Finset.Icc 1 B,
      moebiusReal d *
        (((M % d : ℕ) : ℝ) / (d : ℝ) -
          (((d - 1 : ℕ) : ℝ) / (2 * (d : ℝ))))| ≤
        ∑ d ∈ Finset.Icc 1 B,
          |moebiusReal d *
            (((M % d : ℕ) : ℝ) / (d : ℝ) -
              (((d - 1 : ℕ) : ℝ) / (2 * (d : ℝ))))| :=
                Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 B, (1 / 2 : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      rw [abs_mul]
      calc
        |moebiusReal d| *
          |((M % d : ℕ) : ℝ) / (d : ℝ) -
            (((d - 1 : ℕ) : ℝ) / (2 * (d : ℝ)))| ≤
          1 * (1 / 2 : ℝ) := by
            apply mul_le_mul (moebiusReal_abs_le_one d)
              (abs_centered_modular_fraction_le_half M d
                (Finset.mem_Icc.mp hd).1)
              (abs_nonneg _) (by norm_num)
        _ = (1 / 2 : ℝ) := by ring
    _ = (B : ℝ) / 2 := by
      simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] <;> ring

/-- A fourth moment on any complete common period is dominated by its
variance times B²/4. This reduces the power-four problem to a
second-moment estimate, but it is not by itself an O(B³) theorem. -/
theorem empiricalFourthMoment_le_secondMoment_mul
    (B T : ℕ) (hTpos : 0 < T)
    (hT : ∀ d ∈ Finset.Icc 1 B, d ∣ T) :
    empiricalFourthMoment B T ≤
      ((B : ℝ) / 2) ^ 2 * empiricalSecondMoment B T := by
  have hTreal : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hTpos
  have hpoint (m : ℕ) :
      (roundingError m B - empiricalErrorMean B T)^4 ≤
        ((B : ℝ) / 2)^2 *
          (roundingError m B - empiricalErrorMean B T)^2 := by
    let z := roundingError m B - empiricalErrorMean B T
    have hz : |z| ≤ (B : ℝ) / 2 :=
      abs_centered_roundingError_common_period_le_half m B T hTpos hT
    have hsq : z^2 ≤ ((B : ℝ) / 2)^2 := by
      have hsqabs : z^2 = |z|^2 := by
        rcases le_total 0 z with hp | hp
        · rw [abs_of_nonneg hp]
        · rw [abs_of_nonpos hp]
          ring
      calc
        z^2 = |z|^2 := hsqabs
        _ ≤ ((B : ℝ) / 2)^2 := by gcongr
    change z ^ 4 ≤ ((B : ℝ) / 2)^2 * z^2
    calc
      z^4 = z^2 * z^2 := by ring
      _ ≤ ((B : ℝ) / 2)^2 * z^2 :=
        mul_le_mul_of_nonneg_right hsq (sq_nonneg z)
  unfold empiricalFourthMoment empiricalSecondMoment
  calc
    (∑ m ∈ Finset.range T,
      (roundingError m B - empiricalErrorMean B T)^4) / (T : ℝ) ≤
        (∑ m ∈ Finset.range T,
          ((B : ℝ) / 2)^2 *
            (roundingError m B - empiricalErrorMean B T)^2) / (T : ℝ) := by
          apply div_le_div_of_nonneg_right
            (Finset.sum_le_sum (fun m hm => hpoint m))
            (le_of_lt hTreal)
    _ = ((B : ℝ) / 2)^2 *
          ((∑ m ∈ Finset.range T,
            (roundingError m B - empiricalErrorMean B T)^2) / (T : ℝ)) := by
          rw [← Finset.mul_sum]
          ring

/-- An unconditional improvement of the previous *constant* 16B⁴:
over a complete common period the centered fourth moment is at most
B⁴/16. Its exponent is still 4, not the conjectural exponent 2. -/
theorem empiricalFourthMoment_le_half_quartic
    (B T : ℕ) (hTpos : 0 < T)
    (hT : ∀ d ∈ Finset.Icc 1 B, d ∣ T) :
    empiricalFourthMoment B T ≤ ((B : ℝ) / 2)^4 := by
  have hTreal : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hTpos
  have hpoint (m : ℕ) :
      (roundingError m B - empiricalErrorMean B T)^4 ≤
        ((B : ℝ) / 2)^4 := by
    have habs := abs_centered_roundingError_common_period_le_half
      m B T hTpos hT
    calc
      (roundingError m B - empiricalErrorMean B T)^4 =
          |roundingError m B - empiricalErrorMean B T|^4 := by
            rcases le_total 0 (roundingError m B - empiricalErrorMean B T)
              with ht | ht
            · rw [abs_of_nonneg ht]
            · rw [abs_of_nonpos ht]
              ring
      _ ≤ ((B : ℝ) / 2)^4 := by gcongr
  unfold empiricalFourthMoment
  apply (div_le_iff₀ hTreal).2
  calc
    ∑ m ∈ Finset.range T,
      (roundingError m B - empiricalErrorMean B T)^4 ≤
        ∑ m ∈ Finset.range T, ((B : ℝ) / 2)^4 := by
          apply Finset.sum_le_sum
          intro m hm
          exact hpoint m
    _ = ((B : ℝ) / 2)^4 * (T : ℝ) := by simp [mul_comm]

/-- Conditional exponent improvement: a linear variance bound on full
periods would imply a cubic fourth-moment bound. The variance premise
has NOT been established here. -/
theorem empiricalFourthMoment_le_cubic_of_variance_le
    (B T : ℕ) (C : ℝ) (hTpos : 0 < T)
    (hT : ∀ d ∈ Finset.Icc 1 B, d ∣ T)
    (hVariance : empiricalSecondMoment B T ≤ C * (B : ℝ)) :
    empiricalFourthMoment B T ≤ (C / 4) * (B : ℝ)^3 := by
  calc
    empiricalFourthMoment B T ≤
      ((B : ℝ) / 2)^2 * empiricalSecondMoment B T :=
        empiricalFourthMoment_le_secondMoment_mul B T hTpos hT
    _ ≤ ((B : ℝ) / 2)^2 * (C * (B : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hVariance
          positivity
    _ = (C / 4) * (B : ℝ)^3 := by ring

/-- Elementary fallback, valid for every nonempty averaging interval.
It is O(B^4), not the conjectural O(B^2) bound. -/
theorem empiricalFourthMoment_le_trivial (B H : ℕ) (hH : 0 < H) :
    empiricalFourthMoment B H ≤ (2 * (B : ℝ)) ^ 4 := by
  have hpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hpoint (m : ℕ) :
      (roundingError m B - empiricalErrorMean B H)^4 ≤
        (2 * (B : ℝ))^4 := by
    have htri :
        |roundingError m B - empiricalErrorMean B H| ≤
          |roundingError m B| + |empiricalErrorMean B H| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        (abs_add_le (roundingError m B) (-empiricalErrorMean B H))
    have hb :
        |roundingError m B - empiricalErrorMean B H| ≤
          2 * (B : ℝ) := by
      calc
        _ ≤ |roundingError m B| + |empiricalErrorMean B H| := htri
        _ ≤ (B : ℝ) + (B : ℝ) :=
          add_le_add (abs_roundingError_le m B)
            (abs_empiricalErrorMean_le B H hH)
        _ = 2 * (B : ℝ) := by ring
    calc
      (roundingError m B - empiricalErrorMean B H)^4 =
          |roundingError m B - empiricalErrorMean B H|^4 := by
            rcases le_total 0 (roundingError m B - empiricalErrorMean B H) with ht | ht
            · rw [abs_of_nonneg ht]
            · rw [abs_of_nonpos ht]
              ring
      _ ≤ (2 * (B : ℝ))^4 := by
        gcongr
  unfold empiricalFourthMoment
  apply (div_le_iff₀ hpos).2
  calc
    (∑ m ∈ Finset.range H,
      (roundingError m B - empiricalErrorMean B H)^4) ≤
      ∑ m ∈ Finset.range H, (2 * (B : ℝ))^4 := by
        apply Finset.sum_le_sum
        intro m hm
        exact hpoint m
    _ = (2 * (B : ℝ))^4 * (H : ℝ) := by simp [mul_comm]

/-! ## Pointwise centering on arbitrary common periods -/

/-- The centering term of a modular fraction is independent of the
chosen positive multiple of its modulus. This is the exact pointwise
normal form used in the gcd covariance calculation. -/
theorem centeredModularFraction_common_period
    (m d T : ℕ) (hd : 0 < d) (hT : 0 < T) (hdT : d ∣ T) :
    centeredModularFraction m d T =
      (((m % d : ℕ) : ℝ) / (d : ℝ)) -
        (((d - 1 : ℕ) : ℝ) / (2 * (d : ℝ))) := by
  obtain ⟨q, hq⟩ := hdT
  have hqpos : 0 < q := by
    by_contra hn
    have hqzero : q = 0 := by omega
    simp [hqzero] at hq
    omega
  unfold centeredModularFraction
  rw [hq, Nat.mul_comm d q, modularFractionMean_multiple d q hd hqpos]

/-- The general full-period covariance reduces exactly to a finite sum of
explicitly centered modular residues. No gcd evaluation is asserted here. -/
theorem empiricalModularCovariance_common_period_explicit
    (a b T : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hTpos : 0 < T) (haT : a ∣ T) (hbT : b ∣ T) :
    empiricalModularCovariance a b T =
      (∑ m ∈ Finset.range T,
        ((((m % a : ℕ) : ℝ) / (a : ℝ)) -
          (((a - 1 : ℕ) : ℝ) / (2 * (a : ℝ)))) *
        ((((m % b : ℕ) : ℝ) / (b : ℝ)) -
          (((b - 1 : ℕ) : ℝ) / (2 * (b : ℝ))))) / (T : ℝ) := by
  unfold empiricalModularCovariance
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  rw [centeredModularFraction_common_period m a T ha hTpos haT,
    centeredModularFraction_common_period m b T hb hTpos hbT]

/-- A general finite covariance inequality obtained by summing
the pointwise nonnegative square of the difference of two centered
modular fractions. It applies even without a common-period condition. -/
theorem two_mul_empiricalModularCovariance_le_diagonal
    (a b H : ℕ) (hH : 0 < H) :
    2 * empiricalModularCovariance a b H ≤
      empiricalModularCovariance a a H +
        empiricalModularCovariance b b H := by
  have hHreal : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hpoint (m : ℕ) :
      2 * (centeredModularFraction m a H *
        centeredModularFraction m b H) ≤
        centeredModularFraction m a H *
          centeredModularFraction m a H +
        centeredModularFraction m b H *
          centeredModularFraction m b H := by
    nlinarith [sq_nonneg
      (centeredModularFraction m a H -
        centeredModularFraction m b H)]
  unfold empiricalModularCovariance
  calc
    2 * ((∑ m ∈ Finset.range H,
        centeredModularFraction m a H *
          centeredModularFraction m b H) / (H : ℝ)) =
      (∑ m ∈ Finset.range H,
        2 * (centeredModularFraction m a H *
          centeredModularFraction m b H)) / (H : ℝ) := by
        rw [← Finset.mul_sum]
        ring
    _ ≤ (∑ m ∈ Finset.range H,
        (centeredModularFraction m a H *
          centeredModularFraction m a H +
        centeredModularFraction m b H *
          centeredModularFraction m b H)) / (H : ℝ) := by
          apply div_le_div_of_nonneg_right
          · exact Finset.sum_le_sum (fun m hm => hpoint m)
          · exact le_of_lt hHreal
    _ = (∑ m ∈ Finset.range H,
          centeredModularFraction m a H *
            centeredModularFraction m a H) / (H : ℝ) +
        (∑ m ∈ Finset.range H,
          centeredModularFraction m b H *
            centeredModularFraction m b H) / (H : ℝ) := by
          rw [Finset.sum_add_distrib, add_div]

/-- The complementary bound, from the square of the sum of two
centered modular fractions. -/
theorem neg_diagonal_le_two_mul_empiricalModularCovariance
    (a b H : ℕ) (hH : 0 < H) :
    -(empiricalModularCovariance a a H +
        empiricalModularCovariance b b H) ≤
      2 * empiricalModularCovariance a b H := by
  have hHreal : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hpoint (m : ℕ) :
      -(centeredModularFraction m a H *
          centeredModularFraction m a H +
        centeredModularFraction m b H *
          centeredModularFraction m b H) ≤
        2 * (centeredModularFraction m a H *
          centeredModularFraction m b H) := by
    nlinarith [sq_nonneg
      (centeredModularFraction m a H +
        centeredModularFraction m b H)]
  have hsum :
      -(empiricalModularCovariance a a H +
        empiricalModularCovariance b b H) ≤
      2 * empiricalModularCovariance a b H := by
    unfold empiricalModularCovariance
    rw [← add_div]
    calc
      -(((∑ m ∈ Finset.range H,
          centeredModularFraction m a H * centeredModularFraction m a H) +
          (∑ m ∈ Finset.range H,
          centeredModularFraction m b H * centeredModularFraction m b H)) /
          (H : ℝ)) =
        (∑ m ∈ Finset.range H,
          -(centeredModularFraction m a H * centeredModularFraction m a H +
            centeredModularFraction m b H * centeredModularFraction m b H)) /
          (H : ℝ) := by
            rw [← Finset.sum_add_distrib, Finset.sum_neg_distrib, neg_div]
      _ ≤ (∑ m ∈ Finset.range H,
          2 * (centeredModularFraction m a H *
            centeredModularFraction m b H)) / (H : ℝ) := by
            apply div_le_div_of_nonneg_right
            · exact Finset.sum_le_sum (fun m hm => hpoint m)
            · exact le_of_lt hHreal
      _ = 2 * ((∑ m ∈ Finset.range H,
          centeredModularFraction m a H *
            centeredModularFraction m b H) / (H : ℝ)) := by
            rw [← Finset.mul_sum]
            ring
  exact hsum

/-- The product of two centered modular fractions is periodic in
any common multiple of their moduli, provided the averaging period
is itself a common multiple. -/
theorem centeredModularFraction_mul_add_common_period
    (m a b T : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hTpos : 0 < T) (haT : a ∣ T) (hbT : b ∣ T) :
    centeredModularFraction (m + T) a T *
      centeredModularFraction (m + T) b T =
    centeredModularFraction m a T *
      centeredModularFraction m b T := by
  rw [centeredModularFraction_common_period (m + T) a T ha hTpos haT,
    centeredModularFraction_common_period (m + T) b T hb hTpos hbT,
    centeredModularFraction_common_period m a T ha hTpos haT,
    centeredModularFraction_common_period m b T hb hTpos hbT]
  have hmoda : (m + T) % a = m % a := by
    simpa [Nat.add_mod, Nat.mod_eq_zero_of_dvd haT]
  have hmodb : (m + T) % b = m % b := by
    simpa [Nat.add_mod, Nat.mod_eq_zero_of_dvd hbT]
  rw [hmoda, hmodb]

/-- The least common multiple is a valid averaging period for the
explicit centered-residue covariance formula. This specializes the
common-period expansion, without yet evaluating the gcd correlation. -/
theorem empiricalModularCovariance_lcm_explicit
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    empiricalModularCovariance a b (Nat.lcm a b) =
      (∑ m ∈ Finset.range (Nat.lcm a b),
        ((((m % a : ℕ) : ℝ) / (a : ℝ)) -
          (((a - 1 : ℕ) : ℝ) / (2 * (a : ℝ)))) *
        ((((m % b : ℕ) : ℝ) / (b : ℝ)) -
          (((b - 1 : ℕ) : ℝ) / (2 * (b : ℝ))))) /
        (Nat.lcm a b : ℝ) := by
  exact empiricalModularCovariance_common_period_explicit
    a b (Nat.lcm a b) ha hb
    (Nat.lcm_pos ha hb) (Nat.dvd_lcm_left a b) (Nat.dvd_lcm_right a b)

/-- A finite sum of a periodic real-valued sequence over q complete
periods is q times its sum over one period. -/
private theorem sum_range_mul_of_period
    (f : ℕ → ℝ) (L q : ℕ) (hperiod : ∀ m, f (m + L) = f m) :
    (∑ m ∈ Finset.range (q * L), f m) =
      (q : ℝ) * ∑ m ∈ Finset.range L, f m := by
  have hshift (k m : ℕ) : f (k * L + m) = f m := by
    induction k with
    | zero => simp
    | succ k ih =>
        calc
          f (k.succ * L + m) = f ((k * L + m) + L) := by
            congr 1
            simp only [Nat.succ_mul]
            omega
          _ = f (k * L + m) := hperiod _
          _ = f m := ih
  induction q with
  | zero => simp
  | succ q ih =>
      calc
        (∑ m ∈ Finset.range (q.succ * L), f m) =
            (∑ m ∈ Finset.range (q * L), f m) +
            (∑ m ∈ Finset.range L, f (q * L + m)) := by
              simpa only [Nat.succ_mul] using
                (Finset.sum_range_add f (q * L) L)
        _ = (∑ m ∈ Finset.range (q * L), f m) +
            (∑ m ∈ Finset.range L, f m) := by
              congr 1
              apply Finset.sum_congr rfl
              intro m hm
              exact hshift q m
        _ = (q.succ : ℝ) * ∑ m ∈ Finset.range L, f m := by
              rw [ih]
              push_cast
              ring

/-- Empirical modular covariance does not depend on which positive
common multiple of a and b is used as the averaging period. In
particular, it agrees with the covariance on lcm(a,b). -/
theorem empiricalModularCovariance_eq_lcm
    (a b T : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hTpos : 0 < T) (haT : a ∣ T) (hbT : b ∣ T) :
    empiricalModularCovariance a b T =
      empiricalModularCovariance a b (Nat.lcm a b) := by
  let L := Nat.lcm a b
  have hLpos : 0 < L := Nat.lcm_pos ha hb
  have haL : a ∣ L := Nat.dvd_lcm_left a b
  have hbL : b ∣ L := Nat.dvd_lcm_right a b
  obtain ⟨q, hq⟩ := (Nat.lcm_dvd haT hbT)
  have hqpos : 0 < q := by
    by_contra hn
    have hqzero : q = 0 := by omega
    simp [hqzero] at hq
    omega
  let f : ℕ → ℝ := fun m =>
    ((((m % a : ℕ) : ℝ) / (a : ℝ)) -
      (((a - 1 : ℕ) : ℝ) / (2 * (a : ℝ)))) *
    ((((m % b : ℕ) : ℝ) / (b : ℝ)) -
      (((b - 1 : ℕ) : ℝ) / (2 * (b : ℝ))))
  have hperiod (m : ℕ) : f (m + L) = f m := by
    dsimp [f]
    have hmoda : (m + L) % a = m % a := by
      simpa [Nat.add_mod, Nat.mod_eq_zero_of_dvd haL]
    have hmodb : (m + L) % b = m % b := by
      simpa [Nat.add_mod, Nat.mod_eq_zero_of_dvd hbL]
    rw [hmoda, hmodb]
  have hsum :
      (∑ m ∈ Finset.range T, f m) =
        (q : ℝ) * (∑ m ∈ Finset.range L, f m) := by
    rw [hq, Nat.mul_comm L q]
    exact sum_range_mul_of_period f L q hperiod
  have hqRne : (q : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hqpos)
  have hLRne : (L : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hLpos)
  calc
    empiricalModularCovariance a b T =
        (∑ m ∈ Finset.range T, f m) / (T : ℝ) := by
          simpa only [f] using
            (empiricalModularCovariance_common_period_explicit
              a b T ha hb hTpos haT hbT)
    _ = ((q : ℝ) * (∑ m ∈ Finset.range L, f m)) /
        ((q : ℝ) * (L : ℝ)) := by
          rw [hsum, hq]
          push_cast
          rw [mul_comm (L : ℝ) (q : ℝ)]
    _ = (∑ m ∈ Finset.range L, f m) / (L : ℝ) := by
          apply (div_eq_div_iff (mul_ne_zero hqRne hLRne) hLRne).2
          ring
    _ = empiricalModularCovariance a b L := by
          symm
          simpa only [f] using
            (empiricalModularCovariance_common_period_explicit
              a b L ha hb hLpos haL hbL)

/-- The classical diagonal covariance formula holds on every positive
multiple of the modulus, not merely on the minimal period. -/
theorem empiricalModularCovariance_diagonal_common_period
    (d T : ℕ) (hd : 0 < d) (hTpos : 0 < T) (hdT : d ∣ T) :
    empiricalModularCovariance d d T =
      (((d : ℝ) ^ 2 - 1) / (12 * (d : ℝ) ^ 2)) := by
  rw [empiricalModularCovariance_eq_lcm d d T hd hd hTpos hdT hdT,
    Nat.lcm_self]
  exact empiricalModularCovariance_diagonal d hd

/-- The full Möbius-weighted variance is independent of the chosen
positive common period. This lifts the two-modulus covariance
period-invariance theorem through the exact quadratic-form expansion. -/
theorem empiricalSecondMoment_eq_of_common_periods
    (B T U : ℕ) (hTpos : 0 < T) (hUpos : 0 < U)
    (hT : ∀ d ∈ Finset.Icc 1 B, d ∣ T)
    (hU : ∀ d ∈ Finset.Icc 1 B, d ∣ U) :
    empiricalSecondMoment B T = empiricalSecondMoment B U := by
  rw [empiricalSecondMoment_eq_covariance_sum,
    empiricalSecondMoment_eq_covariance_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  have haPos : 0 < a := (Finset.mem_Icc.mp ha).1
  have hbPos : 0 < b := (Finset.mem_Icc.mp hb).1
  rw [empiricalModularCovariance_eq_lcm a b T haPos hbPos hTpos
        (hT a ha) (hT b hb),
      empiricalModularCovariance_eq_lcm a b U haPos hbPos hUpos
        (hU a ha) (hU b hb)]

/-- Averaging the centered fourth power over several complete periods
has the same value as averaging over a single common period. -/
theorem empiricalFourthMoment_mul_common_period
    (B T q : ℕ) (hTpos : 0 < T) (hqpos : 0 < q)
    (hT : ∀ d ∈ Finset.Icc 1 B, d ∣ T) :
    empiricalFourthMoment B (q * T) = empiricalFourthMoment B T := by
  have hqTpos : 0 < q * T := Nat.mul_pos hqpos hTpos
  have hqT : ∀ d ∈ Finset.Icc 1 B, d ∣ q * T := by
    intro d hd
    obtain ⟨k, hk⟩ := hT d hd
    refine ⟨q * k, ?_⟩
    rw [hk]
    ring
  have hmean :
      empiricalErrorMean B (q * T) = empiricalErrorMean B T := by
    rw [empiricalErrorMean_common_period B (q * T) hqTpos hqT,
      empiricalErrorMean_common_period B T hTpos hT]
  let f : ℕ → ℝ := fun m =>
    (roundingError m B - empiricalErrorMean B T) ^ 4
  have hperiod (m : ℕ) : f (m + T) = f m := by
    dsimp [f]
    rw [roundingError_add_common_period m B T hT]
  have hsum :
      (∑ m ∈ Finset.range (q * T), f m) =
        (q : ℝ) * ∑ m ∈ Finset.range T, f m :=
    sum_range_mul_of_period f T q hperiod
  have hqRne : (q : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hqpos)
  have hTRne : (T : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hTpos)
  unfold empiricalFourthMoment
  rw [hmean]
  change (∑ m ∈ Finset.range (q * T), f m) / (q * T : ℕ) =
    (∑ m ∈ Finset.range T, f m) / (T : ℝ)
  rw [hsum, Nat.cast_mul]
  apply (div_eq_div_iff (mul_ne_zero hqRne hTRne) hTRne).2
  ring

/-- The fourth moment is constant when the common averaging period is
replaced by any larger positive multiple. -/
theorem empiricalFourthMoment_eq_of_common_period_dvd
    (B T U : ℕ) (hTpos : 0 < T) (hUpos : 0 < U)
    (hT : ∀ d ∈ Finset.Icc 1 B, d ∣ T) (hTU : T ∣ U) :
    empiricalFourthMoment B T = empiricalFourthMoment B U := by
  obtain ⟨q, hU⟩ := hTU
  have hqpos : 0 < q := by
    by_contra hn
    have hqzero : q = 0 := by omega
    simp [hU, hqzero] at hUpos
  calc
    empiricalFourthMoment B T =
        empiricalFourthMoment B (q * T) :=
          (empiricalFourthMoment_mul_common_period B T q hTpos hqpos hT).symm
    _ = empiricalFourthMoment B U := by
          rw [hU, Nat.mul_comm T q]

/-- The centered fourth moment of the truncated Möbius rounding error
is independent of the chosen positive common period. No fourth-moment
asymptotic bound is claimed here. -/
theorem empiricalFourthMoment_eq_of_common_periods
    (B T U : ℕ) (hTpos : 0 < T) (hUpos : 0 < U)
    (hT : ∀ d ∈ Finset.Icc 1 B, d ∣ T)
    (hU : ∀ d ∈ Finset.Icc 1 B, d ∣ U) :
    empiricalFourthMoment B T = empiricalFourthMoment B U := by
  let L := Nat.lcm T U
  have hLpos : 0 < L := Nat.lcm_pos hTpos hUpos
  have hTL : T ∣ L := Nat.dvd_lcm_left T U
  have hUL : U ∣ L := Nat.dvd_lcm_right T U
  calc
    empiricalFourthMoment B T =
        empiricalFourthMoment B L :=
          empiricalFourthMoment_eq_of_common_period_dvd
            B T L hTpos hLpos hT hTL
    _ = empiricalFourthMoment B U :=
          (empiricalFourthMoment_eq_of_common_period_dvd
            B U L hUpos hLpos hU hUL).symm

/-! ## Arithmetic preparation for divisible-modulus covariance -/

/-- A centered modular fraction sums to zero on its complete modulus. -/
private theorem centeredModularFraction_sum_self_zero
    (a : ℕ) (ha : 0 < a) :
    (∑ m ∈ Finset.range a, centeredModularFraction m a a) = 0 := by
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
  simp only [centeredModularFraction, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  unfold modularFractionMean
  field_simp [haR]
  ring

/-- If a periodic sequence has zero mean over a full period, then the
index-weighted sum over q periods is q times the basic weighted sum. -/
private theorem sum_range_mul_index_of_period_zero_mean
    (f : ℕ → ℝ) (L q : ℕ)
    (hperiod : ∀ m, f (m + L) = f m)
    (hzero : (∑ m ∈ Finset.range L, f m) = 0) :
    (∑ m ∈ Finset.range (q * L), f m * (m : ℝ)) =
      (q : ℝ) * ∑ m ∈ Finset.range L, f m * (m : ℝ) := by
  have hshift (k m : ℕ) : f (k * L + m) = f m := by
    induction k with
    | zero => simp
    | succ k ih =>
        calc
          f (k.succ * L + m) = f ((k * L + m) + L) := by
            congr 1
            simp only [Nat.succ_mul]
            omega
          _ = f (k * L + m) := hperiod _
          _ = f m := ih
  have hblock (k : ℕ) :
      (∑ m ∈ Finset.range L, f (k * L + m) * ((k * L + m : ℕ) : ℝ)) =
        ∑ m ∈ Finset.range L, f m * (m : ℝ) := by
    calc
      (∑ m ∈ Finset.range L, f (k * L + m) * ((k * L + m : ℕ) : ℝ)) =
          ∑ m ∈ Finset.range L,
            (f m * (m : ℝ) + ((k * L : ℕ) : ℝ) * f m) := by
              apply Finset.sum_congr rfl
              intro m hm
              rw [hshift, Nat.cast_add]
              ring
      _ = (∑ m ∈ Finset.range L, f m * (m : ℝ)) +
          ((k * L : ℕ) : ℝ) * (∑ m ∈ Finset.range L, f m) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = ∑ m ∈ Finset.range L, f m * (m : ℝ) := by
            rw [hzero]
            ring
  induction q with
  | zero => simp
  | succ q ih =>
      calc
        (∑ m ∈ Finset.range (q.succ * L), f m * (m : ℝ)) =
            (∑ m ∈ Finset.range (q * L), f m * (m : ℝ)) +
            (∑ m ∈ Finset.range L,
              f (q * L + m) * ((q * L + m : ℕ) : ℝ)) := by
                simpa only [Nat.succ_mul] using
                  (Finset.sum_range_add
                    (fun m => f m * (m : ℝ)) (q * L) L)
        _ = (∑ m ∈ Finset.range (q * L), f m * (m : ℝ)) +
            (∑ m ∈ Finset.range L, f m * (m : ℝ)) := by rw [hblock]
        _ = (q.succ : ℝ) * ∑ m ∈ Finset.range L, f m * (m : ℝ) := by
              rw [ih]
              push_cast
              ring

/-- For a positive divisor a of b, covariance with modulus b on one
full b-period is the diagonal covariance at a scaled by a/b. -/
theorem empiricalModularCovariance_dvd_right_base
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ∣ b) :
    empiricalModularCovariance a b b =
      ((a : ℝ) / (b : ℝ)) * empiricalModularCovariance a a a := by
  obtain ⟨q, hq⟩ := hab
  have hbq : b = q * a := by simpa only [Nat.mul_comm] using hq
  have hqpos : 0 < q := by
    by_contra hn
    have hqzero : q = 0 := by omega
    simp [hqzero] at hbq
    omega
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hqpos)
  let f : ℕ → ℝ := fun m => centeredModularFraction m a a
  have hperiod (m : ℕ) : f (m + a) = f m := by
    dsimp [f]
    rw [centeredModularFraction_common_period (m + a) a a ha ha (dvd_refl a),
      centeredModularFraction_common_period m a a ha ha (dvd_refl a)]
    have hmod : (m + a) % a = m % a := by
      simpa [Nat.add_mod]
    rw [hmod]
  have hzero : (∑ m ∈ Finset.range a, f m) = 0 :=
    centeredModularFraction_sum_self_zero a ha
  have hzerob : (∑ m ∈ Finset.range b, f m) = 0 := by
    rw [hbq, sum_range_mul_of_period f a q hperiod, hzero]
    ring
  have hcenter (m : ℕ) : centeredModularFraction m a b = f m := by
    dsimp [f]
    rw [centeredModularFraction_common_period m a b ha hb (by
      exact ⟨q, by simpa only [Nat.mul_comm] using hq⟩),
      centeredModularFraction_common_period m a a ha ha (dvd_refl a)]
  have hfrac (m : ℕ) (hm : m ∈ Finset.range a) :
      f m = (m : ℝ) / (a : ℝ) -
        (((a - 1 : ℕ) : ℝ) / (2 * (a : ℝ))) := by
    dsimp [f]
    rw [centeredModularFraction_common_period m a a ha ha (dvd_refl a),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hm)]
  have hweighted_diag :
      (∑ m ∈ Finset.range a, f m * (m : ℝ)) =
        (a : ℝ) * ∑ m ∈ Finset.range a, f m * f m := by
    have hpoint (m : ℕ) (hm : m ∈ Finset.range a) :
        f m * (m : ℝ) =
          (a : ℝ) * (f m * f m) +
            (((a - 1 : ℕ) : ℝ) / 2) * f m := by
      rw [hfrac m hm]
      field_simp [haR]
      <;> ring
    calc
      (∑ m ∈ Finset.range a, f m * (m : ℝ)) =
          ∑ m ∈ Finset.range a,
            ((a : ℝ) * (f m * f m) +
              (((a - 1 : ℕ) : ℝ) / 2) * f m) := by
                apply Finset.sum_congr rfl
                intro m hm
                exact hpoint m hm
      _ = (a : ℝ) * (∑ m ∈ Finset.range a, f m * f m) +
          (((a - 1 : ℕ) : ℝ) / 2) *
            (∑ m ∈ Finset.range a, f m) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = (a : ℝ) * ∑ m ∈ Finset.range a, f m * f m := by
            rw [hzero]
            ring
  have hweightedb :
      (∑ m ∈ Finset.range b, f m * (m : ℝ)) =
        (q : ℝ) * (∑ m ∈ Finset.range a, f m * (m : ℝ)) := by
    rw [hbq]
    exact sum_range_mul_index_of_period_zero_mean f a q hperiod hzero
  have hprod :
      (∑ m ∈ Finset.range b,
        centeredModularFraction m a b * centeredModularFraction m b b) =
      (∑ m ∈ Finset.range b, f m * (m : ℝ)) / (b : ℝ) := by
    let c : ℝ := (((b - 1 : ℕ) : ℝ) / (2 * (b : ℝ)))
    calc
      (∑ m ∈ Finset.range b,
        centeredModularFraction m a b * centeredModularFraction m b b) =
        ∑ m ∈ Finset.range b, f m * ((m : ℝ) / (b : ℝ) - c) := by
          apply Finset.sum_congr rfl
          intro m hm
          rw [hcenter m,
            centeredModularFraction_common_period m b b hb hb (dvd_refl b),
            Nat.mod_eq_of_lt (Finset.mem_range.mp hm)]
      _ = (∑ m ∈ Finset.range b,
          ((f m * (m : ℝ)) / (b : ℝ) - c * f m)) := by
            apply Finset.sum_congr rfl
            intro m hm
            ring
      _ = (∑ m ∈ Finset.range b, f m * (m : ℝ)) / (b : ℝ) -
          c * (∑ m ∈ Finset.range b, f m) := by
            rw [Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
      _ = (∑ m ∈ Finset.range b, f m * (m : ℝ)) / (b : ℝ) := by
            rw [hzerob]
            ring
  have hcovexpr :
      empiricalModularCovariance a b b =
        ((∑ m ∈ Finset.range b, f m * (m : ℝ)) / (b : ℝ)) /
          (b : ℝ) := by
    unfold empiricalModularCovariance
    rw [hprod]
  have hdiagcov :
      empiricalModularCovariance a a a =
        (∑ m ∈ Finset.range a, f m * f m) / (a : ℝ) := rfl
  calc
    empiricalModularCovariance a b b =
        ((∑ m ∈ Finset.range b, f m * (m : ℝ)) / (b : ℝ)) /
          (b : ℝ) := hcovexpr
    _ = (((q : ℝ) * ((a : ℝ) *
          (∑ m ∈ Finset.range a, f m * f m))) / (b : ℝ)) /
          (b : ℝ) := by rw [hweightedb, hweighted_diag]
    _ = ((a : ℝ) / (b : ℝ)) *
          empiricalModularCovariance a a a := by
            rw [hdiagcov, hbq]
            push_cast
            field_simp [haR, hqR]
            <;> ring

/-- The exact gcd covariance formula for the non-diagonal family
a dividing b, over any positive common averaging period. -/
theorem empiricalModularCovariance_gcd_of_dvd
    (a b T : ℕ) (ha : 0 < a) (hb : 0 < b) (hTpos : 0 < T)
    (hab : a ∣ b) (hbT : b ∣ T) :
    empiricalModularCovariance a b T =
      (((Nat.gcd a b : ℝ) ^ 2 - 1) /
        (12 * (a : ℝ) * (b : ℝ))) := by
  have haT : a ∣ T := dvd_trans hab hbT
  have hcov : empiricalModularCovariance a b T =
      empiricalModularCovariance a b b := by
    calc
      empiricalModularCovariance a b T =
          empiricalModularCovariance a b (Nat.lcm a b) :=
            empiricalModularCovariance_eq_lcm a b T
              ha hb hTpos haT hbT
      _ = empiricalModularCovariance a b b :=
            (empiricalModularCovariance_eq_lcm a b b
              ha hb hb hab (dvd_refl b)).symm
  have hgcd : Nat.gcd a b = a := Nat.gcd_eq_left_iff_dvd.mpr hab
  rw [hcov, empiricalModularCovariance_dvd_right_base a b ha hb hab,
    empiricalModularCovariance_diagonal a ha, hgcd]
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  field_simp [haR, hbR]
  <;> ring

/-- The exact gcd covariance formula also holds when b divides a,
by symmetry of the covariance. -/
theorem empiricalModularCovariance_gcd_of_dvd_left
    (a b T : ℕ) (ha : 0 < a) (hb : 0 < b) (hTpos : 0 < T)
    (hba : b ∣ a) (haT : a ∣ T) :
    empiricalModularCovariance a b T =
      (((Nat.gcd a b : ℝ) ^ 2 - 1) /
        (12 * (a : ℝ) * (b : ℝ))) := by
  calc
    empiricalModularCovariance a b T =
        empiricalModularCovariance b a T :=
          empiricalModularCovariance_comm a b T
    _ = (((Nat.gcd b a : ℝ) ^ 2 - 1) /
        (12 * (b : ℝ) * (a : ℝ))) :=
          empiricalModularCovariance_gcd_of_dvd b a T hb ha hTpos hba haT
    _ = (((Nat.gcd a b : ℝ) ^ 2 - 1) /
        (12 * (a : ℝ) * (b : ℝ))) := by
          rw [Nat.gcd_comm b a]
          congr 1
          ring

/-- The full gcd identity for all pairs of positive comparable moduli:
either a divides b, or b divides a. -/
theorem empiricalModularCovariance_gcd_of_comparable
    (a b T : ℕ) (ha : 0 < a) (hb : 0 < b) (hTpos : 0 < T)
    (hcmp : a ∣ b ∨ b ∣ a) (haT : a ∣ T) (hbT : b ∣ T) :
    empiricalModularCovariance a b T =
      (((Nat.gcd a b : ℝ) ^ 2 - 1) /
        (12 * (a : ℝ) * (b : ℝ))) := by
  rcases hcmp with hab | hba
  · exact empiricalModularCovariance_gcd_of_dvd
      a b T ha hb hTpos hab hbT
  · exact empiricalModularCovariance_gcd_of_dvd_left
      a b T ha hb hTpos hba haT

/-! ## A coprime off-diagonal family: modulus two and odd moduli -/

/-- On a common period of two and an odd modulus, shifting by that odd
modulus reverses the centered fraction modulo two. -/
theorem centeredModularFraction_two_add_odd
    (m b : ℕ) (hbodd : b % 2 = 1) :
    centeredModularFraction (m + b) 2 (2 * b) =
      -centeredModularFraction m 2 (2 * b) := by
  have hb : 0 < b := by omega
  have hTpos : 0 < 2 * b := by omega
  have h2T : 2 ∣ 2 * b := ⟨b, rfl⟩
  rw [centeredModularFraction_common_period (m + b) 2 (2 * b)
        (by norm_num) hTpos h2T,
      centeredModularFraction_common_period m 2 (2 * b)
        (by norm_num) hTpos h2T]
  have hmod : (m + b) % 2 + m % 2 = 1 := by
    have hsum : (m + b) % 2 = (m % 2 + 1) % 2 := by
      simp [Nat.add_mod, hbodd]
    have hm : m % 2 < 2 := Nat.mod_lt m (by omega)
    omega
  have hmodR : (((m + b) % 2 : ℕ) : ℝ) + ((m % 2 : ℕ) : ℝ) = 1 := by
    exact_mod_cast hmod
  norm_num
  linarith

/-- Translating by b leaves the centered fraction modulo b unchanged,
even when the averaging period is twice b. -/
theorem centeredModularFraction_self_add_on_double
    (m b : ℕ) :
    centeredModularFraction (m + b) b (2 * b) =
      centeredModularFraction m b (2 * b) := by
  unfold centeredModularFraction
  have hmod : (m + b) % b = m % b := by
    simp [Nat.add_mod]
  rw [hmod]

/-- The covariance of fractions modulo two and an odd modulus is zero
over the double period, by cancellation between its two b-blocks. -/
theorem empiricalModularCovariance_two_odd_double_zero
    (b : ℕ) (hbodd : b % 2 = 1) :
    empiricalModularCovariance 2 b (2 * b) = 0 := by
  let f : ℕ → ℝ := fun m =>
    centeredModularFraction m 2 (2 * b) *
      centeredModularFraction m b (2 * b)
  have hanti (m : ℕ) : f (m + b) = -f m := by
    dsimp [f]
    rw [centeredModularFraction_two_add_odd m b hbodd,
      centeredModularFraction_self_add_on_double m b]
    ring
  have hblock :
      (∑ m ∈ Finset.range b, f (b + m)) =
        -(∑ m ∈ Finset.range b, f m) := by
    calc
      (∑ m ∈ Finset.range b, f (b + m)) =
          ∑ m ∈ Finset.range b, -(f m) := by
            apply Finset.sum_congr rfl
            intro m hm
            simpa only [Nat.add_comm] using hanti m
      _ = -(∑ m ∈ Finset.range b, f m) := by
            rw [Finset.sum_neg_distrib]
  have hsum : (∑ m ∈ Finset.range (2 * b), f m) = 0 := by
    have hadd : b + b = 2 * b := by omega
    rw [← hadd, Finset.sum_range_add f b b, hblock]
    ring
  unfold empiricalModularCovariance
  change (∑ m ∈ Finset.range (2 * b), f m) / (2 * b : ℕ) = 0
  rw [hsum]
  simp

/-- A new non-comparable gcd-covariance family: if b is odd, its
centered modular fraction is uncorrelated with modulus two over every
positive common averaging period. -/
theorem empiricalModularCovariance_gcd_two_odd
    (b T : ℕ) (hbodd : b % 2 = 1) (hTpos : 0 < T)
    (h2T : 2 ∣ T) (hbT : b ∣ T) :
    empiricalModularCovariance 2 b T =
      (((Nat.gcd 2 b : ℝ) ^ 2 - 1) /
        (12 * (2 : ℝ) * (b : ℝ))) := by
  have hb : 0 < b := by omega
  have h2bpos : 0 < 2 * b := by omega
  have h2_2b : 2 ∣ 2 * b := ⟨b, rfl⟩
  have hb_2b : b ∣ 2 * b := ⟨2, by omega⟩
  have hcov :
      empiricalModularCovariance 2 b T =
        empiricalModularCovariance 2 b (2 * b) := by
    calc
      empiricalModularCovariance 2 b T =
          empiricalModularCovariance 2 b (Nat.lcm 2 b) :=
            empiricalModularCovariance_eq_lcm 2 b T
              (by norm_num) hb hTpos h2T hbT
      _ = empiricalModularCovariance 2 b (2 * b) :=
            (empiricalModularCovariance_eq_lcm 2 b (2 * b)
              (by norm_num) hb h2bpos h2_2b hb_2b).symm
  have hgcd : Nat.gcd 2 b = 1 := by
    have hdiv2 : Nat.gcd 2 b ∣ 2 := Nat.gcd_dvd_left 2 b
    have hdivb : Nat.gcd 2 b ∣ b := Nat.gcd_dvd_right 2 b
    have hne : Nat.gcd 2 b ≠ 0 := by
      intro hzero
      have : b = 0 := by simpa [hzero] using hdivb
      omega
    have hle : Nat.gcd 2 b ≤ 2 :=
      Nat.le_of_dvd (by omega) hdiv2
    have hnot2 : Nat.gcd 2 b ≠ 2 := by
      intro hh
      have h : 2 ∣ b := by simpa [hh] using hdivb
      have hmod : b % 2 = 0 := Nat.mod_eq_zero_of_dvd h
      omega
    omega
  rw [hcov, empiricalModularCovariance_two_odd_double_zero b hbodd,
    hgcd]
  norm_num

/-- The full gcd-covariance identity holds whenever the first
positive modulus is two, with no parity restriction on the other
modulus. Even moduli use the divisibility case; odd moduli use
the two-block cancellation theorem. -/
theorem empiricalModularCovariance_gcd_two_any
    (b T : ℕ) (hb : 0 < b) (hTpos : 0 < T)
    (h2T : 2 ∣ T) (hbT : b ∣ T) :
    empiricalModularCovariance 2 b T =
      (((Nat.gcd 2 b : ℝ) ^ 2 - 1) /
        (12 * (2 : ℝ) * (b : ℝ))) := by
  by_cases heven : b % 2 = 0
  · have h2b : 2 ∣ b := Nat.dvd_of_mod_eq_zero heven
    exact empiricalModularCovariance_gcd_of_dvd
      2 b T (by norm_num) hb hTpos h2b hbT
  · have hodd : b % 2 = 1 := by
      have hlt : b % 2 < 2 := Nat.mod_lt b (by norm_num)
      omega
    exact empiricalModularCovariance_gcd_two_odd b T hodd hTpos h2T hbT

/-- The symmetric all-moduli family: exact covariance when the second
modulus is two. -/
theorem empiricalModularCovariance_gcd_any_two
    (a T : ℕ) (ha : 0 < a) (hTpos : 0 < T)
    (haT : a ∣ T) (h2T : 2 ∣ T) :
    empiricalModularCovariance a 2 T =
      (((Nat.gcd a 2 : ℝ) ^ 2 - 1) /
        (12 * (a : ℝ) * (2 : ℝ))) := by
  calc
    empiricalModularCovariance a 2 T =
        empiricalModularCovariance 2 a T :=
          empiricalModularCovariance_comm a 2 T
    _ = (((Nat.gcd 2 a : ℝ) ^ 2 - 1) /
        (12 * (2 : ℝ) * (a : ℝ))) :=
          empiricalModularCovariance_gcd_two_any a T ha hTpos h2T haT
    _ = (((Nat.gcd a 2 : ℝ) ^ 2 - 1) /
        (12 * (a : ℝ) * (2 : ℝ))) := by
          rw [Nat.gcd_comm 2 a]
          congr 1
          ring

/-! ## Coprime correlations with modulus three -/

/-- Three translated residues modulo three run through all three
residue classes whenever the shift is not divisible by three. -/
private theorem mod_three_shift_residue_sum
    (m b : ℕ) (hb : b % 3 ≠ 0) :
    m % 3 + (b + m) % 3 + ((b + b) + m) % 3 = 3 := by
  have hfirst : m % 3 < 3 := Nat.mod_lt m (by omega)
  have hsecond : b % 3 < 3 := Nat.mod_lt b (by omega)
  have hcase : b % 3 = 1 ∨ b % 3 = 2 := by omega
  have hshift1 : (b + m) % 3 = (b % 3 + m % 3) % 3 :=
    Nat.add_mod b m 3
  have hshift2 : ((b + b) + m) % 3 =
      ((b % 3 + b % 3) % 3 + m % 3) % 3 := by
    calc
      ((b + b) + m) % 3 =
          ((b + b) % 3 + m % 3) % 3 :=
            Nat.add_mod (b + b) m 3
      _ = ((b % 3 + b % 3) % 3 + m % 3) % 3 := by
            rw [Nat.add_mod b b 3]
  rw [hshift1, hshift2]
  rcases hcase with hcase | hcase
  · rw [hcase]
    omega
  · rw [hcase]
    omega

/-- The three centered fractions modulo three cancel after translating
by b and 2b, when b is coprime to three. -/
theorem centeredModularFraction_three_block_sum_zero
    (m b : ℕ) (hb : b % 3 ≠ 0) :
    centeredModularFraction m 3 (3 * b) +
      centeredModularFraction (b + m) 3 (3 * b) +
      centeredModularFraction ((b + b) + m) 3 (3 * b) = 0 := by
  have hbpos : 0 < b := by omega
  have hTpos : 0 < 3 * b := by omega
  have h3T : 3 ∣ 3 * b := ⟨b, rfl⟩
  rw [centeredModularFraction_common_period m 3 (3 * b)
        (by omega) hTpos h3T,
      centeredModularFraction_common_period (b + m) 3 (3 * b)
        (by omega) hTpos h3T,
      centeredModularFraction_common_period ((b + b) + m) 3 (3 * b)
        (by omega) hTpos h3T]
  have hres : m % 3 + (b + m) % 3 +
      ((b + b) + m) % 3 = 3 :=
    mod_three_shift_residue_sum m b hb
  have hresR :
      ((m % 3 : ℕ) : ℝ) + (((b + m) % 3 : ℕ) : ℝ) +
        ((((b + b) + m) % 3 : ℕ) : ℝ) = 3 := by
    exact_mod_cast hres
  norm_num
  linarith

/-- The covariance modulo three and a modulus prime to three vanishes
on their product period, by grouping the sum into three b-blocks. -/
theorem empiricalModularCovariance_three_coprime_product_zero
    (b : ℕ) (hb : b % 3 ≠ 0) :
    empiricalModularCovariance 3 b (3 * b) = 0 := by
  let f : ℕ → ℝ := fun m =>
    centeredModularFraction m 3 (3 * b) *
      centeredModularFraction m b (3 * b)
  have hblock (m : ℕ) :
      f m + f (b + m) + f ((b + b) + m) = 0 := by
    have hb1 : centeredModularFraction (b + m) b (3 * b) =
        centeredModularFraction m b (3 * b) := by
      simp [centeredModularFraction, Nat.add_mod]
    have hb2 : centeredModularFraction ((b + b) + m) b (3 * b) =
        centeredModularFraction m b (3 * b) := by
      simp [centeredModularFraction, Nat.add_mod]
    dsimp [f]
    rw [hb1, hb2]
    have hs := centeredModularFraction_three_block_sum_zero m b hb
    calc
      centeredModularFraction m 3 (3 * b) *
          centeredModularFraction m b (3 * b) +
        centeredModularFraction (b + m) 3 (3 * b) *
          centeredModularFraction m b (3 * b) +
        centeredModularFraction ((b + b) + m) 3 (3 * b) *
          centeredModularFraction m b (3 * b) =
        (centeredModularFraction m 3 (3 * b) +
          centeredModularFraction (b + m) 3 (3 * b) +
          centeredModularFraction ((b + b) + m) 3 (3 * b)) *
            centeredModularFraction m b (3 * b) := by ring
      _ = 0 := by rw [hs]; ring
  have hsum : (∑ m ∈ Finset.range (3 * b), f m) = 0 := by
    have hlen : 3 * b = (b + b) + b := by omega
    calc
      (∑ m ∈ Finset.range (3 * b), f m) =
          ∑ m ∈ Finset.range b,
            (f m + f (b + m) + f ((b + b) + m)) := by
              rw [hlen, Finset.sum_range_add f (b + b) b,
                Finset.sum_range_add f b b]
              simp only [Finset.sum_add_distrib]
      _ = 0 := by simp [hblock]
  unfold empiricalModularCovariance
  change (∑ m ∈ Finset.range (3 * b), f m) / (3 * b : ℕ) = 0
  rw [hsum]
  simp

/-- The exact gcd formula for a genuinely non-comparable family:
three and any positive modulus not divisible by three. -/
theorem empiricalModularCovariance_gcd_three_coprime
    (b T : ℕ) (hb : b % 3 ≠ 0) (hTpos : 0 < T)
    (h3T : 3 ∣ T) (hbT : b ∣ T) :
    empiricalModularCovariance 3 b T =
      (((Nat.gcd 3 b : ℝ) ^ 2 - 1) /
        (12 * (3 : ℝ) * (b : ℝ))) := by
  have hbpos : 0 < b := by omega
  have h3bpos : 0 < 3 * b := by omega
  have h3_3b : 3 ∣ 3 * b := ⟨b, rfl⟩
  have hb_3b : b ∣ 3 * b := ⟨3, by omega⟩
  have hcov :
      empiricalModularCovariance 3 b T =
        empiricalModularCovariance 3 b (3 * b) := by
    calc
      empiricalModularCovariance 3 b T =
          empiricalModularCovariance 3 b (Nat.lcm 3 b) :=
            empiricalModularCovariance_eq_lcm 3 b T
              (by omega) hbpos hTpos h3T hbT
      _ = empiricalModularCovariance 3 b (3 * b) :=
            (empiricalModularCovariance_eq_lcm 3 b (3 * b)
              (by omega) hbpos h3bpos h3_3b hb_3b).symm
  have hgcd : Nat.gcd 3 b = 1 := by
    have hdiv3 : Nat.gcd 3 b ∣ 3 := Nat.gcd_dvd_left 3 b
    have hdivb : Nat.gcd 3 b ∣ b := Nat.gcd_dvd_right 3 b
    have hne : Nat.gcd 3 b ≠ 0 := by
      intro hzero
      have : b = 0 := by simpa [hzero] using hdivb
      omega
    have hle : Nat.gcd 3 b ≤ 3 :=
      Nat.le_of_dvd (by omega) hdiv3
    have hnot2 : Nat.gcd 3 b ≠ 2 := by
      intro htwo
      have : 2 ∣ 3 := by simpa [htwo] using hdiv3
      norm_num at this
    have hnot3 : Nat.gcd 3 b ≠ 3 := by
      intro hthree
      have h : 3 ∣ b := by simpa [hthree] using hdivb
      exact hb (Nat.mod_eq_zero_of_dvd h)
    omega
  rw [hcov, empiricalModularCovariance_three_coprime_product_zero b hb,
    hgcd]
  norm_num

/-- The gcd covariance identity for modulus three and any positive
second modulus. The divisible case uses the earlier general theorem;
the coprime case uses cancellation over three translated blocks. -/
theorem empiricalModularCovariance_gcd_three_any
    (b T : ℕ) (hb : 0 < b) (hTpos : 0 < T)
    (h3T : 3 ∣ T) (hbT : b ∣ T) :
    empiricalModularCovariance 3 b T =
      (((Nat.gcd 3 b : ℝ) ^ 2 - 1) /
        (12 * (3 : ℝ) * (b : ℝ))) := by
  by_cases hdiv : b % 3 = 0
  · have h3b : 3 ∣ b := Nat.dvd_of_mod_eq_zero hdiv
    exact empiricalModularCovariance_gcd_of_dvd
      3 b T (by norm_num) hb hTpos h3b hbT
  · exact empiricalModularCovariance_gcd_three_coprime
      b T hdiv hTpos h3T hbT

/-- The symmetric all-moduli family for the fixed modulus three. -/
theorem empiricalModularCovariance_gcd_any_three
    (a T : ℕ) (ha : 0 < a) (hTpos : 0 < T)
    (haT : a ∣ T) (h3T : 3 ∣ T) :
    empiricalModularCovariance a 3 T =
      (((Nat.gcd a 3 : ℝ) ^ 2 - 1) /
        (12 * (a : ℝ) * (3 : ℝ))) := by
  calc
    empiricalModularCovariance a 3 T =
        empiricalModularCovariance 3 a T :=
          empiricalModularCovariance_comm a 3 T
    _ = (((Nat.gcd 3 a : ℝ) ^ 2 - 1) /
        (12 * (3 : ℝ) * (a : ℝ))) :=
          empiricalModularCovariance_gcd_three_any
            a T ha hTpos h3T haT
    _ = (((Nat.gcd a 3 : ℝ) ^ 2 - 1) /
        (12 * (a : ℝ) * (3 : ℝ))) := by
          rw [Nat.gcd_comm 3 a]
          congr 1
          ring

/-! ## Chinese remainder theorem: uniform coprime residue pairs -/

/-- The CRT transforms every correlation of functions of two coprime
residue coordinates into the product of their separate complete sums.
This is a finite, exact factorization, not yet the gcd covariance
formula for arbitrary non-coprime moduli. -/
theorem coprime_zmod_product_sum_factorization
    (a b : ℕ) [NeZero a] [NeZero b] [NeZero (a * b)]
    (hcop : a.Coprime b)
    (f : ZMod a → ℝ) (g : ZMod b → ℝ) :
    (∑ m : ZMod (a * b),
      f ((ZMod.chineseRemainder hcop m).1) *
        g ((ZMod.chineseRemainder hcop m).2)) =
      (∑ r : ZMod a, f r) * (∑ s : ZMod b, g s) := by
  let e : ZMod (a * b) ≃ ZMod a × ZMod b :=
    (ZMod.chineseRemainder hcop).toEquiv
  change (∑ m : ZMod (a * b), f (e m).1 * g (e m).2) = _
  rw [Equiv.sum_comp e
    (fun p : ZMod a × ZMod b => f p.1 * g p.2)]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]

/-- A centered function of the first residue coordinate is orthogonal
to every function of the second coordinate, for coprime moduli.
This is the essential CRT cancellation mechanism. -/
theorem coprime_zmod_centered_orthogonality
    (a b : ℕ) [NeZero a] [NeZero b] [NeZero (a * b)]
    (hcop : a.Coprime b)
    (f : ZMod a → ℝ) (g : ZMod b → ℝ)
    (hcenter : (∑ r : ZMod a, f r) = 0) :
    (∑ m : ZMod (a * b),
      f ((ZMod.chineseRemainder hcop m).1) *
        g ((ZMod.chineseRemainder hcop m).2)) = 0 := by
  rw [coprime_zmod_product_sum_factorization a b hcop f g,
    hcenter, zero_mul]

/-- CRT projections agree with the original natural-number residues.
This bridges Mathlib's ring-equivalence formulation of CRT with the
modular fractions used in this project. -/
theorem coprime_zmod_chineseRemainder_nat_coordinates
    (a b m : ℕ) (hcop : a.Coprime b) :
    (ZMod.chineseRemainder hcop (m : ZMod (a * b))).1 =
        (m : ZMod a) ∧
      (ZMod.chineseRemainder hcop (m : ZMod (a * b))).2 =
        (m : ZMod b) := by
  constructor <;> simp

/-- Summing a real function of the standard residue representative
over ZMod n equals summing it over the natural range 0,…,n−1. -/
private theorem sum_zmod_val_eq_sum_range
    (n : ℕ) [NeZero n] (hn : 0 < n) (f : ℕ → ℝ) :
    (∑ x : ZMod n, f x.val) =
      ∑ m ∈ Finset.range n, f m := by
  cases n with
  | zero => omega
  | succ n =>
      change (∑ x : Fin (n + 1), f x.val) =
        ∑ m ∈ Finset.range (n + 1), f m
      exact Fin.sum_univ_eq_sum_range f (n + 1)

/-- The centered real representative of any positive residue ring has
zero complete-period sum. This provides the CRT input for covariance. -/
theorem centered_zmod_residue_sum_zero
    (a : ℕ) [NeZero a] (ha : 0 < a) :
    (∑ r : ZMod a,
      ((r.val : ℝ) / (a : ℝ) -
        (((a - 1 : ℕ) : ℝ) / (2 * (a : ℝ))))) = 0 := by
  rw [sum_zmod_val_eq_sum_range a ha
    (fun m => (m : ℝ) / (a : ℝ) -
      (((a - 1 : ℕ) : ℝ) / (2 * (a : ℝ))))]
  calc
    (∑ m ∈ Finset.range a,
      ((m : ℝ) / (a : ℝ) -
        (((a - 1 : ℕ) : ℝ) / (2 * (a : ℝ))))) =
        ∑ m ∈ Finset.range a, centeredModularFraction m a a := by
          apply Finset.sum_congr rfl
          intro m hm
          rw [centeredModularFraction_common_period m a a
            ha ha (dvd_refl a),
            Nat.mod_eq_of_lt (Finset.mem_range.mp hm)]
    _ = 0 := centeredModularFraction_sum_self_zero a ha

/-- For any positive coprime moduli, the CRT-indexed centered residue
correlation vanishes exactly, without fixing either modulus.
The connection to empiricalModularCovariance still needs to be
expressed in the natural-number indexing of that definition. -/
theorem coprime_zmod_centered_residue_product_zero
    (a b : ℕ) [NeZero a] [NeZero b] [NeZero (a * b)]
    (ha : 0 < a) (hcop : a.Coprime b) :
    (∑ x : ZMod (a * b),
      (((((ZMod.chineseRemainder hcop x).1.val : ℕ) : ℝ) /
          (a : ℝ)) -
        (((a - 1 : ℕ) : ℝ) / (2 * (a : ℝ)))) *
      (((((ZMod.chineseRemainder hcop x).2.val : ℕ) : ℝ) /
          (b : ℝ)) -
        (((b - 1 : ℕ) : ℝ) / (2 * (b : ℝ))))) = 0 := by
  exact coprime_zmod_centered_orthogonality a b hcop
    (fun r => (r.val : ℝ) / (a : ℝ) -
      (((a - 1 : ℕ) : ℝ) / (2 * (a : ℝ))))
    (fun s => (s.val : ℝ) / (b : ℝ) -
      (((b - 1 : ℕ) : ℝ) / (2 * (b : ℝ))))
    (centered_zmod_residue_sum_zero a ha)

/-- CRT gives zero for the product of explicitly centered modular
fractions on a natural-number period of length a*b. This is the
bridge from ZMod to the covariance sum used by the project. -/
theorem coprime_centered_modular_sum_zero
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b) :
    (∑ m ∈ Finset.range (a * b),
      (((((m % a : ℕ) : ℝ) / (a : ℝ)) -
          (((a - 1 : ℕ) : ℝ) / (2 * (a : ℝ)))) *
        ((((m % b : ℕ) : ℝ) / (b : ℝ)) -
          (((b - 1 : ℕ) : ℝ) / (2 * (b : ℝ)))))) = 0 := by
  have habpos : 0 < a * b := Nat.mul_pos ha hb
  letI : NeZero a := ⟨Nat.ne_of_gt ha⟩
  letI : NeZero b := ⟨Nat.ne_of_gt hb⟩
  letI : NeZero (a * b) := ⟨Nat.ne_of_gt habpos⟩
  let f : ℕ → ℝ := fun m =>
    ((((m % a : ℕ) : ℝ) / (a : ℝ)) -
      (((a - 1 : ℕ) : ℝ) / (2 * (a : ℝ)))) *
    ((((m % b : ℕ) : ℝ) / (b : ℝ)) -
      (((b - 1 : ℕ) : ℝ) / (2 * (b : ℝ))))
  have hcoord_a (x : ZMod (a * b)) :
      (ZMod.chineseRemainder hcop x).1.val = x.val % a := by
    have heq :
        (ZMod.chineseRemainder hcop x).1 = (x.val : ZMod a) := by
      simpa only [ZMod.natCast_zmod_val] using
        (coprime_zmod_chineseRemainder_nat_coordinates a b x.val hcop).1
    calc
      (ZMod.chineseRemainder hcop x).1.val =
          (x.val : ZMod a).val := congrArg ZMod.val heq
      _ = x.val % a := ZMod.val_natCast a x.val
  have hcoord_b (x : ZMod (a * b)) :
      (ZMod.chineseRemainder hcop x).2.val = x.val % b := by
    have heq :
        (ZMod.chineseRemainder hcop x).2 = (x.val : ZMod b) := by
      simpa only [ZMod.natCast_zmod_val] using
        (coprime_zmod_chineseRemainder_nat_coordinates a b x.val hcop).2
    calc
      (ZMod.chineseRemainder hcop x).2.val =
          (x.val : ZMod b).val := congrArg ZMod.val heq
      _ = x.val % b := ZMod.val_natCast b x.val
  have hsumz : (∑ x : ZMod (a * b), f x.val) = 0 := by
    calc
      (∑ x : ZMod (a * b), f x.val) =
          (∑ x : ZMod (a * b),
            (((((ZMod.chineseRemainder hcop x).1.val : ℕ) : ℝ) /
                  (a : ℝ)) -
              (((a - 1 : ℕ) : ℝ) / (2 * (a : ℝ)))) *
            (((((ZMod.chineseRemainder hcop x).2.val : ℕ) : ℝ) /
                  (b : ℝ)) -
              (((b - 1 : ℕ) : ℝ) / (2 * (b : ℝ))))) := by
            apply Finset.sum_congr rfl
            intro x hx
            dsimp [f]
            rw [hcoord_a x, hcoord_b x]
      _ = 0 := coprime_zmod_centered_residue_product_zero a b ha hcop
  rw [sum_zmod_val_eq_sum_range (a * b) habpos f] at hsumz
  simpa only [f] using hsumz

/-- The exact gcd covariance identity for *every* positive coprime
pair, on *every* positive common averaging period. It follows from
CRT factorization and the zero mean of the centered residues. -/
theorem empiricalModularCovariance_gcd_coprime
    (a b T : ℕ) (ha : 0 < a) (hb : 0 < b) (hTpos : 0 < T)
    (hcop : a.Coprime b) (haT : a ∣ T) (hbT : b ∣ T) :
    empiricalModularCovariance a b T =
      (((Nat.gcd a b : ℝ) ^ 2 - 1) /
        (12 * (a : ℝ) * (b : ℝ))) := by
  have habpos : 0 < a * b := Nat.mul_pos ha hb
  have ha_ab : a ∣ a * b := ⟨b, rfl⟩
  have hb_ab : b ∣ a * b := ⟨a, by simp [Nat.mul_comm]⟩
  have hcov :
      empiricalModularCovariance a b T =
        empiricalModularCovariance a b (a * b) := by
    calc
      empiricalModularCovariance a b T =
          empiricalModularCovariance a b (Nat.lcm a b) :=
            empiricalModularCovariance_eq_lcm a b T
              ha hb hTpos haT hbT
      _ = empiricalModularCovariance a b (a * b) :=
            (empiricalModularCovariance_eq_lcm a b (a * b)
              ha hb habpos ha_ab hb_ab).symm
  have hbase : empiricalModularCovariance a b (a * b) = 0 := by
    rw [empiricalModularCovariance_common_period_explicit
      a b (a * b) ha hb habpos ha_ab hb_ab]
    rw [coprime_centered_modular_sum_zero a b ha hb hcop]
    simp
  have hgcd : Nat.gcd a b = 1 := hcop
  rw [hcov, hbase, hgcd]
  norm_num

/-! ## General gcd-fiber decomposition -/

/-- Splitting a range of length n*g into successive blocks of length g.
This reindexing is the first step in decomposing an arbitrary pair of
moduli by their gcd, without selecting particular numeric moduli. -/
private theorem sum_range_mul_blocks
    (n g : ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ Finset.range (n * g), f m) =
      ∑ k ∈ Finset.range n, ∑ t ∈ Finset.range g, f (k * g + t) := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        (∑ m ∈ Finset.range (n.succ * g), f m) =
            (∑ m ∈ Finset.range (n * g), f m) +
            (∑ t ∈ Finset.range g, f (n * g + t)) := by
              simpa only [Nat.succ_mul] using
                (Finset.sum_range_add f (n * g) g)
        _ = (∑ k ∈ Finset.range n,
                ∑ t ∈ Finset.range g, f (k * g + t)) +
            (∑ t ∈ Finset.range g, f (n * g + t)) := by rw [ih]
        _ = ∑ k ∈ Finset.range n.succ,
                ∑ t ∈ Finset.range g, f (k * g + t) := by
                  rw [Finset.sum_range_succ]

/-- On a fixed remainder t modulo g, reduction modulo g*r
is equivalent to reduction of the quotient coordinate modulo r. -/
private theorem gcd_fiber_mod
    (g r k t : ℕ) (hg : 0 < g) (hr : 0 < r) (ht : t < g) :
    (k * g + t) % (g * r) = g * (k % r) + t := by
  have hk : k % r + 1 ≤ r := by
    have := Nat.mod_lt k hr
    omega
  have hmul : g * (k % r) + g ≤ g * r := by
    simpa [Nat.mul_add] using (Nat.mul_le_mul_left g hk)
  have hlt : g * (k % r) + t < g * r := by omega
  have hdecomp :
      k * g + t = (k / r) * (g * r) + (g * (k % r) + t) := by
    calc
      k * g + t = (k % r + r * (k / r)) * g + t := by
        rw [Nat.mod_add_div]
      _ = (k / r) * (g * r) + (g * (k % r) + t) := by ring
  rw [hdecomp]
  simp [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hlt]

/-- A positive pair of arbitrary moduli has coprime quotients after
dividing by its positive gcd; this is the arithmetic input to the CRT
on each gcd fiber. -/
theorem gcd_reduced_moduli_coprime
    (a b : ℕ) (ha : 0 < a) :
    (a / Nat.gcd a b).Coprime (b / Nat.gcd a b) := by
  exact Nat.coprime_div_gcd_div_gcd
    (Nat.gcd_pos_of_pos_left b ha)

/-- Exact decomposition of a centered modular residue on a gcd
fiber: an independent quotient-residue fluctuation plus a correction
depending only on the residue t modulo the gcd g. -/
theorem centered_residue_on_gcd_fiber
    (g r k t : ℕ) (hg : 0 < g) (hr : 0 < r) (ht : t < g) :
    (((( (k * g + t) % (g * r) : ℕ) : ℝ) / ((g * r : ℕ) : ℝ)) -
      (((g * r - 1 : ℕ) : ℝ) / (2 * ((g * r : ℕ) : ℝ)))) =
    (((((k % r : ℕ) : ℝ) / (r : ℝ)) -
      (((r - 1 : ℕ) : ℝ) / (2 * (r : ℝ)))) +
      (((t : ℝ) - (((g - 1 : ℕ) : ℝ) / 2)) /
        ((g : ℝ) * (r : ℝ)))) := by
  rw [gcd_fiber_mod g r k t hg hr ht]
  have hgr : 0 < g * r := Nat.mul_pos hg hr
  have hsub : g * r - 1 = g * (r - 1) + (g - 1) := by
    calc
      g * r - 1 = g * ((r - 1) + 1) - 1 := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
      _ = g * (r - 1) + (g - 1) := by
        rw [Nat.mul_add]
        omega
  rw [hsub]
  have hgsub : (((g - 1 : ℕ) : ℝ)) = (g : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ g)]
    norm_num
  have hrsub : (((r - 1 : ℕ) : ℝ)) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r)]
    norm_num
  simp only [Nat.cast_add, Nat.cast_mul]
  rw [hgsub, hrsub]
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hg)
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  field_simp [hgR, hrR]
  <;> ring

/-- CRT makes any two independently centered coprime residue
functions uncorrelated; after adding arbitrary constants u and v,
their sum over the product period is precisely r*s*u*v.
This holds for arbitrary positive coprime quotient moduli r,s. -/
private theorem coprime_centered_shifted_product_sum
    (r s : ℕ) (hr : 0 < r) (hs : 0 < s) (hcop : r.Coprime s)
    (u v : ℝ) :
    (∑ k ∈ Finset.range (r * s),
      (centeredModularFraction k r r + u) *
        (centeredModularFraction k s s + v)) =
      ((r * s : ℕ) : ℝ) * u * v := by
  let fr : ℕ → ℝ := fun k => centeredModularFraction k r r
  let fs : ℕ → ℝ := fun k => centeredModularFraction k s s
  have hperiodR (m : ℕ) : fr (m + r) = fr m := by
    dsimp [fr]
    rw [centeredModularFraction_common_period (m + r) r r
          hr hr (dvd_refl r),
      centeredModularFraction_common_period m r r hr hr (dvd_refl r)]
    have hmod : (m + r) % r = m % r := by simp [Nat.add_mod]
    rw [hmod]
  have hperiodS (m : ℕ) : fs (m + s) = fs m := by
    dsimp [fs]
    rw [centeredModularFraction_common_period (m + s) s s
          hs hs (dvd_refl s),
      centeredModularFraction_common_period m s s hs hs (dvd_refl s)]
    have hmod : (m + s) % s = m % s := by simp [Nat.add_mod]
    rw [hmod]
  have hsumR : (∑ k ∈ Finset.range (r * s), fr k) = 0 := by
    have h := sum_range_mul_of_period fr r s hperiodR
    rw [Nat.mul_comm s r] at h
    rw [h, centeredModularFraction_sum_self_zero r hr]
    ring
  have hsumS : (∑ k ∈ Finset.range (r * s), fs k) = 0 := by
    have h := sum_range_mul_of_period fs s r hperiodS
    rw [h, centeredModularFraction_sum_self_zero s hs]
    ring
  have hprod : (∑ k ∈ Finset.range (r * s), fr k * fs k) = 0 := by
    calc
      (∑ k ∈ Finset.range (r * s), fr k * fs k) =
          (∑ k ∈ Finset.range (r * s),
            ((((k % r : ℕ) : ℝ) / (r : ℝ)) -
              (((r - 1 : ℕ) : ℝ) / (2 * (r : ℝ)))) *
            ((((k % s : ℕ) : ℝ) / (s : ℝ)) -
              (((s - 1 : ℕ) : ℝ) / (2 * (s : ℝ))))) := by
            apply Finset.sum_congr rfl
            intro k hk
            dsimp [fr, fs]
            rw [centeredModularFraction_common_period k r r hr hr
                  (dvd_refl r),
              centeredModularFraction_common_period k s s hs hs
                  (dvd_refl s)]
      _ = 0 := coprime_centered_modular_sum_zero r s hr hs hcop
  change (∑ k ∈ Finset.range (r * s), (fr k + u) * (fs k + v)) =
    ((r * s : ℕ) : ℝ) * u * v
  calc
    (∑ k ∈ Finset.range (r * s), (fr k + u) * (fs k + v)) =
        ∑ k ∈ Finset.range (r * s),
          (fr k * fs k + v * fr k + u * fs k + u * v) := by
            apply Finset.sum_congr rfl
            intro k hk
            ring
    _ = (∑ k ∈ Finset.range (r * s), fr k * fs k) +
        v * (∑ k ∈ Finset.range (r * s), fr k) +
        u * (∑ k ∈ Finset.range (r * s), fs k) +
        ((r * s : ℕ) : ℝ) * (u * v) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
    _ = ((r * s : ℕ) : ℝ) * u * v := by
          rw [hprod, hsumR, hsumS]
          ring

/-- The full covariance formula for *any* two moduli with a common
factor g and coprime quotients r,s. This is the general arithmetic
reduction, with no numeric moduli singled out. -/
theorem empiricalModularCovariance_mul_coprime
    (g r s T : ℕ) (hg : 0 < g) (hr : 0 < r) (hs : 0 < s)
    (hcop : r.Coprime s) (hTpos : 0 < T)
    (hrT : g * r ∣ T) (hsT : g * s ∣ T) :
    empiricalModularCovariance (g * r) (g * s) T =
      (((g : ℝ) ^ 2 - 1) /
        (12 * ((g * r : ℕ) : ℝ) * ((g * s : ℕ) : ℝ))) := by
  let P : ℕ := (r * s) * g
  have hP : 0 < P := by
    dsimp [P]
    exact Nat.mul_pos (Nat.mul_pos hr hs) hg
  have hgr : 0 < g * r := Nat.mul_pos hg hr
  have hgs : 0 < g * s := Nat.mul_pos hg hs
  have hgrP : g * r ∣ P := ⟨s, by dsimp [P]; ring⟩
  have hgsP : g * s ∣ P := ⟨r, by dsimp [P]; ring⟩
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hg)
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hs)
  let h : ℕ → ℝ := fun t =>
    ((t : ℝ) - (((g - 1 : ℕ) : ℝ) / 2)) / (g : ℝ)
  have hcenterR (k t : ℕ) (ht : t < g) :
      centeredModularFraction (k * g + t) (g * r) P =
        centeredModularFraction k r r + h t / (r : ℝ) := by
    rw [centeredModularFraction_common_period
        (k * g + t) (g * r) P hgr hP hgrP,
      centeredModularFraction_common_period k r r hr hr (dvd_refl r)]
    rw [centered_residue_on_gcd_fiber g r k t hg hr ht]
    dsimp [h]
    field_simp [hgR, hrR]
  have hcenterS (k t : ℕ) (ht : t < g) :
      centeredModularFraction (k * g + t) (g * s) P =
        centeredModularFraction k s s + h t / (s : ℝ) := by
    rw [centeredModularFraction_common_period
        (k * g + t) (g * s) P hgs hP hgsP,
      centeredModularFraction_common_period k s s hs hs (dvd_refl s)]
    rw [centered_residue_on_gcd_fiber g s k t hg hs ht]
    dsimp [h]
    field_simp [hgR, hsR]
  have hfiber (t : ℕ) (ht : t < g) :
      (∑ k ∈ Finset.range (r * s),
        centeredModularFraction (k * g + t) (g * r) P *
          centeredModularFraction (k * g + t) (g * s) P) =
        (h t) ^ 2 := by
    calc
      (∑ k ∈ Finset.range (r * s),
        centeredModularFraction (k * g + t) (g * r) P *
          centeredModularFraction (k * g + t) (g * s) P) =
        (∑ k ∈ Finset.range (r * s),
          (centeredModularFraction k r r + h t / (r : ℝ)) *
            (centeredModularFraction k s s + h t / (s : ℝ))) := by
              apply Finset.sum_congr rfl
              intro k hk
              rw [hcenterR k t ht, hcenterS k t ht]
      _ = (((r * s : ℕ) : ℝ) * (h t / (r : ℝ)) *
          (h t / (s : ℝ))) :=
            coprime_centered_shifted_product_sum r s hr hs hcop
              (h t / (r : ℝ)) (h t / (s : ℝ))
      _ = (h t) ^ 2 := by
            rw [Nat.cast_mul]
            field_simp [hrR, hsR]
  have hsum :
      (∑ m ∈ Finset.range P,
        centeredModularFraction m (g * r) P *
          centeredModularFraction m (g * s) P) =
      ∑ t ∈ Finset.range g, (h t) ^ 2 := by
    dsimp [P]
    rw [sum_range_mul_blocks (r * s) g
      (fun m => centeredModularFraction m (g * r) ((r * s) * g) *
        centeredModularFraction m (g * s) ((r * s) * g))]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    exact hfiber t (Finset.mem_range.mp ht)
  have hdiagval (t : ℕ) (ht : t < g) :
      h t = centeredModularFraction t g g := by
    rw [centeredModularFraction_common_period t g g hg hg (dvd_refl g),
      Nat.mod_eq_of_lt ht]
    dsimp [h]
    field_simp [hgR]
  have hdiag :
      (∑ t ∈ Finset.range g, (h t) ^ 2) =
      (g : ℝ) * empiricalModularCovariance g g g := by
    have hsquares :
        (∑ t ∈ Finset.range g, (h t) ^ 2) =
        (∑ t ∈ Finset.range g,
          centeredModularFraction t g g * centeredModularFraction t g g) := by
            apply Finset.sum_congr rfl
            intro t ht
            rw [hdiagval t (Finset.mem_range.mp ht)]
            ring
    rw [hsquares]
    unfold empiricalModularCovariance
    field_simp [hgR]
  have hperiod :
      empiricalModularCovariance (g * r) (g * s) T =
        empiricalModularCovariance (g * r) (g * s) P := by
    calc
      empiricalModularCovariance (g * r) (g * s) T =
          empiricalModularCovariance (g * r) (g * s)
            (Nat.lcm (g * r) (g * s)) :=
              empiricalModularCovariance_eq_lcm
                (g * r) (g * s) T hgr hgs hTpos hrT hsT
      _ = empiricalModularCovariance (g * r) (g * s) P :=
          (empiricalModularCovariance_eq_lcm
            (g * r) (g * s) P hgr hgs hP hgrP hgsP).symm
  calc
    empiricalModularCovariance (g * r) (g * s) T =
        empiricalModularCovariance (g * r) (g * s) P := hperiod
    _ = (∑ t ∈ Finset.range g, (h t) ^ 2) / (P : ℝ) := by
          unfold empiricalModularCovariance
          rw [hsum]
    _ = (((g : ℝ) ^ 2 - 1) /
        (12 * ((g * r : ℕ) : ℝ) * ((g * s : ℕ) : ℝ))) := by
          rw [hdiag, empiricalModularCovariance_diagonal g hg]
          dsimp [P]
          push_cast
          field_simp [hgR, hrR, hsR]

/-- General exact covariance of centered rational modular fractions.
There are no comparability or coprimality hypotheses on the original
positive moduli: their gcd is factored out and the reduced moduli
are treated by CRT over every fiber. -/
theorem empiricalModularCovariance_gcd_general
    (a b T : ℕ) (ha : 0 < a) (hb : 0 < b) (hTpos : 0 < T)
    (haT : a ∣ T) (hbT : b ∣ T) :
    empiricalModularCovariance a b T =
      (((Nat.gcd a b : ℝ) ^ 2 - 1) /
        (12 * (a : ℝ) * (b : ℝ))) := by
  let g : ℕ := Nat.gcd a b
  let r : ℕ := a / g
  let s : ℕ := b / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hagr : g * r = a := Nat.mul_div_cancel' hga
  have hbgs : g * s = b := Nat.mul_div_cancel' hgb
  have hr : 0 < r := by
    by_contra hn
    have hrzero : r = 0 := Nat.eq_zero_of_not_pos hn
    have hazero : a = 0 := by simpa [hrzero] using hagr.symm
    omega
  have hs : 0 < s := by
    by_contra hn
    have hszero : s = 0 := Nat.eq_zero_of_not_pos hn
    have hbzero : b = 0 := by simpa [hszero] using hbgs.symm
    omega
  have hcop : r.Coprime s :=
    gcd_reduced_moduli_coprime a b ha
  have hrT : g * r ∣ T := by rw [hagr]; exact haT
  have hsT : g * s ∣ T := by rw [hbgs]; exact hbT
  have h := empiricalModularCovariance_mul_coprime
    g r s T hg hr hs hcop hTpos hrT hsT
  simpa only [hagr, hbgs, g] using h

/-- The full second moment of the truncated Möbius rounding error is
an explicit finite gcd-weighted quadratic form on every positive
common averaging period. This is exact, with no unproved covariance
term left; no linear-in-B upper bound is inferred here. -/
theorem empiricalSecondMoment_eq_gcd_sum
    (B T : ℕ) (hTpos : 0 < T)
    (hT : ∀ d ∈ Finset.Icc 1 B, d ∣ T) :
    empiricalSecondMoment B T =
      ∑ a ∈ Finset.Icc 1 B,
      ∑ b ∈ Finset.Icc 1 B,
        (moebiusReal a * moebiusReal b) *
          (((Nat.gcd a b : ℝ) ^ 2 - 1) /
            (12 * (a : ℝ) * (b : ℝ))) := by
  rw [empiricalSecondMoment_eq_covariance_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [empiricalModularCovariance_gcd_general
    a b T (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1
      hTpos (hT a ha) (hT b hb)]

/-! ## Boundary cases for the full gcd covariance identity -/

/-- The centered fractional part for modulus one vanishes identically. -/
theorem centeredModularFraction_one (m H : ℕ) :
    centeredModularFraction m 1 H = 0 := by
  simp [centeredModularFraction, modularFractionMean, Nat.mod_one]

/-- The covariance with the constant modulus-one residue is zero. -/
theorem empiricalModularCovariance_one_left (b H : ℕ) :
    empiricalModularCovariance 1 b H = 0 := by
  simp [empiricalModularCovariance, centeredModularFraction_one]

theorem empiricalModularCovariance_one_right (a H : ℕ) :
    empiricalModularCovariance a 1 H = 0 := by
  rw [empiricalModularCovariance_comm]
  exact empiricalModularCovariance_one_left a H

/-- The desired gcd formula holds whenever the first modulus is one.
No common-period hypothesis is needed for this boundary case. -/
theorem empiricalModularCovariance_gcd_one_left (b H : ℕ) :
    empiricalModularCovariance 1 b H =
      (((Nat.gcd 1 b : ℝ) ^ 2 - 1) /
        (12 * (1 : ℝ) * (b : ℝ))) := by
  simp [empiricalModularCovariance_one_left]

/-! ## Variance-to-GCD-energy transfer (research draft)

These lemmas isolate the exact harmonic correction before the analytic
squarefree counting argument. The asymptotic itself is not asserted here.
-/

/-- Uncentered Möbius-weighted GCD quadratic form. -/
noncomputable def moebiusGcdEnergy (B : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 B, ∑ b ∈ Finset.Icc 1 B,
    (moebiusReal a * moebiusReal b) *
      ((Nat.gcd a b : ℝ) ^ 2 / ((a : ℝ) * (b : ℝ)))

/-- Finite harmonic Möbius sum, contributing the exact centering correction. -/
noncomputable def varianceHarmonicCorrection (B : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 B, moebiusReal a / (a : ℝ)

/-- The variance is the GCD energy minus the harmonic correction, divided by 12. -/
theorem twelve_mul_variance_eq_gcd_energy_sub_sq
    (B T : ℕ) (hTpos : 0 < T)
    (hT : ∀ d ∈ Finset.Icc 1 B, d ∣ T) :
    12 * empiricalSecondMoment B T =
      moebiusGcdEnergy B - varianceHarmonicCorrection B ^ 2 := by
  rw [empiricalSecondMoment_eq_gcd_sum B T hTpos hT]
  unfold moebiusGcdEnergy varianceHarmonicCorrection
  have hsq :
      (∑ a ∈ Finset.Icc 1 B, moebiusReal a / (a : ℝ)) ^ 2 =
        ∑ a ∈ Finset.Icc 1 B, ∑ b ∈ Finset.Icc 1 B,
          (moebiusReal a / (a : ℝ)) * (moebiusReal b / (b : ℝ)) := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mul_sum]
  rw [hsq, ← Finset.sum_sub_distrib]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  have ha0 : (a : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt ((Finset.mem_Icc.mp ha).1))
  have hb0 : (b : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt ((Finset.mem_Icc.mp hb).1))
  field_simp [ha0, hb0] <;> ring

/-- Finite quantitative transfer from GCD energy to the actual periodic
variance. Neither of the two error estimates is silently assumed proved. -/
theorem variance_error_le_of_gcd_energy_error
    (B T : ℕ) (c K L : ℝ) (hTpos : 0 < T)
    (hT : ∀ d ∈ Finset.Icc 1 B, d ∣ T)
    (hEnergy : |moebiusGcdEnergy B - c * (B : ℝ)| ≤ K)
    (hCorrection : varianceHarmonicCorrection B ^ 2 ≤ L) :
    |empiricalSecondMoment B T - c * (B : ℝ) / 12| ≤ (K + L) / 12 := by
  have heq := twelve_mul_variance_eq_gcd_energy_sub_sq B T hTpos hT
  have hlo := (abs_le.mp hEnergy).1
  have hhi := (abs_le.mp hEnergy).2
  have hnonneg := sq_nonneg (varianceHarmonicCorrection B)
  apply abs_le.mpr
  constructor <;> linarith

/-! ## Exact GCD reindexing (research draft)

We separate the finite change of variables from the squarefree counting
estimate. No analytic remainder bound is assumed by these identities.
-/

/-- Triples (g,r,s) corresponding to positive pairs (g*r,g*s) at most B,
with coprime reduced moduli. -/
def gcdEnergyTriples (B : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Icc 1 B) ×ˢ ((Finset.Icc 1 B) ×ˢ (Finset.Icc 1 B))).filter
    (fun p => p.2.1.Coprime p.2.2 ∧ p.1 * p.2.1 ≤ B ∧ p.1 * p.2.2 ≤ B)

/-- Exact reindexing of the uncentered GCD energy into coprime reduced
pairs and their common factor, before applying Möbius multiplicativity. -/
theorem moebiusGcdEnergy_eq_triple_sum (B : ℕ) :
    moebiusGcdEnergy B =
      ∑ p ∈ gcdEnergyTriples B,
        (moebiusReal (p.1 * p.2.1) * moebiusReal (p.1 * p.2.2)) /
          ((p.2.1 : ℝ) * (p.2.2 : ℝ)) := by
  classical
  calc
    moebiusGcdEnergy B =
        ∑ p ∈ ((Finset.Icc 1 B) ×ˢ (Finset.Icc 1 B)),
          (moebiusReal p.1 * moebiusReal p.2) *
            ((Nat.gcd p.1 p.2 : ℝ) ^ 2 / ((p.1 : ℝ) * (p.2 : ℝ))) := by
      simp only [moebiusGcdEnergy, Finset.sum_product]
    _ = _ := by
      symm
      refine Finset.sum_bij'
        (fun p _ => (p.1 * p.2.1, p.1 * p.2.2))
        (fun p _ => (Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2,
          p.2 / Nat.gcd p.1 p.2)) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨g, r, s⟩ hp
        simp only [gcdEnergyTriples, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc] at hp
        rcases hp with ⟨⟨⟨hg1, hgB⟩, ⟨hr1, hrB⟩, ⟨hs1, hsB⟩⟩,
          hcop, hgr, hgs⟩
        simp only [Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨Nat.mul_pos (by omega) (by omega), hgr⟩,
          ⟨Nat.mul_pos (by omega) (by omega), hgs⟩⟩
      · rintro ⟨a, b⟩ hp
        simp only [Finset.mem_product, Finset.mem_Icc] at hp
        rcases hp with ⟨⟨ha1, haB⟩, ⟨hb1, hbB⟩⟩
        have ha : 0 < a := by omega
        have hb : 0 < b := by omega
        have hg := Nat.gcd_pos_of_pos_left b ha
        have hr := Nat.div_gcd_pos_of_pos_left b ha
        have hs := Nat.div_gcd_pos_of_pos_right a hb
        have hagr : Nat.gcd a b * (a / Nat.gcd a b) = a :=
          Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
        have hbgs : Nat.gcd a b * (b / Nat.gcd a b) = b :=
          Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
        simp only [gcdEnergyTriples, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc]
        exact ⟨⟨⟨hg, (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)).trans haB⟩,
          ⟨hr, (Nat.div_le_self a _).trans haB⟩,
          ⟨hs, (Nat.div_le_self b _).trans hbB⟩⟩,
          gcd_reduced_moduli_coprime a b ha,
          hagr.trans_le haB, hbgs.trans_le hbB⟩
      · rintro ⟨g, r, s⟩ hp
        simp only [gcdEnergyTriples, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc] at hp
        rcases hp with ⟨⟨⟨hg1, hgB⟩, ⟨hr1, hrB⟩, ⟨hs1, hsB⟩⟩,
          hcop, hgr, hgs⟩
        have hg : 0 < g := by omega
        have h : Nat.gcd (g * r) (g * s) = g := by
          rw [Nat.gcd_mul_left, hcop.gcd_eq_one, Nat.mul_one]
        change (Nat.gcd (g * r) (g * s), (g * r) / Nat.gcd (g * r) (g * s),
          (g * s) / Nat.gcd (g * r) (g * s)) = (g, r, s)
        rw [h]
        simp only [Nat.mul_div_cancel_left r hg, Nat.mul_div_cancel_left s hg]
      · rintro ⟨a, b⟩ hp
        change (Nat.gcd a b * (a / Nat.gcd a b),
          Nat.gcd a b * (b / Nat.gcd a b)) = (a, b)
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left a b),
          Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]
      · rintro ⟨g, r, s⟩ hp
        simp only [gcdEnergyTriples, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc] at hp
        rcases hp with ⟨⟨⟨hg1, hgB⟩, ⟨hr1, hrB⟩, ⟨hs1, hsB⟩⟩,
          hcop, hgr, hgs⟩
        have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
        have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
        have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
        change (moebiusReal (g * r) * moebiusReal (g * s)) /
          ((r : ℝ) * (s : ℝ)) =
          (moebiusReal (g * r) * moebiusReal (g * s)) *
            ((Nat.gcd (g * r) (g * s) : ℝ) ^ 2 /
              (((g * r : ℕ) : ℝ) * ((g * s : ℕ) : ℝ)))
        rw [Nat.gcd_mul_left, hcop.gcd_eq_one, Nat.mul_one]
        push_cast
        field_simp [hgR, hrR, hsR] <;> ring

/-- Finite error accumulation: a pointwise squarefree counting error
can be summed with absolute Möbius weights, without assuming cancellation. -/
theorem weighted_count_error_le (I : Finset (ℕ × ℕ))
    (w q main err : ℕ × ℕ → ℝ)
    (h : ∀ p ∈ I, |q p - main p| ≤ err p) :
    |(∑ p ∈ I, w p * q p) - ∑ p ∈ I, w p * main p| ≤
      ∑ p ∈ I, |w p| * err p := by
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ p ∈ I, (w p * q p - w p * main p)| ≤
        ∑ p ∈ I, |w p * q p - w p * main p| := by
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (h p hp) (abs_nonneg _)

/-! ## Squarefree weights on the GCD fibers -/

/-- The squarefree indicator restricted to common factors coprime
to both reduced moduli. -/
noncomputable def coprimeSquarefreeWeight (g r s : ℕ) : ℝ :=
  if g.Coprime r ∧ g.Coprime s then moebiusReal g ^ 2 else 0

private theorem moebiusReal_mul_coprime_draft (g r : ℕ)
    (h : g.Coprime r) :
    moebiusReal (g * r) = moebiusReal g * moebiusReal r := by
  simp only [moebiusReal_eq_int_cast]
  have hm : ArithmeticFunction.moebius (g * r) =
      ArithmeticFunction.moebius g * ArithmeticFunction.moebius r := by
    first
    | exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h
    | exact ArithmeticFunction.isMultiplicative_moebius.2 h
    | exact?
  exact_mod_cast hm

private theorem moebiusReal_mul_eq_zero_of_not_coprime (g r : ℕ)
    (h : ¬ g.Coprime r) : moebiusReal (g * r) = 0 := by
  have hn : ¬ Squarefree (g * r) := fun hs =>
    h (Nat.coprime_of_squarefree_mul hs)
  simp only [moebiusReal_eq_int_cast]
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn]
  norm_num

/-- All Möbius sign cancellations in the common factor are exact:
only the squarefree indicator for the common factor survives. -/
theorem moebius_common_factor_product (g r s : ℕ) :
    moebiusReal (g * r) * moebiusReal (g * s) =
      moebiusReal r * moebiusReal s * coprimeSquarefreeWeight g r s := by
  classical
  by_cases hr : g.Coprime r <;> by_cases hs : g.Coprime s
  · rw [moebiusReal_mul_coprime_draft g r hr,
      moebiusReal_mul_coprime_draft g s hs]
    rw [coprimeSquarefreeWeight, if_pos ⟨hr, hs⟩]
    ring
  · rw [moebiusReal_mul_eq_zero_of_not_coprime g s hs]
    rw [coprimeSquarefreeWeight, if_neg (fun h => hs h.2)]
    ring
  · rw [moebiusReal_mul_eq_zero_of_not_coprime g r hr]
    rw [coprimeSquarefreeWeight, if_neg (fun h => hr h.1)]
    ring
  · rw [moebiusReal_mul_eq_zero_of_not_coprime g r hr]
    rw [coprimeSquarefreeWeight, if_neg (fun h => hr h.1)]
    ring

/-- The weight is exactly the indicator of the arithmetic conditions;
no probabilistic independence assumption is involved. -/
theorem coprimeSquarefreeWeight_eq_indicator (g r s : ℕ) :
    coprimeSquarefreeWeight g r s =
      if g.Coprime r ∧ g.Coprime s ∧ Squarefree g then 1 else 0 := by
  classical
  unfold coprimeSquarefreeWeight
  have hsq : moebiusReal g ^ 2 = if Squarefree g then 1 else 0 := by
    by_cases h : Squarefree g
    · simp only [if_pos h]
      simp only [moebiusReal_eq_int_cast]
      exact_mod_cast (ArithmeticFunction.moebius_sq_eq_one_of_squarefree h)
    · simp only [if_neg h]
      simp only [moebiusReal_eq_int_cast]
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
      norm_num
  rw [hsq]
  by_cases hr : g.Coprime r
  · by_cases hs : g.Coprime s
    · rw [if_pos ⟨hr, hs⟩]
      by_cases hg : Squarefree g
      · rw [if_pos hg, if_pos ⟨hr, hs, hg⟩]
      · rw [if_neg hg, if_neg (fun h => hg h.2.2)]
    · rw [if_neg (fun h => hs h.2), if_neg (fun h => hs h.2.1)]
  · rw [if_neg (fun h => hr h.1), if_neg (fun h => hr h.1)]

/-- Exact GCD-energy formula with squarefree indicator weights. -/
theorem moebiusGcdEnergy_eq_squarefree_triple_sum (B : ℕ) :
    moebiusGcdEnergy B =
      ∑ p ∈ gcdEnergyTriples B,
        ((moebiusReal p.2.1 * moebiusReal p.2.2) /
          ((p.2.1 : ℝ) * (p.2.2 : ℝ))) *
            coprimeSquarefreeWeight p.1 p.2.1 p.2.2 := by
  rw [moebiusGcdEnergy_eq_triple_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [moebius_common_factor_product]
  ring

/-! ## Grouping the squarefree count by the reduced pair -/

/-- Count of positive squarefree g ≤ X coprime to both r and s.
The indicator identity above identifies this real sum with a count. -/
noncomputable def coprimeSquarefreeCount (X r s : ℕ) : ℝ :=
  ∑ g ∈ Finset.Icc 1 X, coprimeSquarefreeWeight g r s

/-- The existing squarefree count at parameters 1 and q is an actual
cardinality. Expose the identity for use in local counting arguments. -/
theorem coprimeSquarefreeCount_one_eq_card (X q : ℕ) :
    coprimeSquarefreeCount X 1 q =
      (((Finset.Icc 1 X).filter (fun m => m.Coprime q ∧ Squarefree m)).card : ℝ) := by
  classical
  unfold coprimeSquarefreeCount
  simp only [coprimeSquarefreeWeight_eq_indicator, Nat.coprime_one_right, true_and]
  rw [← Finset.sum_filter]
  simp

/-- The finite cutoffs g*r ≤ B and g*s ≤ B are equivalent to
g ≤ floor(B / max(r,s)) for positive reduced moduli. -/
theorem gcdEnergy_cutoff_filter (B r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    (Finset.Icc 1 B).filter (fun g => g * r ≤ B ∧ g * s ≤ B) =
      Finset.Icc 1 (B / max r s) := by
  ext g
  simp only [Finset.mem_filter, Finset.mem_Icc]
  have hm : 0 < max r s := lt_of_lt_of_le hr (le_max_left _ _)
  constructor
  · rintro ⟨⟨hg1, hgB⟩, hgr, hgs⟩
    refine ⟨hg1, (Nat.le_div_iff_mul_le hm).2 ?_⟩
    by_cases h : r ≤ s
    · simpa only [max_eq_right h] using hgs
    · simpa only [max_eq_left (le_of_not_ge h)] using hgr
  · rintro ⟨hg1, hg⟩
    have hmul := (Nat.le_div_iff_mul_le hm).1 hg
    refine ⟨⟨hg1, hg.trans (Nat.div_le_self B _)⟩, ?_, ?_⟩
    · exact (Nat.mul_le_mul_left g (le_max_left r s)).trans hmul
    · exact (Nat.mul_le_mul_left g (le_max_right r s)).trans hmul

/-- Exact grouped squarefree-count formula for the Möbius GCD energy.
This is the finite arithmetic identity needed for the asymptotic
analysis; it contains no error term or asymptotic hypothesis. -/
theorem moebiusGcdEnergy_eq_squarefree_count_sum (B : ℕ) :
    moebiusGcdEnergy B =
      ∑ p ∈ ((Finset.Icc 1 B) ×ˢ (Finset.Icc 1 B)),
        if p.1.Coprime p.2 then
          (moebiusReal p.1 * moebiusReal p.2 / ((p.1 : ℝ) * (p.2 : ℝ))) *
            coprimeSquarefreeCount (B / max p.1 p.2) p.1 p.2
        else 0 := by
  classical
  rw [moebiusGcdEnergy_eq_squarefree_triple_sum]
  unfold gcdEnergyTriples
  rw [Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
  apply Finset.sum_congr rfl
  rintro ⟨r, s⟩ hp
  have hr : 0 < r := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1).1
  have hs : 0 < s := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).2).1
  change (∑ g ∈ Finset.Icc 1 B,
    if r.Coprime s ∧ g * r ≤ B ∧ g * s ≤ B then
      (moebiusReal r * moebiusReal s / ((r : ℝ) * (s : ℝ))) *
        coprimeSquarefreeWeight g r s else 0) =
    if r.Coprime s then
      (moebiusReal r * moebiusReal s / ((r : ℝ) * (s : ℝ))) *
        coprimeSquarefreeCount (B / max r s) r s else 0
  by_cases hcop : r.Coprime s
  · rw [if_pos hcop]
    calc
      _ = ∑ g ∈ Finset.Icc 1 B,
          if g * r ≤ B ∧ g * s ≤ B then
            (moebiusReal r * moebiusReal s / ((r : ℝ) * (s : ℝ))) *
              coprimeSquarefreeWeight g r s else 0 := by
        apply Finset.sum_congr rfl
        intro g hg
        by_cases hc : g * r ≤ B ∧ g * s ≤ B
        · rw [if_pos ⟨hcop, hc⟩, if_pos hc]
        · rw [if_neg (fun h => hc h.2), if_neg hc]
      _ = _ := by
        rw [← Finset.sum_filter, gcdEnergy_cutoff_filter B r s hr hs]
        unfold coprimeSquarefreeCount
        rw [Finset.mul_sum]
  · rw [if_neg hcop]
    apply Finset.sum_eq_zero
    intro g hg
    exact if_neg (fun h => hcop h.1)

/-! ## Inclusion-exclusion for squarefree counting

The finite identities here are preparatory to a uniform asymptotic.
The Euler-product density and infinite-series tail are separate obligations.
-/

/-- A squarefree remainder does not contribute to the integer square part. -/
theorem square_dvd_iff_dvd_square_part (n b a d : ℕ)
    (hn : n ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (heq : b ^ 2 * a = n) (ha : Squarefree a) :
    d ^ 2 ∣ n ↔ d ∣ b := by
  have hnfac (p : ℕ) :
      n.factorization p = 2 * b.factorization p + a.factorization p := by
    rw [← heq, Nat.factorization_mul (pow_ne_zero _ hb) ha.ne_zero,
      Nat.factorization_pow]
    simp [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
  constructor
  · intro h
    apply (Nat.factorization_le_iff_dvd hd hb).mp
    intro p
    have hh := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd) hn).mpr h p
    rw [Nat.factorization_pow] at hh
    simp only [Finsupp.smul_apply, nsmul_eq_mul] at hh
    rw [hnfac p] at hh
    have hsmall := ha.natFactorization_le_one p
    omega
  · intro h
    exact (pow_dvd_pow_of_dvd h 2).trans (heq ▸ dvd_mul_right (b ^ 2) a)

/-- Exact squarefree indicator from Möbius inversion on the square divisors. -/
theorem squarefree_indicator_eq_moebius_square_divisors (n X : ℕ)
    (hn : 0 < n) (hnX : n ≤ X) :
    (if Squarefree n then (1 : ℝ) else 0) =
      ∑ d ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun d => d ^ 2 ∣ n),
        moebiusReal d := by
  obtain ⟨a, b, ha, hb, hab, hsf⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hset :
      (Finset.Icc 1 (Nat.sqrt X)).filter (fun d => d ^ 2 ∣ n) =
        b.divisors := by
    ext d
    constructor
    · intro hd
      obtain ⟨hdi, hdiv⟩ := Finset.mem_filter.mp hd
      have hdpos : 0 < d := (Finset.mem_Icc.mp hdi).1
      exact Nat.mem_divisors.mpr
        ⟨(square_dvd_iff_dvd_square_part n b a d hn.ne' hb.ne' hdpos.ne'
          hab hsf).mp hdiv, hb.ne'⟩
    · intro hd
      have hdb := Nat.dvd_of_mem_divisors hd
      have hdpos := Nat.pos_of_mem_divisors hd
      have hdiv := (square_dvd_iff_dvd_square_part n b a d hn.ne' hb.ne'
        hdpos.ne' hab hsf).mpr hdb
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdpos, ?_⟩, hdiv⟩
      apply Nat.le_sqrt.mpr
      simpa only [pow_two] using (Nat.le_of_dvd hn hdiv).trans hnX
  rw [hset, moebiusReal_sum_divisors]
  have hiff : Squarefree n ↔ b = 1 := by
    constructor
    · intro h
      have hd : b * b ∣ n := ⟨a, by simpa [pow_two] using hab.symm⟩
      exact Nat.isUnit_iff.mp (h b hd)
    · intro h
      have hna : n = a := by simpa [h] using hab.symm
      rw [hna]
      exact hsf
  by_cases hn' : Squarefree n
  · rw [if_pos hn', if_pos (hiff.mp hn')]
  · rw [if_neg hn', if_neg (fun hb' => hn' (hiff.mpr hb'))]

/-- Exact coprimality indicator expressed by divisors of the fixed modulus. -/
theorem coprime_indicator_eq_moebius_divisors (n q : ℕ) (hq : 0 < q) :
    (if n.Coprime q then (1 : ℝ) else 0) =
      ∑ e ∈ q.divisors.filter (fun e => e ∣ n), moebiusReal e := by
  have hset : q.divisors.filter (fun e => e ∣ n) = (Nat.gcd n q).divisors := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors]
    have hg : Nat.gcd n q ≠ 0 := (Nat.gcd_pos_of_pos_right n hq).ne'
    constructor
    · rintro ⟨⟨heq, _⟩, hen⟩
      exact ⟨Nat.dvd_gcd hen heq, hg⟩
    · rintro ⟨he, _⟩
      exact ⟨⟨he.trans (Nat.gcd_dvd_right n q), hq.ne'⟩,
        he.trans (Nat.gcd_dvd_left n q)⟩
  rw [hset, moebiusReal_sum_divisors]

/-- Uniform error at most one for an individual positive divisor. -/
theorem integer_quotient_error_le_one (X k : ℕ) (hk : 0 < k) :
    |((X / k : ℕ) : ℝ) - (X : ℝ) / (k : ℝ)| ≤ 1 := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hmod : (X : ℝ) =
      ((X % k : ℕ) : ℝ) + (k : ℝ) * ((X / k : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div X k).symm
  have hmodLt : ((X % k : ℕ) : ℝ) < (k : ℝ) := by
    exact_mod_cast Nat.mod_lt X hk
  have hmodNonneg : (0 : ℝ) ≤ ((X % k : ℕ) : ℝ) := by positivity
  have hlow : ((X / k : ℕ) : ℝ) ≤ (X : ℝ) / (k : ℝ) := by
    apply (le_div_iff₀ hkR).2
    nlinarith
  have hupp : (X : ℝ) / (k : ℝ) ≤ ((X / k : ℕ) : ℝ) + 1 := by
    apply (div_le_iff₀ hkR).2
    nlinarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The two divisibility tests in double inclusion-exclusion count
exactly floor(X/lcm(d²,e)) positive integers. -/
theorem square_divisor_and_divisor_card (X d e : ℕ)
    (hd : 0 < d) (he : 0 < e) :
    ((Finset.Icc 1 X).filter (fun n => d ^ 2 ∣ n ∧ e ∣ n)).card =
      X / Nat.lcm (d ^ 2) e := by
  have hs : (Finset.Icc 1 X).filter (fun n => d ^ 2 ∣ n ∧ e ∣ n) =
      (Finset.Icc 1 X).filter (fun n => Nat.lcm (d ^ 2) e ∣ n) := by
    ext n
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hn, hdn, hen⟩
      exact ⟨hn, Nat.lcm_dvd hdn hen⟩
    · rintro ⟨hn, h⟩
      exact ⟨hn, (Nat.dvd_lcm_left _ _).trans h,
        (Nat.dvd_lcm_right _ _).trans h⟩
  rw [hs]
  exact positive_multiples_card X _ (Nat.lcm_pos (pow_pos hd _) he)

/-- Double inclusion-exclusion for the actual squarefree count in the
GCD decomposition. The inner divisor set is that of q=r*s. -/
theorem coprimeSquarefreeCount_eq_double_floor (X r s : ℕ)
    (hr : 0 < r) (hs : 0 < s) :
    coprimeSquarefreeCount X r s =
      ∑ d ∈ Finset.Icc 1 (Nat.sqrt X), ∑ e ∈ (r * s).divisors,
        (moebiusReal d * moebiusReal e) *
          ((X / Nat.lcm (d ^ 2) e : ℕ) : ℝ) := by
  classical
  let D := Finset.Icc 1 (Nat.sqrt X)
  let E := (r * s).divisors
  let N := Finset.Icc 1 X
  let w := fun d e : ℕ => moebiusReal d * moebiusReal e
  have hq : 0 < r * s := Nat.mul_pos hr hs
  unfold coprimeSquarefreeCount
  calc
    _ = ∑ n ∈ N, (if Squarefree n then (1 : ℝ) else 0) *
          (if n.Coprime (r * s) then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [coprimeSquarefreeWeight_eq_indicator]
      have hiff : n.Coprime (r * s) ↔ n.Coprime r ∧ n.Coprime s :=
        Nat.coprime_mul_iff_right
      by_cases hc : n.Coprime (r * s)
      · obtain ⟨hnr, hns⟩ := hiff.mp hc
        rw [if_pos hc]
        by_cases hsf : Squarefree n
        · rw [if_pos hsf, if_pos ⟨hnr, hns, hsf⟩, mul_one]
        · rw [if_neg hsf, if_neg (fun h => hsf h.2.2), mul_one]
      · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr ⟨h.1, h.2.1⟩)), mul_zero]
    _ = ∑ n ∈ N, ∑ d ∈ D, ∑ e ∈ E,
          if d ^ 2 ∣ n ∧ e ∣ n then w d e else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn' : 0 < n ∧ n ≤ X := Finset.mem_Icc.mp hn
      rw [squarefree_indicator_eq_moebius_square_divisors n X hn'.1 hn'.2,
        coprime_indicator_eq_moebius_divisors n (r * s) hq]
      simp only [Finset.sum_filter, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      by_cases hdv : d ^ 2 ∣ n <;> by_cases hev : e ∣ n <;>
        simp [hdv, hev, w]
    _ = ∑ d ∈ D, ∑ e ∈ E, ∑ n ∈ N,
          if d ^ 2 ∣ n ∧ e ∣ n then w d e else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
      have hepos : 0 < e := Nat.pos_of_mem_divisors he
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [square_divisor_and_divisor_card X d e hdpos hepos]
      dsimp [w]
      ring

/-- Truncated density coefficient in double inclusion-exclusion.
Its infinite limit is not assumed to be the Euler product here. -/
noncomputable def squarefreeDensityPartial (D q : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ q.divisors,
    moebiusReal d * moebiusReal e / (Nat.lcm (d ^ 2) e : ℝ)

/-- Public finite-sum expansion of the density coefficient. This permits
other research modules to reuse the existing coefficient without relying
on access to the implementation of this definition. -/
theorem squarefreeDensityPartial_eq_double_sum (D q : ℕ) :
    squarefreeDensityPartial D q =
      ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ q.divisors,
        moebiusReal d * moebiusReal e / (Nat.lcm (d ^ 2) e : ℝ) := by
  rfl

/-- Uniform finite rounding estimate, with the explicit divisor-count
factor and the integer square-root cutoff. Only the finite density
coefficient is used; its infinite tail remains to be bounded. -/
theorem coprimeSquarefreeCount_sub_partial_density_le (X r s : ℕ)
    (hr : 0 < r) (hs : 0 < s) :
    |coprimeSquarefreeCount X r s -
      (X : ℝ) * squarefreeDensityPartial (Nat.sqrt X) (r * s)| ≤
        (Nat.sqrt X : ℝ) * ((r * s).divisors.card : ℝ) := by
  classical
  rw [coprimeSquarefreeCount_eq_double_floor X r s hr hs]
  unfold squarefreeDensityPartial
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  let F := fun d e : ℕ =>
    (moebiusReal d * moebiusReal e) *
        ((X / Nat.lcm (d ^ 2) e : ℕ) : ℝ) -
      (X : ℝ) * (moebiusReal d * moebiusReal e /
        (Nat.lcm (d ^ 2) e : ℝ))
  change |∑ d ∈ Finset.Icc 1 (Nat.sqrt X),
    ∑ e ∈ (r * s).divisors, F d e| ≤ _
  calc
    |∑ d ∈ Finset.Icc 1 (Nat.sqrt X), ∑ e ∈ (r * s).divisors, F d e| ≤
        ∑ d ∈ Finset.Icc 1 (Nat.sqrt X), |∑ e ∈ (r * s).divisors, F d e| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 (Nat.sqrt X), ((r * s).divisors.card : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      calc
        |∑ e ∈ (r * s).divisors, F d e| ≤
            ∑ e ∈ (r * s).divisors, |F d e| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ e ∈ (r * s).divisors, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro e he
          have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
          have hepos : 0 < e := Nat.pos_of_mem_divisors he
          have hk : 0 < Nat.lcm (d ^ 2) e := Nat.lcm_pos (pow_pos hdpos _) hepos
          have hw : |moebiusReal d * moebiusReal e| ≤ 1 := by
            rw [abs_mul]
            calc
              _ ≤ 1 * 1 := mul_le_mul (moebiusReal_abs_le_one d)
                (moebiusReal_abs_le_one e) (abs_nonneg _) (by norm_num)
              _ = 1 := by ring
          have hrew :
              (moebiusReal d * moebiusReal e) *
                  ((X / Nat.lcm (d ^ 2) e : ℕ) : ℝ) -
                (X : ℝ) * (moebiusReal d * moebiusReal e /
                  (Nat.lcm (d ^ 2) e : ℝ)) =
              (moebiusReal d * moebiusReal e) *
                (((X / Nat.lcm (d ^ 2) e : ℕ) : ℝ) -
                  (X : ℝ) / (Nat.lcm (d ^ 2) e : ℝ)) := by ring
          dsimp [F]
          rw [hrew, abs_mul]
          calc
            _ ≤ 1 * 1 := mul_le_mul hw (integer_quotient_error_le_one X _ hk)
              (abs_nonneg _) (by norm_num)
            _ = 1 := by ring
        _ = ((r * s).divisors.card : ℝ) := by simp
    _ = (Nat.sqrt X : ℝ) * ((r * s).divisors.card : ℝ) := by simp

/-! ## Infinite density and its quantitative tail

We construct the density directly by an absolutely convergent series.
Identification with its Euler product is not needed for this estimate.
-/

/-- The d-th coefficient of the squarefree density. -/
noncomputable def squarefreeDensityTerm (q d : ℕ) : ℝ :=
  ∑ e ∈ q.divisors, moebiusReal d * moebiusReal e / (Nat.lcm (d ^ 2) e : ℝ)

/-- Absolute coefficient bound, uniform in the modulus. -/
theorem squarefreeDensityTerm_abs_le (q d : ℕ) (hd : 0 < d) :
    |squarefreeDensityTerm q d| ≤ (q.divisors.card : ℝ) / (d : ℝ)^2 := by
  unfold squarefreeDensityTerm
  calc
    _ ≤ ∑ e ∈ q.divisors,
      |moebiusReal d * moebiusReal e / (Nat.lcm (d ^ 2) e : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ q.divisors, (1 : ℝ) / (d : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro e he
      have hepos : 0 < e := Nat.pos_of_mem_divisors he
      have hlpos : 0 < Nat.lcm (d ^ 2) e := Nat.lcm_pos (pow_pos hd _) hepos
      have hlR : (0 : ℝ) < (Nat.lcm (d ^ 2) e : ℝ) := by exact_mod_cast hlpos
      have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      have hdl : (d : ℝ)^2 ≤ (Nat.lcm (d ^ 2) e : ℝ) := by
        exact_mod_cast Nat.le_of_dvd hlpos (Nat.dvd_lcm_left (d ^ 2) e)
      rw [abs_div, abs_of_pos hlR, abs_mul]
      calc
        _ ≤ 1 / (Nat.lcm (d ^ 2) e : ℝ) := by
          apply div_le_div_of_nonneg_right _ hlR.le
          calc
            _ ≤ 1 * 1 := mul_le_mul (moebiusReal_abs_le_one d)
              (moebiusReal_abs_le_one e) (abs_nonneg _) (by norm_num)
            _ = 1 := by ring
        _ ≤ 1 / (d : ℝ)^2 := one_div_le_one_div_of_le (pow_pos hdR _) hdl
    _ = _ := by simp [div_eq_mul_inv, nsmul_eq_mul]

/-- Absolute convergence of the density series (indexed by d=n+1). -/
theorem squarefreeDensityTerm_summable_abs (q : ℕ) :
    Summable (fun n : ℕ => |squarefreeDensityTerm q (n+1)|) := by
  have hp : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have hp' : Summable (fun n : ℕ => (1 : ℝ) / ((n+1 : ℕ) : ℝ)^2) :=
    (summable_nat_add_iff 1).2 hp
  apply Summable.of_norm_bounded (hp'.mul_left (q.divisors.card : ℝ))
  intro n
  rw [Real.norm_eq_abs, abs_abs]
  simpa only [div_eq_mul_inv, one_mul] using
    squarefreeDensityTerm_abs_le q (n+1) (Nat.succ_pos n)

/-- The density, defined by the convergent series of arithmetic coefficients. -/
noncomputable def squarefreeDensity (q : ℕ) : ℝ :=
  ∑' n : ℕ, squarefreeDensityTerm q (n+1)

/-- The absolute normalization is a separate corollary of the existing
density series and the reciprocal zeta identity at 2. -/
theorem squarefreeDensity_one_eq_six_div_pi_sq :
    squarefreeDensity 1 = 6 / Real.pi^2 := by
  let f : ℕ → ℂ := fun k => (ArithmeticFunction.moebius k : ℂ)
  have hs : 1 < (2 : ℂ).re := by norm_num
  have hsum : Summable (fun k : ℕ => LSeries.term f (2 : ℂ) k) :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  have hbridge : (squarefreeDensity 1 : ℂ) = LSeries f 2 := by
    unfold squarefreeDensity LSeries
    rw [Complex.ofReal_tsum, hsum.tsum_eq_zero_add, LSeries.term_zero, zero_add]
    apply tsum_congr
    intro k
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero k), Complex.cpow_two]
    have hm : moebiusReal 1 = 1 := by simp [moebiusReal_eq_int_cast]
    simp [squarefreeDensityTerm, hm, moebiusReal_eq_int_cast, f,
      Complex.ofReal_div, Complex.ofReal_pow]
  have hi : LSeries 1 (2 : ℂ) * LSeries f 2 = 1 :=
    LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs, riemannZeta_two, ← hbridge] at hi
  have hreal : (Real.pi^2/6) * squarefreeDensity 1 = 1 := by
    exact_mod_cast hi
  have hp := Real.pi_pos
  apply (eq_div_iff (by positivity : Real.pi^2 ≠ 0)).2
  nlinarith only [hreal]


/-- The finite density is the ordinary partial sum of the same series. -/
theorem squarefreeDensityPartial_eq_range (D q : ℕ) :
    squarefreeDensityPartial D q =
      ∑ n ∈ Finset.range D, squarefreeDensityTerm q (n+1) := by
  induction D with
  | zero => simp [squarefreeDensityPartial]
  | succ D ih =>
    have hset : Finset.Icc 1 (D+1) = insert (D+1) (Finset.Icc 1 D) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : D+1 ∉ Finset.Icc 1 D := by
      simp only [Finset.mem_Icc]
      omega
    rw [Finset.sum_range_succ, ← ih]
    unfold squarefreeDensityPartial
    rw [hset, Finset.sum_insert hnot]
    unfold squarefreeDensityTerm
    ring

private theorem inv_square_le_telescoping (x : ℝ) (hx : 0 < x) :
    1 / (x+1)^2 ≤ 1/x - 1/(x+1) := by
  have hx1 : 0 < x+1 := by linarith
  calc
    _ ≤ 1 / (x*(x+1)) := by
      apply one_div_le_one_div_of_le (mul_pos hx hx1)
      nlinarith
    _ = _ := by
      field_simp [hx.ne', hx1.ne'] <;> ring

/-- Finite telescoping majorant for the absolute tail of the density series. -/
theorem squarefreeDensity_abs_tail_sum_le (q D N : ℕ) (hD : 0 < D) :
    (∑ n ∈ Finset.range N, |squarefreeDensityTerm q (n+D+1)|) ≤
      (q.divisors.card : ℝ) *
        (1 / (D : ℝ) - 1 / ((N+D : ℕ) : ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hpos : (0 : ℝ) < ((N+D : ℕ) : ℝ) := by exact_mod_cast (show 0 < N+D by omega)
    have hcard : (0 : ℝ) ≤ (q.divisors.card : ℝ) := by positivity
    have hterm := squarefreeDensityTerm_abs_le q (N+D+1) (by omega)
    have htel := mul_le_mul_of_nonneg_left (inv_square_le_telescoping _ hpos) hcard
    have hstep : |squarefreeDensityTerm q (N+D+1)| ≤
        (q.divisors.card : ℝ) *
          (1 / ((N+D : ℕ) : ℝ) - 1 / (((N+1)+D : ℕ) : ℝ)) := by
      calc
        _ ≤ (q.divisors.card : ℝ) / ((N+D+1 : ℕ) : ℝ)^2 := hterm
        _ ≤ _ := by
          push_cast at htel ⊢
          have heq : (N : ℝ) + 1 + (D : ℝ) = (N : ℝ) + (D : ℝ) + 1 := by ring
          rw [heq]
          simpa only [div_eq_mul_inv, one_mul] using htel
    linarith

set_option maxHeartbeats 1000000 in
/-- Explicit tail bound for the infinite squarefree density. -/
theorem squarefreeDensity_sub_partial_abs_le (q D : ℕ) (hD : 0 < D) :
    |squarefreeDensity q - squarefreeDensityPartial D q| ≤
      (q.divisors.card : ℝ) / (D : ℝ) := by
  have habs := squarefreeDensityTerm_summable_abs q
  have hs : Summable (fun n : ℕ => squarefreeDensityTerm q (n+1)) :=
    Summable.of_norm_bounded habs (fun n => by rw [Real.norm_eq_abs])
  have ht : Summable (fun n : ℕ => |squarefreeDensityTerm q (n+D+1)|) := by
    exact (summable_nat_add_iff
      (f := fun n : ℕ => |squarefreeDensityTerm q (n+1)|) D).2 habs
  have hbound : (∑' n : ℕ, |squarefreeDensityTerm q (n+D+1)|) ≤
      (q.divisors.card : ℝ) / (D : ℝ) := by
    apply le_of_tendsto' ht.hasSum.tendsto_sum_nat
    intro N
    have hh := squarefreeDensity_abs_tail_sum_le q D N hD
    have hnon : 0 ≤ (q.divisors.card : ℝ) * (1 / ((N+D : ℕ) : ℝ)) := by positivity
    rw [mul_sub] at hh
    simpa only [div_eq_mul_inv, one_mul] using
      hh.trans (sub_le_self _ hnon)
  have hshift : squarefreeDensityPartial D q +
      (∑' n : ℕ, squarefreeDensityTerm q (n+D+1)) = squarefreeDensity q := by
    rw [squarefreeDensityPartial_eq_range, squarefreeDensity]
    exact hs.sum_add_tsum_nat_add D
  have hdiff : squarefreeDensity q - squarefreeDensityPartial D q =
      (∑' n : ℕ, squarefreeDensityTerm q (n+D+1)) := by linarith
  rw [hdiff]
  apply le_trans _ hbound
  simpa only [Real.norm_eq_abs] using
    (norm_tsum_le_tsum_norm (f := fun n : ℕ => squarefreeDensityTerm q (n+D+1))
      (by simpa only [Real.norm_eq_abs] using ht))

/-- Uniform square-root error for the genuine (infinite) density,
with an explicit constant 4, valid for positive integer cutoffs.
No Riemann hypothesis or Euler-product identity is needed. -/
theorem coprimeSquarefreeCount_sub_density_le (X r s : ℕ)
    (hX : 0 < X) (hr : 0 < r) (hs : 0 < s) :
    |coprimeSquarefreeCount X r s -
      (X : ℝ) * squarefreeDensity (r*s)| ≤
        4 * (Nat.sqrt X : ℝ) * ((r*s).divisors.card : ℝ) := by
  let D := Nat.sqrt X
  let q := r*s
  let t : ℝ := q.divisors.card
  have hD : 0 < D := Nat.sqrt_pos.mpr hX
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hX0 : 0 ≤ (X : ℝ) := by positivity
  have hXle : (X : ℝ) ≤ (D : ℝ)^2 + (D : ℝ) + (D : ℝ) := by
    have hh := Nat.sqrt_le_add X
    exact_mod_cast (show X ≤ D^2+D+D by simpa [D, pow_two] using hh)
  have hXdiv : (X : ℝ) / (D : ℝ) ≤ 3 * (D : ℝ) := by
    apply (div_le_iff₀ hDR).2
    nlinarith
  have ha := coprimeSquarefreeCount_sub_partial_density_le X r s hr hs
  have hb := squarefreeDensity_sub_partial_abs_le q D hD
  change |coprimeSquarefreeCount X r s -
      (X : ℝ) * squarefreeDensityPartial D q| ≤ (D : ℝ)*t at ha
  change |squarefreeDensity q - squarefreeDensityPartial D q| ≤ t / (D : ℝ) at hb
  have hmul :
      |(X : ℝ) * (squarefreeDensityPartial D q - squarefreeDensity q)| ≤
        3*(D : ℝ)*t := by
    rw [abs_mul, abs_of_nonneg hX0, abs_sub_comm]
    calc
      _ ≤ (X : ℝ) * (t / (D : ℝ)) := mul_le_mul_of_nonneg_left hb hX0
      _ = ((X : ℝ) / (D : ℝ)) * t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hXdiv ht
  change |coprimeSquarefreeCount X r s -
      (X : ℝ) * squarefreeDensity q| ≤ 4*(D : ℝ)*t
  calc
    _ = |(coprimeSquarefreeCount X r s -
        (X : ℝ) * squarefreeDensityPartial D q) +
        (X : ℝ) * (squarefreeDensityPartial D q - squarefreeDensity q)| := by
      congr 1 <;> ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

/-! ## Summable majorants for the global variance asymptotic -/

/-- The density is bounded by twice the divisor count, by its first
coefficient and the explicit tail at cutoff one. -/
theorem squarefreeDensity_abs_le (q : ℕ) :
    |squarefreeDensity q| ≤ 2 * (q.divisors.card : ℝ) := by
  have ht := squarefreeDensity_sub_partial_abs_le q 1 (by decide)
  have h1 := squarefreeDensityTerm_abs_le q 1 (by decide)
  have heq : squarefreeDensityPartial 1 q = squarefreeDensityTerm q 1 := by
    rw [squarefreeDensityPartial_eq_range]
    simp
  rw [heq] at ht
  norm_num at ht h1
  calc
    |squarefreeDensity q| =
        |(squarefreeDensity q - squarefreeDensityTerm q 1) +
          squarefreeDensityTerm q 1| := by congr 1 <;> ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

/-- The nonnegative divisor-weighted p-series on positive integers. -/
noncomputable def divisorPSeriesWeight (p : ℝ) (n : ℕ+) : ℝ :=
  ((n : ℕ).divisors.card : ℝ) * (1 / ((n : ℕ) : ℝ)^p)

theorem divisorPSeriesWeight_nonneg (p : ℝ) (n : ℕ+) :
    0 ≤ divisorPSeriesWeight p n := by
  unfold divisorPSeriesWeight
  positivity

set_option maxHeartbeats 1000000 in
/-- The divisor-weighted p-series converges for every real exponent p>1.
The proof groups the product of two ordinary p-series by the product of
their positive integer indices. -/
theorem divisorPSeriesWeight_summable (p : ℝ) (hp : 1 < p) :
    Summable (divisorPSeriesWeight p) := by
  let f : ℕ+ → ℝ := fun n => 1 / ((n : ℕ) : ℝ)^p
  have hf : Summable f := by
    exact (Real.summable_one_div_nat_rpow.mpr hp).subtype (fun n : ℕ => 0 < n)
  have hnon (n : ℕ+) : 0 ≤ f n := by dsimp [f]; positivity
  have hprod : Summable (fun x : ℕ+ × ℕ+ => f x.1 * f x.2) :=
    hf.mul_of_nonneg hf hnon hnon
  have hsig : Summable (fun x : (n : ℕ+) ×
      {a // a ∈ (n : ℕ).divisorsAntidiagonal} => f x.1) := by
    have hh := (sigmaAntidiagonalEquivProd.summable_iff
      (f := fun x : ℕ+ × ℕ+ => f x.1 * f x.2)).2 hprod
    apply hh.congr
    intro x
    have heq := divisorsAntidiagonalFactors_eq x.2
    change f (divisorsAntidiagonalFactors x.1 x.2).1 *
      f (divisorsAntidiagonalFactors x.1 x.2).2 = f x.1
    dsimp [f]
    rw [one_div, one_div, one_div, ← mul_inv,
      ← Real.mul_rpow (by positivity) (by positivity), ← Nat.cast_mul]
    exact congrArg (fun n : ℕ => ((n : ℝ)^p)⁻¹) heq
  have hsig' := (summable_sigma_of_nonneg (fun x => hnon x.1)).mp hsig
  apply hsig'.2.congr
  intro n
  have hcard : (n : ℕ).divisorsAntidiagonal.card = (n : ℕ).divisors.card := by
    rw [← Nat.map_div_right_divisors, Finset.card_map]
  simp only [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_coe, hcard, divisorPSeriesWeight, f]

/-- A summable product majorant at the specific exponent needed for
the square-root error in the GCD-energy asymptotic. -/
theorem divisorQuarterProduct_summable :
    Summable (fun x : ℕ+ × ℕ+ =>
      divisorPSeriesWeight (5/4 : ℝ) x.1 * divisorPSeriesWeight (5/4 : ℝ) x.2) := by
  have h := divisorPSeriesWeight_summable (5/4 : ℝ) (by norm_num)
  exact h.mul_of_nonneg h (divisorPSeriesWeight_nonneg _) (divisorPSeriesWeight_nonneg _)

/-- Arithmetic part of the comparison with the summable product.
Coprimality is important: it gives exact multiplicativity of the divisor count. -/
theorem coprime_divisor_count_mul (r s : ℕ) (h : r.Coprime s) :
    ((r*s).divisors.card : ℝ) =
      (r.divisors.card : ℝ) * (s.divisors.card : ℝ) := by
  exact_mod_cast h.card_divisors_mul

/-- Finite approximation to the leading GCD-energy coefficient. -/
noncomputable def gcdEnergyDensityPartial (B : ℕ) : ℝ :=
  ∑ p ∈ ((Finset.Icc 1 B) ×ˢ (Finset.Icc 1 B)),
    if p.1.Coprime p.2 then
      (moebiusReal p.1 * moebiusReal p.2 / ((p.1 : ℝ) * (p.2 : ℝ))) *
        (squarefreeDensity (p.1*p.2) / (max p.1 p.2 : ℝ))
    else 0

/-- Counting error after passing from an integer quotient to the
corresponding real quotient. Both contributions are explicit. -/
theorem squarefreeCount_real_cutoff_error (B r s : ℕ)
    (hr : 0 < r) (hs : 0 < s) (hm : max r s ≤ B) :
    |coprimeSquarefreeCount (B / max r s) r s -
      ((B : ℝ) / (max r s : ℝ)) * squarefreeDensity (r*s)| ≤
        (4 * (Nat.sqrt (B / max r s) : ℝ) + 2) *
          ((r*s).divisors.card : ℝ) := by
  let m := max r s
  let X := B/m
  have hmpos : 0 < m := lt_of_lt_of_le hr (le_max_left _ _)
  have hX : 0 < X := Nat.div_pos hm hmpos
  have ha := coprimeSquarefreeCount_sub_density_le X r s hX hr hs
  have hb := integer_quotient_error_le_one B m hmpos
  have hc := squarefreeDensity_abs_le (r*s)
  have hmul :
      |((X : ℝ) - (B : ℝ) / (m : ℝ)) * squarefreeDensity (r*s)| ≤
        2 * ((r*s).divisors.card : ℝ) := by
    rw [abs_mul]
    have hb' : |(X : ℝ) - (B : ℝ) / (m : ℝ)| ≤ 1 := hb
    calc
      _ ≤ 1 * (2 * ((r*s).divisors.card : ℝ)) :=
        mul_le_mul hb' hc (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have hmcast : (m : ℝ) = max (r : ℝ) (s : ℝ) := by
    dsimp [m]
    by_cases h : r ≤ s
    · have h' : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast h
      rw [max_eq_right h, max_eq_right h']
    · have h' : s ≤ r := le_of_not_ge h
      have h'' : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast h'
      rw [max_eq_left h', max_eq_left h'']
  rw [← hmcast]
  change |coprimeSquarefreeCount X r s -
      ((B : ℝ) / (m : ℝ)) * squarefreeDensity (r*s)| ≤ _
  calc
    _ = |(coprimeSquarefreeCount X r s - (X : ℝ)*squarefreeDensity (r*s)) +
        ((X : ℝ) - (B : ℝ)/(m : ℝ))*squarefreeDensity (r*s)| := by
      congr 1 <;> ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by
      change _ ≤ (4 * (Nat.sqrt X : ℝ) + 2) * ((r*s).divisors.card : ℝ)
      linarith

/-- Exact GCD-energy formula with its leading finite coefficient
and the summed uniform squarefree error. -/
theorem gcdEnergy_sub_densityPartial_le (B : ℕ) :
    |moebiusGcdEnergy B - (B : ℝ)*gcdEnergyDensityPartial B| ≤
      ∑ p ∈ ((Finset.Icc 1 B) ×ˢ (Finset.Icc 1 B)),
        if p.1.Coprime p.2 then
          ((4 * (Nat.sqrt (B / max p.1 p.2) : ℝ) + 2) *
            ((p.1*p.2).divisors.card : ℝ)) / ((p.1 : ℝ)*(p.2 : ℝ))
        else 0 := by
  classical
  rw [moebiusGcdEnergy_eq_squarefree_count_sum]
  unfold gcdEnergyDensityPartial
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ ((Finset.Icc 1 B) ×ˢ (Finset.Icc 1 B)),
        |(if p.1.Coprime p.2 then
            (moebiusReal p.1 * moebiusReal p.2 / ((p.1 : ℝ) * (p.2 : ℝ))) *
              coprimeSquarefreeCount (B / max p.1 p.2) p.1 p.2 else 0) -
          (B : ℝ)*(if p.1.Coprime p.2 then
            (moebiusReal p.1 * moebiusReal p.2 / ((p.1 : ℝ) * (p.2 : ℝ))) *
              (squarefreeDensity (p.1*p.2) / (max p.1 p.2 : ℝ)) else 0)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      rintro ⟨r,s⟩ hp
      have hr := Finset.mem_Icc.mp (Finset.mem_product.mp hp).1
      have hs := Finset.mem_Icc.mp (Finset.mem_product.mp hp).2
      have hR : (0 : ℝ) < (r : ℝ) * (s : ℝ) := by
        have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr.1
        have hs' : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs.1
        positivity
      by_cases hcop : r.Coprime s
      · change |(if r.Coprime s then _ else 0) -
          (B : ℝ)*(if r.Coprime s then _ else 0)| ≤
          (if r.Coprime s then _ else 0)
        rw [if_pos hcop, if_pos hcop, if_pos hcop]
        have hrew :
            (moebiusReal r * moebiusReal s / ((r : ℝ)*(s : ℝ))) *
                coprimeSquarefreeCount (B / max r s) r s -
              (B : ℝ)*((moebiusReal r * moebiusReal s / ((r : ℝ)*(s : ℝ))) *
                (squarefreeDensity (r*s) / (max r s : ℝ))) =
            (moebiusReal r * moebiusReal s / ((r : ℝ)*(s : ℝ))) *
              (coprimeSquarefreeCount (B / max r s) r s -
                ((B : ℝ) / (max r s : ℝ))*squarefreeDensity (r*s)) := by ring
        rw [hrew, abs_mul, abs_div, abs_of_pos hR]
        have hw : |moebiusReal r * moebiusReal s| ≤ 1 := by
          rw [abs_mul]
          calc
            _ ≤ 1*1 := mul_le_mul (moebiusReal_abs_le_one r)
              (moebiusReal_abs_le_one s) (abs_nonneg _) (by norm_num)
            _ = 1 := by ring
        have he := squarefreeCount_real_cutoff_error B r s hr.1 hs.1 (max_le hr.2 hs.2)
        calc
          _ ≤ (1 / ((r : ℝ)*(s : ℝ))) *
            ((4 * (Nat.sqrt (B / max r s) : ℝ) + 2) *
              ((r*s).divisors.card : ℝ)) :=
            mul_le_mul (div_le_div_of_nonneg_right hw hR.le) he
              (abs_nonneg _) (by positivity)
          _ = _ := by ring
      · change |(if r.Coprime s then _ else 0) -
          (B : ℝ)*(if r.Coprime s then _ else 0)| ≤
          (if r.Coprime s then _ else 0)
        rw [if_neg hcop, if_neg hcop, if_neg hcop]
        norm_num

/-! ## Global square-root majorant -/

/-- The divisor majorant on natural indices (the zero index contributes zero). -/
noncomputable def divisorQuarterWeight (r : ℕ) : ℝ :=
  (r.divisors.card : ℝ) * (1 / (r : ℝ)^(5/4 : ℝ))

theorem divisorQuarterWeight_nonneg (r : ℕ) : 0 ≤ divisorQuarterWeight r := by
  unfold divisorQuarterWeight
  positivity

theorem divisorQuarterWeight_summable : Summable divisorQuarterWeight := by
  apply (summable_pnat_iff_summable_nat (f := divisorQuarterWeight)).mp
  exact divisorPSeriesWeight_summable (5/4 : ℝ) (by norm_num)

/-- A single nonnegative summable majorant on the entire product. -/
noncomputable def gcdEnergyMajorant (p : ℕ × ℕ) : ℝ :=
  divisorQuarterWeight p.1 * divisorQuarterWeight p.2

theorem gcdEnergyMajorant_nonneg (p : ℕ × ℕ) : 0 ≤ gcdEnergyMajorant p :=
  mul_nonneg (divisorQuarterWeight_nonneg _) (divisorQuarterWeight_nonneg _)

theorem gcdEnergyMajorant_summable : Summable gcdEnergyMajorant :=
  divisorQuarterWeight_summable.mul_of_nonneg divisorQuarterWeight_summable
    divisorQuarterWeight_nonneg divisorQuarterWeight_nonneg

noncomputable def gcdEnergyMajorantTotal : ℝ := ∑' p : ℕ × ℕ, gcdEnergyMajorant p

theorem gcdEnergyMajorantTotal_nonneg : 0 ≤ gcdEnergyMajorantTotal :=
  tsum_nonneg gcdEnergyMajorant_nonneg

/-- Elementary comparison between the product of quarter powers and the
square root of the maximum. -/
theorem quarter_product_le_sqrt_max (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    r^(1/4 : ℝ) * s^(1/4 : ℝ) ≤ Real.sqrt (max r s) := by
  have hm : 0 < max r s := lt_of_lt_of_le hr (le_max_left _ _)
  calc
    _ ≤ (max r s)^(1/4 : ℝ) * (max r s)^(1/4 : ℝ) :=
      mul_le_mul
        (Real.rpow_le_rpow hr.le (le_max_left _ _) (by norm_num))
        (Real.rpow_le_rpow hs.le (le_max_right _ _) (by norm_num))
        (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hm.le _)
    _ = _ := by
      rw [← Real.rpow_add hm, Real.sqrt_eq_rpow]
      norm_num

/-- The factor left after dividing by the product of the quarter powers. -/
theorem gcdEnergyMajorant_eq_div (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    gcdEnergyMajorant (r,s) =
      ((r.divisors.card : ℝ)*(s.divisors.card : ℝ)) /
        (((r : ℝ)*(s : ℝ))*((r : ℝ)^(1/4 : ℝ)*(s : ℝ)^(1/4 : ℝ))) := by
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hpow (x : ℝ) (hx : 0 < x) : x^(5/4 : ℝ) = x*x^(1/4 : ℝ) := by
    rw [show (5/4 : ℝ) = 1+1/4 by norm_num, Real.rpow_add hx, Real.rpow_one]
  unfold gcdEnergyMajorant divisorQuarterWeight
  dsimp only
  rw [hpow _ hrR, hpow _ hsR]
  ring

/-- The integer square-root quotient times the square root of the
(real) maximum is bounded by the square root of the original cutoff. -/
theorem sqrt_quotient_mul_sqrt_max_le (B r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    (Nat.sqrt (B / max r s) : ℝ) * Real.sqrt (max (r : ℝ) (s : ℝ)) ≤
      Real.sqrt (B : ℝ) := by
  let m := max r s
  have hmcast : (m : ℝ) = max (r : ℝ) (s : ℝ) := by
    dsimp [m]
    by_cases h : r ≤ s
    · have h' : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast h
      rw [max_eq_right h, max_eq_right h']
    · have h' : s ≤ r := le_of_not_ge h
      have h'' : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast h'
      rw [max_eq_left h', max_eq_left h'']
  have hnat : (Nat.sqrt (B/m))^2*m ≤ B :=
    (Nat.mul_le_mul_right m (Nat.sqrt_le' (B/m))).trans (Nat.div_mul_le_self B m)
  have hreal : ((Nat.sqrt (B/m) : ℝ)^2) * (m : ℝ) ≤ (B : ℝ) := by exact_mod_cast hnat
  rw [← hmcast]
  change (Nat.sqrt (B/m) : ℝ) * Real.sqrt (m : ℝ) ≤ _
  have hsq : ((Nat.sqrt (B/m) : ℝ) * Real.sqrt (m : ℝ))^2 ≤
      (Real.sqrt (B : ℝ))^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    exact hreal
  have hnon : 0 ≤ (Nat.sqrt (B/m) : ℝ) * Real.sqrt (m : ℝ) := by positivity
  have hnon' : 0 ≤ Real.sqrt (B : ℝ) := Real.sqrt_nonneg _
  nlinarith

/-- Pointwise global majorization, including the integer cutoff rounding.
This avoids any assumption of cancellation in the pair sum. -/
theorem gcdEnergy_pair_error_le_majorant (B r s : ℕ)
    (hr : 0 < r) (hs : 0 < s) (hm : max r s ≤ B) (hc : r.Coprime s) :
    ((4 * (Nat.sqrt (B / max r s) : ℝ) + 2) *
      ((r*s).divisors.card : ℝ)) / ((r : ℝ)*(s : ℝ)) ≤
      6 * Real.sqrt (B : ℝ) * gcdEnergyMajorant (r,s) := by
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  let a := (Nat.sqrt (B / max r s) : ℝ)
  let t := (r : ℝ)^(1/4 : ℝ)*(s : ℝ)^(1/4 : ℝ)
  have ha : 1 ≤ a := by
    have hpos := Nat.div_pos hm (lt_of_lt_of_le hr (le_max_left r s))
    have hn : 1 ≤ Nat.sqrt (B / max r s) := Nat.sqrt_pos.mpr hpos
    dsimp [a]
    exact_mod_cast hn
  have ht : 0 < t := mul_pos (Real.rpow_pos_of_pos hrR _) (Real.rpow_pos_of_pos hsR _)
  have hat : a*t ≤ Real.sqrt (B : ℝ) := by
    calc
      _ ≤ a*Real.sqrt (max (r : ℝ) (s : ℝ)) :=
        mul_le_mul_of_nonneg_left (quarter_product_le_sqrt_max _ _ hrR hsR) (by linarith)
      _ ≤ _ := sqrt_quotient_mul_sqrt_max_le B r s hr hs
  have hstep : (4*a+2)*t ≤ 6*Real.sqrt (B : ℝ) := by
    calc
      _ ≤ (6*a)*t := mul_le_mul_of_nonneg_right (by linarith) ht.le
      _ = 6*(a*t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hat (by norm_num)
  rw [coprime_divisor_count_mul r s hc, gcdEnergyMajorant_eq_div r s hr hs]
  let w := ((r.divisors.card : ℝ)*(s.divisors.card : ℝ))/((r : ℝ)*(s : ℝ))
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hstep' : 4*a+2 ≤ 6*Real.sqrt (B : ℝ)/t := (le_div_iff₀ ht).2 hstep
  calc
    _ = (4*a+2)*w := by dsimp [w,a]; ring
    _ ≤ (6*Real.sqrt (B : ℝ)/t)*w := mul_le_mul_of_nonneg_right hstep' hw
    _ = _ := by dsimp [w,t]; ring

/-- Global square-root error relative to the finite leading coefficient. -/
theorem gcdEnergy_sub_densityPartial_sqrt_le (B : ℕ) :
    |moebiusGcdEnergy B - (B : ℝ)*gcdEnergyDensityPartial B| ≤
      6 * Real.sqrt (B : ℝ) * gcdEnergyMajorantTotal := by
  classical
  calc
    _ ≤ ∑ p ∈ ((Finset.Icc 1 B) ×ˢ (Finset.Icc 1 B)),
        if p.1.Coprime p.2 then
          ((4 * (Nat.sqrt (B / max p.1 p.2) : ℝ) + 2) *
            ((p.1*p.2).divisors.card : ℝ)) / ((p.1 : ℝ)*(p.2 : ℝ))
        else 0 := gcdEnergy_sub_densityPartial_le B
    _ ≤ ∑ p ∈ ((Finset.Icc 1 B) ×ˢ (Finset.Icc 1 B)),
        6 * Real.sqrt (B : ℝ) * gcdEnergyMajorant p := by
      apply Finset.sum_le_sum
      rintro ⟨r,s⟩ hp
      have hr := Finset.mem_Icc.mp (Finset.mem_product.mp hp).1
      have hs := Finset.mem_Icc.mp (Finset.mem_product.mp hp).2
      by_cases hc : r.Coprime s
      · rw [if_pos hc]
        exact gcdEnergy_pair_error_le_majorant B r s hr.1 hs.1 (max_le hr.2 hs.2) hc
      · rw [if_neg hc]
        exact mul_nonneg (by positivity) (gcdEnergyMajorant_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact gcdEnergyMajorant_summable.sum_le_tsum _ (fun p _ => gcdEnergyMajorant_nonneg p)

/-! ## The infinite leading coefficient -/

noncomputable def gcdEnergyDensityTerm (p : ℕ × ℕ) : ℝ :=
  if p.1.Coprime p.2 then
    (moebiusReal p.1 * moebiusReal p.2 / ((p.1 : ℝ) * (p.2 : ℝ))) *
      (squarefreeDensity (p.1*p.2) / (max p.1 p.2 : ℝ))
  else 0

/-- The factor containing the Möbius weights and the density has an
absolute bound that retains the maximum in its denominator. -/
theorem gcdEnergyDensityTerm_abs_le (r s : ℕ) (hr : 0 < r) (hs : 0 < s)
    (hc : r.Coprime s) :
    |gcdEnergyDensityTerm (r,s)| ≤
      (2*((r.divisors.card : ℝ)*(s.divisors.card : ℝ))) /
        (((r : ℝ)*(s : ℝ))*max (r : ℝ) (s : ℝ)) := by
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hm : 0 < max (r : ℝ) (s : ℝ) := lt_of_lt_of_le hrR (le_max_left _ _)
  have hrs := mul_pos hrR hsR
  unfold gcdEnergyDensityTerm
  dsimp only
  rw [if_pos hc, abs_mul, abs_div, abs_of_pos hrs, abs_div, abs_of_pos hm]
  have hw : |moebiusReal r * moebiusReal s| ≤ 1 := by
    rw [abs_mul]
    calc
      _ ≤ 1*1 := mul_le_mul (moebiusReal_abs_le_one r)
        (moebiusReal_abs_le_one s) (abs_nonneg _) (by norm_num)
      _ = 1 := by ring
  have hden := squarefreeDensity_abs_le (r*s)
  rw [coprime_divisor_count_mul r s hc] at hden
  calc
    _ ≤ (1/((r : ℝ)*(s : ℝ))) *
        ((2*((r.divisors.card : ℝ)*(s.divisors.card : ℝ))) /
          max (r : ℝ) (s : ℝ)) :=
      mul_le_mul (div_le_div_of_nonneg_right hw hrs.le)
        (div_le_div_of_nonneg_right hden hm.le)
        (div_nonneg (abs_nonneg _) hm.le) (by positivity)
    _ = _ := by ring

/-- Absolute comparison with the summable divisor majorant. -/
theorem gcdEnergyDensityTerm_abs_le_majorant (p : ℕ × ℕ) :
    |gcdEnergyDensityTerm p| ≤ 2*gcdEnergyMajorant p := by
  rcases p with ⟨r,s⟩
  by_cases hr : 0 < r
  · by_cases hs : 0 < s
    · by_cases hc : r.Coprime s
      · have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
        have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
        let m := max (r : ℝ) (s : ℝ)
        let t := (r : ℝ)^(1/4 : ℝ)*(s : ℝ)^(1/4 : ℝ)
        have hm : 1 ≤ m := by
          have h : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          exact h.trans (le_max_left _ _)
        have ht : 0 < t := mul_pos (Real.rpow_pos_of_pos hrR _) (Real.rpow_pos_of_pos hsR _)
        have htm : t ≤ m := by
          apply (quarter_product_le_sqrt_max _ _ hrR hsR).trans
          have hsq := Real.sq_sqrt (show 0 ≤ m by linarith)
          have hn := Real.sqrt_nonneg m
          nlinarith
        rw [gcdEnergyMajorant_eq_div r s hr hs]
        calc
          _ ≤ (2*((r.divisors.card : ℝ)*(s.divisors.card : ℝ))) /
            (((r : ℝ)*(s : ℝ))*m) := gcdEnergyDensityTerm_abs_le r s hr hs hc
          _ ≤ (2*((r.divisors.card : ℝ)*(s.divisors.card : ℝ))) /
            (((r : ℝ)*(s : ℝ))*t) := by
            apply div_le_div_of_nonneg_left (by positivity)
              (mul_pos (mul_pos hrR hsR) ht)
            exact mul_le_mul_of_nonneg_left htm (by positivity)
          _ = _ := by dsimp [t]; ring
      · have hzero : gcdEnergyDensityTerm (r,s) = 0 := by
          unfold gcdEnergyDensityTerm
          exact if_neg hc
        rw [hzero, abs_zero]
        exact mul_nonneg (by norm_num) (gcdEnergyMajorant_nonneg _)
    · have hzero : s = 0 := by omega
      subst s
      simp [gcdEnergyDensityTerm, gcdEnergyMajorant, divisorQuarterWeight]
  · have hzero : r = 0 := by omega
    subst r
    simp [gcdEnergyDensityTerm, gcdEnergyMajorant, divisorQuarterWeight]

theorem gcdEnergyDensityTerm_summable : Summable gcdEnergyDensityTerm :=
  Summable.of_norm_bounded (gcdEnergyMajorant_summable.mul_left 2)
    (fun p => by rw [Real.norm_eq_abs]; exact gcdEnergyDensityTerm_abs_le_majorant p)

/-- The leading coefficient of the energy; the variance coefficient is
one twelfth of this number. -/
noncomputable def gcdEnergyDensity : ℝ := ∑' p : ℕ × ℕ, gcdEnergyDensityTerm p

/-- Explicit square-root weighted bound outside the finite square. -/
theorem gcdEnergyDensityTerm_tail_le (B r s : ℕ) (hr : 0 < r) (hs : 0 < s)
    (hB : B < max r s) :
    Real.sqrt (B : ℝ) * |gcdEnergyDensityTerm (r,s)| ≤
      2*gcdEnergyMajorant (r,s) := by
  by_cases hc : r.Coprime s
  · have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    let m := max (r : ℝ) (s : ℝ)
    let t := (r : ℝ)^(1/4 : ℝ)*(s : ℝ)^(1/4 : ℝ)
    have hm : 0 < m := lt_of_lt_of_le hrR (le_max_left _ _)
    have ht : 0 < t := mul_pos (Real.rpow_pos_of_pos hrR _) (Real.rpow_pos_of_pos hsR _)
    have hBm : (B : ℝ) ≤ m := by
      by_cases h : r ≤ s
      · have hh : B ≤ s := by simpa [max_eq_right h] using hB.le
        have hh' : (B : ℝ) ≤ (s : ℝ) := by exact_mod_cast hh
        exact hh'.trans (le_max_right _ _)
      · have h' : s ≤ r := le_of_not_ge h
        have hh : B ≤ r := by simpa [max_eq_left h'] using hB.le
        have hh' : (B : ℝ) ≤ (r : ℝ) := by exact_mod_cast hh
        exact hh'.trans (le_max_left _ _)
    have htm : Real.sqrt (B : ℝ)*t ≤ m := by
      calc
        _ ≤ Real.sqrt m * Real.sqrt m :=
          mul_le_mul (Real.sqrt_le_sqrt hBm)
            (quarter_product_le_sqrt_max _ _ hrR hsR) ht.le (Real.sqrt_nonneg _)
        _ = _ := Real.mul_self_sqrt hm.le
    let w := 2*((r.divisors.card : ℝ)*(s.divisors.card : ℝ))/((r : ℝ)*(s : ℝ))
    have hw : 0 ≤ w := by dsimp [w]; positivity
    have hstep : Real.sqrt (B : ℝ)/m ≤ 1/t := by
      apply (div_le_div_iff₀ hm ht).2
      simpa using htm
    rw [gcdEnergyMajorant_eq_div r s hr hs]
    calc
      _ ≤ Real.sqrt (B : ℝ) *
        ((2*((r.divisors.card : ℝ)*(s.divisors.card : ℝ))) /
          (((r : ℝ)*(s : ℝ))*m)) :=
        mul_le_mul_of_nonneg_left (gcdEnergyDensityTerm_abs_le r s hr hs hc) (Real.sqrt_nonneg _)
      _ = (Real.sqrt (B : ℝ)/m)*w := by dsimp [w]; ring
      _ ≤ (1/t)*w := mul_le_mul_of_nonneg_right hstep hw
      _ = _ := by dsimp [w,t]; ring
  · have hzero : gcdEnergyDensityTerm (r,s) = 0 := by
      unfold gcdEnergyDensityTerm
      exact if_neg hc
    rw [hzero, abs_zero, mul_zero]
    exact mul_nonneg (by norm_num) (gcdEnergyMajorant_nonneg _)

/-- The infinite leading coefficient is approximated with a quantitative
tail bound, sufficient for the global square-root error. -/
theorem gcdEnergyDensity_sub_partial_sqrt_le (B : ℕ) :
    Real.sqrt (B : ℝ) * |gcdEnergyDensity - gcdEnergyDensityPartial B| ≤
      2*gcdEnergyMajorantTotal := by
  classical
  let I := (Finset.Icc 1 B) ×ˢ (Finset.Icc 1 B)
  have hsplit := gcdEnergyDensityTerm_summable.sum_add_tsum_subtype_compl I
  have hpartial : (∑ p ∈ I, gcdEnergyDensityTerm p) = gcdEnergyDensityPartial B := rfl
  rw [hpartial] at hsplit
  change gcdEnergyDensityPartial B +
      (∑' p : {p // p ∉ I}, gcdEnergyDensityTerm p) = gcdEnergyDensity at hsplit
  have hdiff : gcdEnergyDensity - gcdEnergyDensityPartial B =
      ∑' p : {p // p ∉ I}, gcdEnergyDensityTerm p := by linarith
  rw [hdiff]
  let g : {p // p ∉ I} → ℝ := fun p => 2*gcdEnergyMajorant p
  let f : {p // p ∉ I} → ℝ := fun p => Real.sqrt (B : ℝ)*gcdEnergyDensityTerm p
  have hg : Summable g := (gcdEnergyMajorant_summable.mul_left 2).subtype _
  have hfg (p : {p // p ∉ I}) : ‖f p‖ ≤ g p := by
    dsimp [f,g]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    obtain ⟨⟨r,s⟩,hp⟩ := p
    by_cases hr : 0 < r
    · by_cases hs : 0 < s
      · have hmax : B < max r s := by
          by_contra hn
          have hm : max r s ≤ B := le_of_not_gt hn
          apply hp
          exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
            ⟨hr,(le_max_left _ _).trans hm⟩,Finset.mem_Icc.mpr
            ⟨hs,(le_max_right _ _).trans hm⟩⟩
        exact gcdEnergyDensityTerm_tail_le B r s hr hs hmax
      · have hzero : s = 0 := by omega
        subst s
        simp [gcdEnergyDensityTerm, gcdEnergyMajorant, divisorQuarterWeight]
    · have hzero : r = 0 := by omega
      subst r
      simp [gcdEnergyDensityTerm, gcdEnergyMajorant, divisorQuarterWeight]
  have hf : Summable f := Summable.of_norm_bounded hg hfg
  have hbound := tsum_of_norm_bounded hg.hasSum hfg
  have hsum : (∑' p : {p // p ∉ I}, f p) =
      Real.sqrt (B : ℝ)*(∑' p : {p // p ∉ I}, gcdEnergyDensityTerm p) := by
    dsimp [f]
    rw [tsum_mul_left]
  rw [hsum, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hbound
  apply hbound.trans
  have hsplit' := gcdEnergyMajorant_summable.sum_add_tsum_subtype_compl I
  have hnon : 0 ≤ ∑ p ∈ I, gcdEnergyMajorant p :=
    Finset.sum_nonneg (fun p _ => gcdEnergyMajorant_nonneg p)
  change (∑' p : {p // p ∉ I}, 2*gcdEnergyMajorant p) ≤ 2*gcdEnergyMajorantTotal
  rw [tsum_mul_left]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  change (∑' p : {p // p ∉ I}, gcdEnergyMajorant p) ≤ gcdEnergyMajorantTotal
  change (∑ p ∈ I, gcdEnergyMajorant p) +
    (∑' p : {p // p ∉ I}, gcdEnergyMajorant p) = gcdEnergyMajorantTotal at hsplit'
  linarith


/-- Global square-root asymptotic for the GCD energy with its infinite
leading coefficient; positivity of that coefficient is separate. -/
theorem gcdEnergy_sub_density_sqrt_le (B : ℕ) :
    |moebiusGcdEnergy B - (B : ℝ)*gcdEnergyDensity| ≤
      8 * Real.sqrt (B : ℝ)*gcdEnergyMajorantTotal := by
  have h1 := gcdEnergy_sub_densityPartial_sqrt_le B
  have h2 := gcdEnergyDensity_sub_partial_sqrt_le B
  have h3 : |(B : ℝ)*(gcdEnergyDensityPartial B - gcdEnergyDensity)| ≤
      2*Real.sqrt (B : ℝ)*gcdEnergyMajorantTotal := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (B : ℝ)), abs_sub_comm]
    have h := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (B : ℝ))
    rw [← mul_assoc, Real.mul_self_sqrt (by positivity)] at h
    linarith
  calc
    _ = |(moebiusGcdEnergy B - (B : ℝ)*gcdEnergyDensityPartial B) +
      (B : ℝ)*(gcdEnergyDensityPartial B - gcdEnergyDensity)| := by congr 1 <;> ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

/-! ## Transfer to the actual periodic variance -/

/-- The complete Möbius floor sum is one for every positive cutoff. -/
theorem floorWeightedMoebiusMass_self (B : ℕ) (hB : 0 < B) :
    floorWeightedMoebiusMass B B = 1 := by
  classical
  let I := Finset.Icc 1 B
  rw [floorWeightedMoebiusMass_eq_sum]
  calc
    _ = ∑ d ∈ I, ∑ n ∈ I, if d ∣ n then moebiusReal d else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        positive_multiples_card B d (Finset.mem_Icc.mp hd).1]
      ring
    _ = ∑ n ∈ I, ∑ d ∈ I, if d ∣ n then moebiusReal d else 0 :=
      Finset.sum_comm
    _ = ∑ n ∈ I, ∑ d ∈ n.divisors, moebiusReal d := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [← Finset.sum_filter]
      have hset : I.filter (fun d => d ∣ n) = n.divisors := by
        ext d
        have hn' := Finset.mem_Icc.mp hn
        simp only [I, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨_, hd⟩
          exact ⟨hd, by omega⟩
        · rintro ⟨hd, hn0⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn'.1,
            (Nat.le_of_dvd hn'.1 hd).trans hn'.2⟩, hd⟩
      rw [hset]
    _ = ∑ n ∈ I, if n = 1 then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      exact moebiusReal_sum_divisors n
    _ = 1 := by
      have h1 : (1 : ℕ) ∈ I := Finset.mem_Icc.mpr ⟨le_rfl, hB⟩
      simp [h1]

/-- The harmonic correction is uniformly bounded, without any
analytic cancellation estimate or Riemann hypothesis. -/
theorem varianceHarmonicCorrection_abs_le_two (B : ℕ) :
    |varianceHarmonicCorrection B| ≤ 2 := by
  by_cases hB : 0 < B
  · have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have hBn : 1 ≤ B := hB
    have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBn
    have hh := moebius_floor_rounding_error_le B B
    rw [floorWeightedMoebiusMass_self B hB] at hh
    have hbridge : harmonicMoebiusMass B = varianceHarmonicCorrection B := by
      rw [harmonicMoebiusMass_eq_sum, varianceHarmonicCorrection]
    rw [hbridge] at hh
    have h := abs_le.mp hh
    apply abs_le.mpr
    constructor
    · by_contra hn
      have hn' : varianceHarmonicCorrection B < -2 := lt_of_not_ge hn
      have hm := mul_lt_mul_of_pos_left hn' hBR
      linarith [h.2]
    · by_contra hn
      have hn' : 2 < varianceHarmonicCorrection B := lt_of_not_ge hn
      have hm := mul_lt_mul_of_pos_left hn' hBR
      linarith [h.1]
  · have hz : B = 0 := by omega
    subst B
    simp [varianceHarmonicCorrection]

theorem varianceHarmonicCorrection_sq_le_four (B : ℕ) :
    varianceHarmonicCorrection B ^ 2 ≤ 4 := by
  have hh := varianceHarmonicCorrection_abs_le_two B
  have habs := abs_le.mp hh
  nlinarith [mul_nonneg (show 0 ≤ 2-varianceHarmonicCorrection B by linarith)
    (show 0 ≤ 2+varianceHarmonicCorrection B by linarith)]

/-- The actual periodic variance coefficient, independent of the period. -/
noncomputable def varianceDensity : ℝ := gcdEnergyDensity / 12

/-- Quantitative asymptotic for the actual periodic second moment.
Positivity of the leading coefficient is not yet asserted here. -/
theorem periodicVariance_sub_density_le (B T : ℕ) (hTpos : 0 < T)
    (hT : ∀ d ∈ Finset.Icc 1 B, d ∣ T) :
    |empiricalSecondMoment B T - varianceDensity*(B : ℝ)| ≤
      (8*Real.sqrt (B : ℝ)*gcdEnergyMajorantTotal+4)/12 := by
  have he := gcdEnergy_sub_density_sqrt_le B
  rw [mul_comm (B : ℝ) gcdEnergyDensity] at he
  have hh := variance_error_le_of_gcd_energy_error B T gcdEnergyDensity
    (8*Real.sqrt (B : ℝ)*gcdEnergyMajorantTotal) 4 hTpos hT he
    (varianceHarmonicCorrection_sq_le_four B)
  unfold varianceDensity
  rw [show gcdEnergyDensity / 12 * (B : ℝ) = gcdEnergyDensity * (B : ℝ) / 12 by ring]
  exact hh

/-- A pure square-root error for every positive cutoff, uniformly in
the choice of full common period. -/
theorem periodicVariance_sub_density_sqrt_le (B T : ℕ)
    (hB : 0 < B) (hTpos : 0 < T)
    (hT : ∀ d ∈ Finset.Icc 1 B, d ∣ T) :
    |empiricalSecondMoment B T - varianceDensity*(B : ℝ)| ≤
      ((8*gcdEnergyMajorantTotal+4)/12)*Real.sqrt (B : ℝ) := by
  have hBn : 1 ≤ B := hB
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBn
  have hs : 1 ≤ Real.sqrt (B : ℝ) := by
    simpa using Real.sqrt_le_sqrt hB1
  apply (periodicVariance_sub_density_le B T hTpos hT).trans
  linarith

/-! ## Positive arithmetic weights for the lower bound -/

/-- Real-valued Möbius arithmetic function, used only for the
Dirichlet-convolution proof of the Jordan square identity. -/
noncomputable def realMoebiusAF : ArithmeticFunction ℝ :=
  ⟨moebiusReal, by simp [moebiusReal_eq_int_cast]⟩

noncomputable def realSquareAF : ArithmeticFunction ℝ :=
  ⟨fun n => (n : ℝ)^2, by norm_num⟩

/-- Jordan's second totient, expressed as a Dirichlet convolution. -/
noncomputable def jordanSquareWeight (n : ℕ) : ℝ :=
  (realMoebiusAF * realSquareAF) n

theorem jordanSquareWeight_eq_divisor_sum (n : ℕ) :
    jordanSquareWeight n =
      ∑ d ∈ n.divisors, moebiusReal d * ((n/d : ℕ) : ℝ)^2 := by
  unfold jordanSquareWeight
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun a b => realMoebiusAF a * realSquareAF b)]
  rfl

/-- Divisor sum of Jordan's second totient is the square function. -/
theorem sum_jordanSquareWeight_divisors (n : ℕ) :
    (∑ d ∈ n.divisors, jordanSquareWeight d) = (n : ℝ)^2 := by
  have hm : realMoebiusAF * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = 1 := by
    ext k
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    change (∑ d ∈ k.divisors, moebiusReal d) = _
    rw [moebiusReal_sum_divisors]
    simp [ArithmeticFunction.one_apply]
  have hz : (realMoebiusAF * realSquareAF) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = realSquareAF := by
    rw [mul_assoc, ← ArithmeticFunction.coe_zeta_mul_comm, ← mul_assoc, hm, one_mul]
  have he := congrArg (fun f : ArithmeticFunction ℝ => f n) hz
  rw [ArithmeticFunction.coe_mul_zeta_apply] at he
  exact he

/-- Finite reciprocal-square sum, with an elementary telescoping bound.
The first term at 2 contributes 1/4; the remaining tail is at most 1/2. -/
theorem reciprocalSquare_sum_le_three_quarters (N : ℕ) :
    (∑ d ∈ Finset.Icc 2 N, 1 / (d : ℝ)^2) ≤ 3/4 := by
  have haux (k : ℕ) :
      (∑ d ∈ Finset.Icc 2 (k+2), 1 / (d : ℝ)^2) ≤
        3/4 - 1 / ((k+2 : ℕ) : ℝ) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hset : Finset.Icc 2 (k+1+2) =
          insert (k+1+2) (Finset.Icc 2 (k+2)) := by
        ext d
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : k+1+2 ∉ Finset.Icc 2 (k+2) := by
        simp only [Finset.mem_Icc]
        omega
      change (∑ d ∈ Finset.Icc 2 (k+1+2), 1/(d : ℝ)^2) ≤ _
      rw [hset, Finset.sum_insert hnot]
      have hpos : (0 : ℝ) < ((k+2 : ℕ) : ℝ) := by positivity
      have ht := inv_square_le_telescoping _ hpos
      push_cast at ht ih ⊢
      have heq : (k : ℝ)+1+2 = (k : ℝ)+2+1 := by ring
      rw [heq]
      linarith
  by_cases hN : 2 ≤ N
  · obtain ⟨k,hk⟩ : ∃ k : ℕ, N = k+2 := ⟨N-2, by omega⟩
    rw [hk]
    exact (haux k).trans (sub_le_self _ (by positivity))
  · have hset : Finset.Icc 2 N = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro d hd
      have hh := Finset.mem_Icc.mp hd
      omega
    rw [hset]
    norm_num

/-- The density of squarefree integers is bounded below by 1/4.
This deliberately uses only the first two terms and the proven tail. -/
theorem squarefreeDensity_one_ge_quarter :
    (1/4 : ℝ) ≤ squarefreeDensity 1 := by
  have h1 : moebiusReal 1 = 1 := by simp [moebiusReal_eq_int_cast]
  have h2 : moebiusReal 2 = -1 := by
    rw [moebiusReal_eq_int_cast, ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    norm_num
  have hp : squarefreeDensityPartial 2 1 = 3/4 := by
    have hset : Finset.Icc 1 (2 : ℕ) = {1,2} := by decide
    unfold squarefreeDensityPartial
    rw [hset]
    norm_num [h1,h2]
  have ht := squarefreeDensity_sub_partial_abs_le 1 2 (by decide)
  rw [hp] at ht
  norm_num at ht
  linarith [(abs_le.mp ht).1]

/-! ## Quantitative positivity of the leading coefficient -/

/-- Normalized Jordan weight, obtained by dividing the divisor expansion
by the square of the positive argument. -/
theorem jordanSquareWeight_eq_normalized (n : ℕ) (hn : 0 < n) :
    jordanSquareWeight n = (n : ℝ)^2 *
      ∑ d ∈ n.divisors, moebiusReal d / (d : ℝ)^2 := by
  rw [jordanSquareWeight_eq_divisor_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdpos := Nat.pos_of_mem_divisors hd
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hdpos)
  have he : ((n/d : ℕ) : ℝ)*(d : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
  have hdiv : ((n/d : ℕ) : ℝ) = (n : ℝ)/(d : ℝ) :=
    (eq_div_iff hdR).2 he
  rw [hdiv]
  ring

/-- A uniform elementary lower bound for every positive Jordan weight. -/
theorem jordanSquareWeight_ge_quarter (n : ℕ) (hn : 0 < n) :
    (n : ℝ)^2 / 4 ≤ jordanSquareWeight n := by
  classical
  have h1 : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, ne_of_gt hn⟩
  let I := n.divisors.erase 1
  have hsub : I ⊆ Finset.Icc 2 n := by
    intro d hd
    have hh := Finset.mem_erase.mp hd
    have hpos := Nat.pos_of_mem_divisors hh.2
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hh.2)⟩
  have hrec : (∑ d ∈ I, 1/(d : ℝ)^2) ≤ 3/4 := by
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun d _ _ => by positivity))
    exact reciprocalSquare_sum_le_three_quarters n
  have htail : -(∑ d ∈ I, 1/(d : ℝ)^2) ≤
      ∑ d ∈ I, moebiusReal d/(d : ℝ)^2 := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro d hd
    have hmu := (abs_le.mp (moebiusReal_abs_le_one d)).1
    rw [← neg_div]
    exact div_le_div_of_nonneg_right hmu (sq_nonneg _)
  have hsum : (1/4 : ℝ) ≤ ∑ d ∈ n.divisors, moebiusReal d/(d : ℝ)^2 := by
    have he := Finset.sum_erase_add n.divisors
      (fun d => moebiusReal d/(d : ℝ)^2) h1
    have hm : moebiusReal 1 = 1 := by simp [moebiusReal_eq_int_cast]
    change (∑ d ∈ I, moebiusReal d/(d : ℝ)^2) +
      moebiusReal 1/((1 : ℕ) : ℝ)^2 = _ at he
    rw [hm] at he
    norm_num at he
    linarith
  rw [jordanSquareWeight_eq_normalized n hn]
  have hh := mul_le_mul_of_nonneg_left hsum (sq_nonneg (n : ℝ))
  linarith

/-- The weighted harmonic sum on the multiples of a fixed divisor. -/
noncomputable def jordanEnergyFiber (B d : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 B, if d ∣ a then moebiusReal a/(a : ℝ) else 0

/-- Express the GCD square as a sum over the common divisors in the cutoff. -/
theorem gcd_sq_eq_common_jordan_sum (B a b : ℕ)
    (ha : a ∈ Finset.Icc 1 B) (hb : b ∈ Finset.Icc 1 B) :
    (Nat.gcd a b : ℝ)^2 =
      ∑ d ∈ Finset.Icc 1 B, if d ∣ a ∧ d ∣ b then jordanSquareWeight d else 0 := by
  classical
  rw [← Finset.sum_filter]
  have ha' := Finset.mem_Icc.mp ha
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha'.1
  have he : (Finset.Icc 1 B).filter (fun d => d ∣ a ∧ d ∣ b) =
      (Nat.gcd a b).divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hda, hdb⟩
      exact ⟨Nat.dvd_gcd hda hdb, ne_of_gt hg⟩
    · rintro ⟨hd, _⟩
      have hda := hd.trans (Nat.gcd_dvd_left a b)
      exact ⟨⟨Nat.pos_of_dvd_of_pos hda ha'.1,
        (Nat.le_of_dvd ha'.1 hda).trans ha'.2⟩,
        hda, hd.trans (Nat.gcd_dvd_right a b)⟩
  rw [he, sum_jordanSquareWeight_divisors]

/-- Exact positive-semidefinite Jordan decomposition of the GCD energy. -/
theorem moebiusGcdEnergy_eq_jordan_squares (B : ℕ) :
    moebiusGcdEnergy B =
      ∑ d ∈ Finset.Icc 1 B, jordanSquareWeight d * (jordanEnergyFiber B d)^2 := by
  classical
  let I := Finset.Icc 1 B
  let w := fun a : ℕ => moebiusReal a/(a : ℝ)
  let F := fun a b d : ℕ => w a * w b *
    (if d ∣ a ∧ d ∣ b then jordanSquareWeight d else 0)
  unfold moebiusGcdEnergy
  calc
    _ = ∑ a ∈ I, ∑ b ∈ I, ∑ d ∈ I, F a b d := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      calc
        _ = w a * w b * (Nat.gcd a b : ℝ)^2 := by dsimp [w]; ring
        _ = _ := by
          rw [gcd_sq_eq_common_jordan_sum B a b ha hb, Finset.mul_sum]
    _ = ∑ a ∈ I, ∑ d ∈ I, ∑ b ∈ I, F a b d := by
      apply Finset.sum_congr rfl
      intro a ha
      exact Finset.sum_comm
    _ = ∑ d ∈ I, ∑ a ∈ I, ∑ b ∈ I, F a b d := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      unfold jordanEnergyFiber
      rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      dsimp [F,w]
      by_cases hda : d ∣ a <;> by_cases hdb : d ∣ b <;>
        simp [hda,hdb] <;> ring

/-- In the upper half of the cutoff the only positive multiple is d. -/
theorem jordanEnergyFiber_upper (B d : ℕ) (hd : d ∈ Finset.Icc 1 B)
    (hlarge : B < 2*d) :
    jordanEnergyFiber B d = moebiusReal d/(d : ℝ) := by
  classical
  unfold jordanEnergyFiber
  rw [← Finset.sum_filter]
  have hset : (Finset.Icc 1 B).filter (fun a => d ∣ a) = {d} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨ha, haB⟩, hda⟩
      obtain ⟨k,hk⟩ := hda
      have hdpos := (Finset.mem_Icc.mp hd).1
      have hkpos : 0 < k := by
        by_contra hn
        have hzero : k = 0 := by omega
        simp [hzero] at hk
        omega
      have hk1 : k = 1 := by
        by_contra hn
        have h2 : 2 ≤ k := by omega
        have hh := Nat.mul_le_mul_left d h2
        omega
      simp [hk,hk1]
    · intro heq
      subst a
      exact ⟨Finset.mem_Icc.mp hd, dvd_refl d⟩
  rw [hset, Finset.sum_singleton]

/-- Every squarefree index in the upper half contributes at least 1/4. -/
theorem jordanEnergy_upper_squarefree_ge (B d : ℕ) (hd : d ∈ Finset.Icc 1 B)
    (hlarge : B < 2*d) (hsf : Squarefree d) :
    (1/4 : ℝ) ≤ jordanSquareWeight d * (jordanEnergyFiber B d)^2 := by
  have hdpos := (Finset.mem_Icc.mp hd).1
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hdpos)
  have hm : moebiusReal d ^ 2 = 1 := by
    rw [moebiusReal_eq_int_cast]
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf
  rw [jordanEnergyFiber_upper B d hd hlarge, div_pow, hm]
  calc
    _ = ((d : ℝ)^2/4)*(1/(d : ℝ)^2) := by field_simp [hdR] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (jordanSquareWeight_ge_quarter d hdpos)
      (by positivity)

/-- The upper-half squarefree count supplies a positive linear
contribution to the GCD quadratic form. -/
theorem gcdEnergy_ge_upper_squarefree (N : ℕ) :
    (coprimeSquarefreeCount (2*N) 1 1 - coprimeSquarefreeCount N 1 1)/4 ≤
      moebiusGcdEnergy (2*N) := by
  classical
  let I := Finset.Icc 1 (2*N)
  let J := Finset.Icc 1 N
  let f := fun d : ℕ => coprimeSquarefreeWeight d 1 1
  have hJI : J ⊆ I := by
    intro d hd
    have hh := Finset.mem_Icc.mp hd
    exact Finset.mem_Icc.mpr ⟨hh.1, by omega⟩
  have hsplit : (∑ d ∈ I \ J, f d) + (∑ d ∈ J, f d) = ∑ d ∈ I, f d :=
    Finset.sum_sdiff hJI
  have hcount : coprimeSquarefreeCount (2*N) 1 1 - coprimeSquarefreeCount N 1 1 =
      ∑ d ∈ I \ J, f d := by
    change (∑ d ∈ I, f d) - (∑ d ∈ J, f d) = _
    linarith
  rw [hcount, moebiusGcdEnergy_eq_jordan_squares]
  calc
    _ = ∑ d ∈ I \ J, f d / 4 := by rw [Finset.sum_div]
    _ ≤ ∑ d ∈ I \ J, jordanSquareWeight d * (jordanEnergyFiber (2*N) d)^2 := by
      apply Finset.sum_le_sum
      intro d hd
      have hi := (Finset.mem_sdiff.mp hd).1
      have hj := (Finset.mem_sdiff.mp hd).2
      have hp := Finset.mem_Icc.mp hi
      have hn : N < d := by
        by_contra h
        exact hj (Finset.mem_Icc.mpr ⟨hp.1, le_of_not_gt h⟩)
      change coprimeSquarefreeWeight d 1 1 / 4 ≤ _
      rw [coprimeSquarefreeWeight_eq_indicator]
      by_cases hsf : Squarefree d
      · have hc : d.Coprime 1 ∧ d.Coprime 1 ∧ Squarefree d := by
          exact ⟨Nat.coprime_one_right _, Nat.coprime_one_right _, hsf⟩
        rw [if_pos hc]
        exact jordanEnergy_upper_squarefree_ge (2*N) d hi (by omega) hsf
      · have hc : ¬(d.Coprime 1 ∧ d.Coprime 1 ∧ Squarefree d) :=
          fun h => hsf h.2.2
        rw [if_neg hc, zero_div]
        exact mul_nonneg (le_trans (by positivity) (jordanSquareWeight_ge_quarter d hp.1))
          (sq_nonneg _)
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      intro d hd _
      exact mul_nonneg (le_trans (by positivity)
        (jordanSquareWeight_ge_quarter d (Finset.mem_Icc.mp hd).1)) (sq_nonneg _)

/-- The energy has a positive quadratic lower bound along square cutoffs,
with an error linear in the square-root parameter. -/
theorem gcdEnergy_square_cutoff_lower (n : ℕ) (hn : 0 < n) :
    (n : ℝ)^2/16 - 3*(n : ℝ) ≤ moebiusGcdEnergy (2*n^2) := by
  have hn2 : 0 < n^2 := pow_pos hn _
  have hn2' : 0 < 2*n^2 := by positivity
  have h1 := coprimeSquarefreeCount_sub_density_le (n^2) 1 1 hn2 (by decide) (by decide)
  have h2 := coprimeSquarefreeCount_sub_density_le (2*n^2) 1 1 hn2' (by decide) (by decide)
  have hsqrt : Nat.sqrt (2*n^2) ≤ 2*n := by
    have hh : 2*n^2 ≤ (2*n)^2 := by nlinarith
    simpa only [Nat.sqrt_eq'] using Nat.sqrt_le_sqrt hh
  have hsqrtR : (Nat.sqrt (2*n^2) : ℝ) ≤ 2*(n : ℝ) := by exact_mod_cast hsqrt
  simp only [Nat.mul_one, Nat.sqrt_eq', Nat.divisors_one, Finset.card_singleton,
    Nat.cast_one, mul_one, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at h1 h2
  have hl := gcdEnergy_ge_upper_squarefree (n^2)
  have hd := squarefreeDensity_one_ge_quarter
  have hd' := mul_le_mul_of_nonneg_left hd (sq_nonneg (n : ℝ))
  have he1 := (abs_le.mp h1).2
  have he2 := (abs_le.mp h2).1
  linarith

/-- The leading coefficient of the GCD energy is bounded away from zero.
Only the proven square-root error and the Jordan lower bound are used. -/
theorem gcdEnergyDensity_ge_one_over_32 :
    (1/32 : ℝ) ≤ gcdEnergyDensity := by
  by_contra hnA
  have hgap : 0 < 1/16 - 2*gcdEnergyDensity := by linarith
  let L : ℝ := 3+16*gcdEnergyMajorantTotal
  have hL : 0 ≤ L := by
    dsimp [L]
    linarith [gcdEnergyMajorantTotal_nonneg]
  obtain ⟨n,hn⟩ := exists_nat_gt (L/(1/16-2*gcdEnergyDensity))
  have hnR : 0 < (n : ℝ) :=
    lt_of_le_of_lt (div_nonneg hL hgap.le) hn
  have hnpos : 0 < n := by exact_mod_cast hnR
  have hlt : L < (n : ℝ)*(1/16-2*gcdEnergyDensity) :=
    (div_lt_iff₀ hgap).mp hn
  have hlt' := mul_lt_mul_of_pos_left hlt hnR
  have hlow := gcdEnergy_square_cutoff_lower n hnpos
  have hhi := (abs_le.mp (gcdEnergy_sub_density_sqrt_le (2*n^2))).2
  have hcast : ((2*n^2 : ℕ) : ℝ) = 2*(n : ℝ)^2 := by push_cast; ring
  have hroot : Real.sqrt ((2*n^2 : ℕ) : ℝ) ≤ 2*(n : ℝ) := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · rw [hcast]
      nlinarith [sq_nonneg (n : ℝ)]
  have herr := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hroot (show (0 : ℝ) ≤ 8 by norm_num))
    gcdEnergyMajorantTotal_nonneg
  rw [hcast] at hhi herr
  dsimp [L] at hlt'
  nlinarith only [hlow, hhi, herr, hlt']

/-- Explicit positive lower bound for the actual periodic variance
coefficient. This proves that the linear main term is nonzero. -/
theorem varianceDensity_ge_one_over_384 :
    (1/384 : ℝ) ≤ varianceDensity := by
  unfold varianceDensity
  linarith [gcdEnergyDensity_ge_one_over_32]

theorem varianceDensity_pos : 0 < varianceDensity :=
  lt_of_lt_of_le (by norm_num) varianceDensity_ge_one_over_384

/-- Main quantitative variance theorem, with a positive universal leading
coefficient, an explicit finite error constant, and no RH assumption. -/
theorem periodicVariance_positive_linear_asymptotic :
    ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧
      ∀ B T : ℕ, 0 < B → 0 < T →
        (∀ d ∈ Finset.Icc 1 B, d ∣ T) →
        |empiricalSecondMoment B T - C*(B : ℝ)| ≤ K*Real.sqrt (B : ℝ) := by
  refine ⟨varianceDensity, (8*gcdEnergyMajorantTotal+4)/12,
    varianceDensity_pos, ?_, ?_⟩
  · linarith [gcdEnergyMajorantTotal_nonneg]
  · intro B T hB hTpos hT
    exact periodicVariance_sub_density_sqrt_le B T hB hTpos hT


/-! ## Cutoff membership interface for subsequent Dirichlet-series work -/

/-- The triple cutoff is determined exactly by the largest of the two
reduced moduli. This exposes the finite-set membership condition without
requiring clients to unfold the definition of gcdEnergyTriples. -/
theorem mem_gcdEnergyTriples_iff (B g r s : ℕ) :
    (g, r, s) ∈ gcdEnergyTriples B ↔
      1 ≤ g ∧ 1 ≤ r ∧ 1 ≤ s ∧ r.Coprime s ∧ g * max r s ≤ B := by
  simp only [gcdEnergyTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hg, _⟩, ⟨hr, _⟩, ⟨hs, _⟩⟩, hc, hgr, hgs⟩
    refine ⟨hg, hr, hs, hc, ?_⟩
    by_cases h : r ≤ s
    · simpa only [max_eq_right h] using hgs
    · simpa only [max_eq_left (le_of_not_ge h)] using hgr
  · rintro ⟨hg, hr, hs, hc, hm⟩
    have hgr : g * r ≤ B := (Nat.mul_le_mul_left g (le_max_left r s)).trans hm
    have hgs : g * s ≤ B := (Nat.mul_le_mul_left g (le_max_right r s)).trans hm
    have hgB : g ≤ B := by
      calc
        g = g * 1 := (Nat.mul_one g).symm
        _ ≤ g * r := Nat.mul_le_mul_left g hr
        _ ≤ B := hgr
    have hrB : r ≤ B := by
      calc
        r = 1 * r := (Nat.one_mul r).symm
        _ ≤ g * r := Nat.mul_le_mul_right r hg
        _ ≤ B := hgr
    have hsB : s ≤ B := by
      calc
        s = 1 * s := (Nat.one_mul s).symm
        _ ≤ g * s := Nat.mul_le_mul_right s hg
        _ ≤ B := hgs
    exact ⟨⟨⟨hg, hgB⟩, ⟨hr, hrB⟩, ⟨hs, hsB⟩⟩, hc, hgr, hgs⟩

end TruncatedSieveFlux
