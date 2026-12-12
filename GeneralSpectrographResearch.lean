module

public import SpectrographResearch
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Algebra.GCDMonoid.Finset
import all SpectrographResearch
import all VarianceResearch

public section

namespace TruncatedSieveFlux

/-! M008: complete-period covariance with an arbitrary reference.
The nonvanishing of the reference weight at every even index is a
separate arithmetic obligation. -/

/-- The covariance of two centered rounding signals on a finite period. -/
noncomputable def empiricalGeneralCovariance (B R T : ℕ) : ℝ :=
  (∑ m ∈ Finset.range T,
    (roundingError m B - empiricalErrorMean B T) *
    (roundingError m R - empiricalErrorMean R T)) / (T : ℝ)

theorem empiricalGeneralCovariance_eq_pairwise_sum (B R T : ℕ) :
    empiricalGeneralCovariance B R T =
      (∑ m ∈ Finset.range T,
        ∑ a ∈ Finset.Icc 1 B,
        ∑ b ∈ Finset.Icc 1 R,
          (moebiusReal a * centeredModularFraction m a T) *
          (moebiusReal b * centeredModularFraction m b T)) / (T : ℝ) := by
  unfold empiricalGeneralCovariance
  apply congrArg (fun y : ℝ => y / (T : ℝ))
  apply Finset.sum_congr rfl
  intro m hm
  rw [centered_roundingError_eq_modular_sum, centered_roundingError_eq_modular_sum]
  exact Finset.sum_mul_sum (Finset.Icc 1 B) (Finset.Icc 1 R)
    (fun d => moebiusReal d * centeredModularFraction m d T)
    (fun d => moebiusReal d * centeredModularFraction m d T)

theorem empiricalGeneralCovariance_eq_covariance_sum (B R T : ℕ) :
    empiricalGeneralCovariance B R T =
      ∑ a ∈ Finset.Icc 1 B,
      ∑ b ∈ Finset.Icc 1 R,
        (moebiusReal a * moebiusReal b) *
          empiricalModularCovariance a b T := by
  classical
  rw [empiricalGeneralCovariance_eq_pairwise_sum]
  calc
    (∑ m ∈ Finset.range T,
        ∑ a ∈ Finset.Icc 1 B,
        ∑ b ∈ Finset.Icc 1 R,
          (moebiusReal a * centeredModularFraction m a T) *
            (moebiusReal b * centeredModularFraction m b T)) / (T : ℝ) =
      (∑ a ∈ Finset.Icc 1 B,
        ∑ b ∈ Finset.Icc 1 R,
        ∑ m ∈ Finset.range T,
          (moebiusReal a * centeredModularFraction m a T) *
            (moebiusReal b * centeredModularFraction m b T)) / (T : ℝ) := by
        apply congrArg (fun z : ℝ => z / (T : ℝ))
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_comm]
    _ = ∑ a ∈ Finset.Icc 1 B,
        ∑ b ∈ Finset.Icc 1 R,
        (moebiusReal a * moebiusReal b) *
          empiricalModularCovariance a b T := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro b hb
        unfold empiricalModularCovariance
        calc
          (∑ m ∈ Finset.range T,
              (moebiusReal a * centeredModularFraction m a T) *
                (moebiusReal b * centeredModularFraction m b T)) / (T : ℝ) =
            ((moebiusReal a * moebiusReal b) *
              ∑ m ∈ Finset.range T,
                centeredModularFraction m a T *
                  centeredModularFraction m b T) / (T : ℝ) := by
                congr 1
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro m hm
                ring
          _ = (moebiusReal a * moebiusReal b) *
                ((∑ m ∈ Finset.range T,
                  centeredModularFraction m a T *
                    centeredModularFraction m b T) / (T : ℝ)) := by ring

/-- Rectangular version of the established GCD quadratic form. -/
theorem empiricalGeneralCovariance_eq_gcd_sum (B R T : ℕ)
    (hTpos : 0 < T)
    (hB : ∀ d ∈ Finset.Icc 1 B, d ∣ T)
    (hR : ∀ d ∈ Finset.Icc 1 R, d ∣ T) :
    empiricalGeneralCovariance B R T =
      ∑ a ∈ Finset.Icc 1 B, ∑ b ∈ Finset.Icc 1 R,
        (moebiusReal a * moebiusReal b) *
          (((Nat.gcd a b : ℝ)^2 - 1) / (12 * (a : ℝ) * (b : ℝ))) := by
  rw [empiricalGeneralCovariance_eq_covariance_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [empiricalModularCovariance_gcd_general
    a b T (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1
      hTpos (hB a ha) (hR b hb)]

/-- Canonical covariance, using a factorial common period. -/
noncomputable def generalCovariance (B R : ℕ) : ℝ :=
  empiricalGeneralCovariance B R (max B R).factorial

theorem generalCovariance_eq_gcd_sum (B R : ℕ) :
    generalCovariance B R =
      ∑ a ∈ Finset.Icc 1 B, ∑ b ∈ Finset.Icc 1 R,
        (moebiusReal a * moebiusReal b) *
          (((Nat.gcd a b : ℝ)^2 - 1) / (12 * (a : ℝ) * (b : ℝ))) := by
  apply empiricalGeneralCovariance_eq_gcd_sum B R _ (Nat.factorial_pos _)
  · intro d hd
    exact Nat.dvd_factorial (Finset.mem_Icc.mp hd).1
      ((Finset.mem_Icc.mp hd).2.trans (le_max_left B R))
  · intro d hd
    exact Nat.dvd_factorial (Finset.mem_Icc.mp hd).1
      ((Finset.mem_Icc.mp hd).2.trans (le_max_right B R))

theorem generalCovariance_eq_common_period (B R T : ℕ) (hTpos : 0 < T)
    (hB : ∀ d ∈ Finset.Icc 1 B, d ∣ T)
    (hR : ∀ d ∈ Finset.Icc 1 R, d ∣ T) :
    generalCovariance B R = empiricalGeneralCovariance B R T := by
  rw [generalCovariance_eq_gcd_sum,
    empiricalGeneralCovariance_eq_gcd_sum B R T hTpos hB hR]

theorem empiricalGeneralCovariance_diagonal (B T : ℕ) :
    empiricalGeneralCovariance B B T = empiricalSecondMoment B T := by
  simp only [empiricalGeneralCovariance, empiricalSecondMoment, pow_two]

theorem generalCovariance_two (B : ℕ) :
    generalCovariance B 2 = fixedCutoffCovariance B := by
  unfold generalCovariance fixedCutoffCovariance
    empiricalGeneralCovariance empiricalFixedCutoffCovariance <;> rfl

/-- The arithmetic weight of the reference column at index n. -/
noncomputable def generalReferenceWeight (n R : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 R,
    moebiusReal d * (((Nat.gcd n d : ℝ)^2 - 1) / (d : ℝ))

theorem generalCovariance_succ_sub (B R : ℕ) :
    generalCovariance (B+1) R - generalCovariance B R =
      ∑ b ∈ Finset.Icc 1 R,
        (moebiusReal (B+1) * moebiusReal b) *
          (((Nat.gcd (B+1) b : ℝ)^2 - 1) /
            (12 * ((B+1 : ℕ) : ℝ) * (b : ℝ))) := by
  have hset : Finset.Icc 1 (B+1) = insert (B+1) (Finset.Icc 1 B) := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : B+1 ∉ Finset.Icc 1 B := by simp
  rw [generalCovariance_eq_gcd_sum, generalCovariance_eq_gcd_sum, hset,
    Finset.sum_insert hnot, add_sub_cancel_right]

/-- The exact scaled increment identity in M008, §2.2.1. -/
theorem generalCovariance_increment_weight (n R : ℕ) (hn : 0 < n) :
    12 * (n : ℝ) * (generalCovariance n R - generalCovariance (n-1) R) =
      moebiusReal n * generalReferenceWeight n R := by
  have hsucc : n-1+1 = n := by omega
  have h := generalCovariance_succ_sub (n-1) R
  rw [hsucc] at h
  rw [h, generalReferenceWeight]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hd0 : (d : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Finset.mem_Icc.mp hd).1)
  field_simp [hn0, hd0]

/-- Decode the even increment using the known reference weight. -/
noncomputable def generalSpectrographCoefficient (k R : ℕ) : ℝ :=
  -(24 * (k : ℝ) * (generalCovariance (2*k) R -
    generalCovariance (2*k-1) R)) / generalReferenceWeight (2*k) R

/-- Conditional recovery, separating the arithmetic nonvanishing obligation. -/
theorem generalSpectrographCoefficient_eq_neg_moebius (k R : ℕ)
    (hk : 0 < k) (hw : generalReferenceWeight (2*k) R ≠ 0) :
    generalSpectrographCoefficient k R = -moebiusReal (2*k) := by
  have h := generalCovariance_increment_weight (2*k) R (by omega)
  push_cast at h
  unfold generalSpectrographCoefficient
  apply (div_eq_iff hw).2
  linear_combination -h

/-- If each chosen reference has nonzero weight, even changing the
reference at every index recovers precisely the M007 coefficients. -/
theorem generalSpectrographCoefficient_eq_fixed (k R : ℕ)
    (hk : 0 < k) (hw : generalReferenceWeight (2*k) R ≠ 0) :
    generalSpectrographCoefficient k R = spectrographCoefficient k := by
  rw [generalSpectrographCoefficient_eq_neg_moebius k R hk hw,
    spectrographCoefficient_eq_neg_moebius k hk]


/-! ## Nonvanishing for the first four admissible references -/

theorem generalReferenceWeight_succ (n R : ℕ) :
    generalReferenceWeight n (R+1) =
      moebiusReal (R+1) * (((Nat.gcd n (R+1) : ℝ)^2 - 1) / ((R+1 : ℕ) : ℝ)) +
        generalReferenceWeight n R := by
  have hset : Finset.Icc 1 (R+1) = insert (R+1) (Finset.Icc 1 R) := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : R+1 ∉ Finset.Icc 1 R := by simp
  rw [generalReferenceWeight, hset, Finset.sum_insert hnot] <;> rfl

theorem generalReferenceWeight_two (k : ℕ) :
    generalReferenceWeight (2*k) 2 = -(3/2 : ℝ) := by
  have hset : Finset.Icc 1 (2 : ℕ) = {1, 2} := by decide
  have hgcd : Nat.gcd (2*k) 2 = 2 := Nat.gcd_eq_right (dvd_mul_right 2 k)
  have hmu : moebiusReal 2 = -1 := by
    rw [moebiusReal_eq_int_cast, ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    norm_num
  rw [generalReferenceWeight, hset]
  norm_num [hgcd, hmu]

/-- A nonpositive Möbius coefficient cannot increase a reference weight. -/
theorem generalReferenceWeight_succ_le (n R : ℕ) (hn : 0 < n)
    (hmu : moebiusReal (R+1) ≤ 0) :
    generalReferenceWeight n (R+1) ≤ generalReferenceWeight n R := by
  have hg : 1 ≤ Nat.gcd n (R+1) :=
    Nat.gcd_pos_of_pos_left (R+1) hn
  have hgR : (1 : ℝ) ≤ (Nat.gcd n (R+1) : ℝ) := by exact_mod_cast hg
  have hnum : 0 ≤ (Nat.gcd n (R+1) : ℝ)^2 - 1 := by nlinarith
  have hterm : moebiusReal (R+1) *
      (((Nat.gcd n (R+1) : ℝ)^2 - 1) / ((R+1 : ℕ) : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hmu (div_nonneg hnum (by positivity))
  rw [generalReferenceWeight_succ]
  linarith

theorem generalReferenceWeight_le_small (k R : ℕ) (hk : 0 < k)
    (hlo : 2 ≤ R) (hhi : R ≤ 5) :
    generalReferenceWeight (2*k) R ≤ -(3/2 : ℝ) := by
  have hn : 0 < 2*k := by omega
  have h3 : moebiusReal 3 ≤ 0 := by
    rw [moebiusReal_eq_int_cast,
      ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 3)]
    norm_num
  have h4 : moebiusReal 4 ≤ 0 := by
    have hn4 : ¬ Squarefree (4 : ℕ) := by
      intro hs
      have hc : Nat.Coprime 2 2 :=
        Nat.coprime_of_squarefree_mul (show Squarefree (2*2 : ℕ) from hs)
      exact (by decide : ¬ Nat.Coprime 2 2) hc
    rw [moebiusReal_eq_int_cast, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn4]
    norm_num
  have h5 : moebiusReal 5 ≤ 0 := by
    rw [moebiusReal_eq_int_cast,
      ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 5)]
    norm_num
  have h32 : generalReferenceWeight (2*k) 3 ≤ generalReferenceWeight (2*k) 2 :=
    generalReferenceWeight_succ_le (2*k) 2 hn h3
  have h43 : generalReferenceWeight (2*k) 4 ≤ generalReferenceWeight (2*k) 3 :=
    generalReferenceWeight_succ_le (2*k) 3 hn h4
  have h54 : generalReferenceWeight (2*k) 5 ≤ generalReferenceWeight (2*k) 4 :=
    generalReferenceWeight_succ_le (2*k) 4 hn h5
  have h2 := generalReferenceWeight_two k
  interval_cases R <;> linarith

theorem generalReferenceWeight_ne_zero_small (k R : ℕ) (hk : 0 < k)
    (hlo : 2 ≤ R) (hhi : R ≤ 5) :
    generalReferenceWeight (2*k) R ≠ 0 := by
  have h := generalReferenceWeight_le_small k R hk hlo hhi
  intro hz
  rw [hz] at h
  norm_num at h

theorem generalSpectrographCoefficient_eq_fixed_small (k R : ℕ)
    (hk : 0 < k) (hlo : 2 ≤ R) (hhi : R ≤ 5) :
    generalSpectrographCoefficient k R = spectrographCoefficient k :=
  generalSpectrographCoefficient_eq_fixed k R hk
    (generalReferenceWeight_ne_zero_small k R hk hlo hhi)


/-! ## Nonvanishing through reference nine -/

private theorem general_gcd_prime (n p : ℕ) (hp : Nat.Prime p) :
    Nat.gcd n p = if p ∣ n then p else 1 := by
  by_cases h : p ∣ n
  · rw [if_pos h]
    exact Nat.gcd_eq_right h
  · rw [if_neg h]
    exact (hp.coprime_iff_not_dvd.mpr h).symm.gcd_eq_one

private theorem general_moebius_prime (p : ℕ) (hp : Nat.Prime p) :
    moebiusReal p = -1 := by
  rw [moebiusReal_eq_int_cast, ArithmeticFunction.moebius_apply_prime hp]
  norm_num

private theorem general_moebius_non_squarefree (n : ℕ) (h : ¬ Squarefree n) :
    moebiusReal n = 0 := by
  rw [moebiusReal_eq_int_cast, ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
  norm_num

private theorem general_moebius_six : moebiusReal 6 = 1 := by
  have hm := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    (by decide : Nat.Coprime 2 3)
  have he : moebiusReal (2*3) = moebiusReal 2 * moebiusReal 3 := by
    simp only [moebiusReal_eq_int_cast]
    exact_mod_cast hm
  rw [show (6 : ℕ) = 2*3 by decide, he,
    general_moebius_prime 2 Nat.prime_two,
    general_moebius_prime 3 (by decide)]
  norm_num

/-- An exact decomposition valid for references six through nine. -/
theorem generalReferenceWeight_middle_formula (k R : ℕ)
    (hlo : 6 ≤ R) (hhi : R ≤ 9) :
    generalReferenceWeight (2*k) R =
      (if 3 ∣ k then (5/3 : ℝ) else -1) -
      (if 5 ∣ 2*k then (24/5 : ℝ) else 0) -
      (if 7 ≤ R ∧ 7 ∣ 2*k then (48/7 : ℝ) else 0) := by
  have hmu3 := general_moebius_prime 3 (by decide)
  have hmu5 := general_moebius_prime 5 (by decide)
  have hmu7 := general_moebius_prime 7 (by decide)
  have hmu4 : moebiusReal 4 = 0 := by
    apply general_moebius_non_squarefree
    intro hs
    have hc : Nat.Coprime 2 2 :=
      Nat.coprime_of_squarefree_mul (show Squarefree (2*2 : ℕ) from hs)
    exact (by decide : ¬ Nat.Coprime 2 2) hc
  have hmu8 : moebiusReal 8 = 0 := by
    apply general_moebius_non_squarefree
    intro hs
    have hc : Nat.Coprime 2 4 :=
      Nat.coprime_of_squarefree_mul (show Squarefree (2*4 : ℕ) from hs)
    exact (by decide : ¬ Nat.Coprime 2 4) hc
  have hmu9 : moebiusReal 9 = 0 := by
    apply general_moebius_non_squarefree
    intro hs
    have hc : Nat.Coprime 3 3 :=
      Nat.coprime_of_squarefree_mul (show Squarefree (3*3 : ℕ) from hs)
    exact (by decide : ¬ Nat.Coprime 3 3) hc
  have hd3 : 3 ∣ 2*k ↔ 3 ∣ k := by
    constructor
    · intro h
      rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h with h | h
      · exact False.elim ((by decide : ¬ 3 ∣ (2 : ℕ)) h)
      · exact h
    · intro h
      exact dvd_mul_of_dvd_right h 2
  have hg3 : Nat.gcd (2*k) 3 = if 3 ∣ k then 3 else 1 := by
    rw [general_gcd_prime (2*k) 3 (by decide)]
    simp only [hd3]
  have hg5 := general_gcd_prime (2*k) 5 (by decide)
  have hg7 := general_gcd_prime (2*k) 7 (by decide)
  have hg6 : Nat.gcd (2*k) 6 = 2 * (if 3 ∣ k then 3 else 1) := by
    rw [show (6 : ℕ) = 2*3 by decide, Nat.gcd_mul_left,
      general_gcd_prime k 3 (by decide)]
  have hw3 := generalReferenceWeight_succ (2*k) 2
  have hw4 := generalReferenceWeight_succ (2*k) 3
  have hw5 := generalReferenceWeight_succ (2*k) 4
  have hw6 := generalReferenceWeight_succ (2*k) 5
  have hw7 := generalReferenceWeight_succ (2*k) 6
  have hw8 := generalReferenceWeight_succ (2*k) 7
  have hw9 := generalReferenceWeight_succ (2*k) 8
  norm_num only [Nat.reduceAdd] at hw3 hw4 hw5 hw6 hw7 hw8 hw9
  interval_cases R <;>
    simp only [hw9, hw8, hw7, hw6, hw5, hw4, hw3,
      generalReferenceWeight_two, hmu3, hmu4, hmu5, general_moebius_six,
      hmu7, hmu8, hmu9, zero_mul, zero_add, hg3, hg5, hg6, hg7] <;>
    by_cases h3 : 3 ∣ k <;> by_cases h5 : 5 ∣ 2*k <;>
    by_cases h7 : 7 ∣ 2*k <;> norm_num [h3, h5, h7]

theorem generalReferenceWeight_ne_zero_middle (k R : ℕ)
    (hlo : 6 ≤ R) (hhi : R ≤ 9) :
    generalReferenceWeight (2*k) R ≠ 0 := by
  rw [generalReferenceWeight_middle_formula k R hlo hhi]
  split_ifs <;> norm_num

/-- All admissible references up to nine recover the M007 coefficient. -/
theorem generalSpectrographCoefficient_eq_fixed_through_nine (k R : ℕ)
    (hk : 0 < k) (hlo : 2 ≤ R) (hhi : R ≤ 9) :
    generalSpectrographCoefficient k R = spectrographCoefficient k := by
  apply generalSpectrographCoefficient_eq_fixed k R hk
  by_cases h : R ≤ 5
  · exact generalReferenceWeight_ne_zero_small k R hk hlo h
  · exact generalReferenceWeight_ne_zero_middle k R (by omega) hhi


/-! ## Prime isolation for arbitrary large reference cutoffs -/

/-- The prime used for the denominator isolation argument. The extra
condition excludes the exceptional residue 25 modulo 5. -/
theorem generalReferenceWeight_exists_isolating_prime (R : ℕ) (hR : 10 ≤ R) :
    ∃ q : ℕ, Nat.Prime q ∧ 5 ≤ q ∧ 2*q ≤ R ∧ R < 4*q ∧
      (7 ≤ q ∨ R < 3*q) := by
  by_cases h : R < 14
  · exact ⟨5, by decide, by decide, by omega, by omega, Or.inr (by omega)⟩
  by_cases h' : R < 20
  · exact ⟨7, by decide, by decide, by omega, by omega, Or.inl (by decide)⟩
  have hn : R / 4 ≠ 0 := by omega
  obtain ⟨q, hq, hqlo, hqhi⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (R/4) hn
  have hq6 : q ≠ 6 := by
    intro he
    subst q
    exact (by decide : ¬ Nat.Prime 6) hq
  have hq7 : 7 ≤ q := by omega
  exact ⟨q, hq, by omega, by omega, by omega, Or.inl hq7⟩

/-- Only the first three positive multiples of the isolating prime can
occur in the reference sum. -/
theorem generalReferenceWeight_isolating_multiples (q R d : ℕ)
    (hq : 0 < q) (hR : R < 4*q) (hd : d ∈ Finset.Icc 1 R)
    (hdiv : q ∣ d) :
    d = q ∨ d = 2*q ∨ d = 3*q := by
  obtain ⟨j, hj⟩ := hdiv
  have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
  have hdle : d ≤ R := (Finset.mem_Icc.mp hd).2
  have hjpos : 0 < j := by
    by_contra h
    have hz : j = 0 := by omega
    simp [hz] at hj
    omega
  have hjlt : j < 4 := by
    by_contra h
    have hjge : 4 ≤ j := by omega
    have hm : q * 4 ≤ q * j := Nat.mul_le_mul_left q hjge
    rw [← hj] at hm
    omega
  interval_cases j <;> simp_all [Nat.mul_comm]


/-! ## Denominator isolation -/

/-- The integer numerator of one summand in the reference weight. -/
def generalReferenceNumerator (n d : ℕ) : ℤ :=
  ArithmeticFunction.moebius d * ((Nat.gcd n d : ℤ)^2 - 1)

theorem generalReferenceWeight_eq_integer_numerators (n R : ℕ) :
    generalReferenceWeight n R =
      ∑ d ∈ Finset.Icc 1 R, (generalReferenceNumerator n d : ℝ) / (d : ℝ) := by
  unfold generalReferenceWeight
  apply Finset.sum_congr rfl
  intro d hd
  rw [moebiusReal_eq_int_cast]
  simp only [generalReferenceNumerator, Int.cast_mul, Int.cast_sub,
    Int.cast_pow, Int.cast_natCast, Int.cast_one]
  ring

/-- Sums of fractions with positive denominators not divisible by a
prime can be written with a common denominator still not divisible by that prime. -/
theorem generalReferenceWeight_prime_free_denominator
    (q : ℕ) (hq : Nat.Prime q) (s : Finset ℕ) (f : ℕ → ℤ) :
    (∀ d ∈ s, 0 < d ∧ ¬ q ∣ d) →
      ∃ A : ℤ, ∃ B : ℕ, 0 < B ∧ ¬ q ∣ B ∧
        (∑ d ∈ s, (f d : ℝ) / (d : ℝ)) = (A : ℝ) / (B : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro _
      exact ⟨0, 1, by decide, hq.not_dvd_one, by simp⟩
  | @insert d s hd ih =>
      intro hs
      obtain ⟨hdpos, hqd⟩ := hs d (Finset.mem_insert_self d s)
      obtain ⟨A, B, hB, hqB, hEq⟩ :=
        ih (fun e he => hs e (Finset.mem_insert_of_mem he))
      refine ⟨f d * (B : ℤ) + A * (d : ℤ), d*B,
        Nat.mul_pos hdpos hB, ?_, ?_⟩
      · intro h
        exact (hq.dvd_mul.mp h).elim hqd hqB
      · have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hdpos)
        have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hB)
        rw [Finset.sum_insert hd, hEq]
        push_cast
        field_simp [hd0, hB0] <;> ring

/-- Exact identification of the part of the cutoff divisible by q. -/
theorem generalReferenceWeight_prime_filter (q R : ℕ) (hq : 0 < q)
    (hlo : 2*q ≤ R) (hhi : R < 4*q) :
    (Finset.Icc 1 R).filter (fun d => q ∣ d) =
      if 3*q ≤ R then {q, 2*q, 3*q} else {q, 2*q} := by
  classical
  ext d
  by_cases h : 3*q ≤ R
  · rw [if_pos h]
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hd, hdiv⟩
      exact generalReferenceWeight_isolating_multiples q R d hq hhi hd hdiv
    · rintro (rfl | rfl | rfl)
      all_goals
        exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          by first | exact dvd_rfl | exact dvd_mul_left q _⟩
  · rw [if_neg h]
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hd, hdiv⟩
      rcases generalReferenceWeight_isolating_multiples q R d hq hhi hd hdiv with
        he | he | he
      · exact Or.inl he
      · exact Or.inr he
      · have hdle := (Finset.mem_Icc.mp hd).2
        omega
    · rintro (rfl | rfl)
      all_goals
        exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          by first | exact dvd_rfl | exact dvd_mul_left q _⟩

/-- Integer residue contributed by the at most three isolated terms,
after scaling the sum by 6q. -/
def generalReferenceIsolatedNumerator (n q R : ℕ) : ℤ :=
  6 * generalReferenceNumerator n q +
    3 * generalReferenceNumerator n (2*q) +
    if 3*q ≤ R then 2 * generalReferenceNumerator n (3*q) else 0

/-- Separate the isolated integer numerator from the part whose
denominator is not divisible by q. -/
theorem generalReferenceWeight_scaled_split (n q R : ℕ) (hq : Nat.Prime q)
    (hlo : 2*q ≤ R) (hhi : R < 4*q) :
    ∃ A : ℤ, ∃ B : ℕ, 0 < B ∧ ¬ q ∣ B ∧
      6 * (q : ℝ) * generalReferenceWeight n R =
        6 * (q : ℝ) * ((A : ℝ) / (B : ℝ)) +
          (generalReferenceIsolatedNumerator n q R : ℝ) := by
  classical
  let f : ℕ → ℝ := fun d => (generalReferenceNumerator n d : ℝ) / (d : ℝ)
  let s := (Finset.Icc 1 R).filter (fun d => ¬ q ∣ d)
  obtain ⟨A, B, hB, hqB, hAB⟩ :=
    generalReferenceWeight_prime_free_denominator q hq s
      (generalReferenceNumerator n) (by
        intro d hd
        have h := Finset.mem_filter.mp hd
        exact ⟨(Finset.mem_Icc.mp h.1).1, h.2⟩)
  have hAB' : (∑ d ∈ s, f d) = (A : ℝ) / (B : ℝ) := hAB
  have hsplit :
      generalReferenceWeight n R =
        (∑ d ∈ (Finset.Icc 1 R).filter (fun d => q ∣ d), f d) +
          ∑ d ∈ s, f d := by
    rw [generalReferenceWeight_eq_integer_numerators]
    exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 R)
      (fun d : ℕ => q ∣ d) f).symm
  have hqpos : 0 < q := hq.pos
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hqpos)
  have h12 : q ∉ ({2*q} : Finset ℕ) := by simp; omega
  have h23 : 2*q ∉ ({3*q} : Finset ℕ) := by simp; omega
  have h123 : q ∉ ({2*q, 3*q} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  refine ⟨A, B, hB, hqB, ?_⟩
  rw [hsplit, hAB', generalReferenceWeight_prime_filter q R hqpos hlo hhi]
  unfold generalReferenceIsolatedNumerator
  by_cases h : 3*q ≤ R
  · rw [if_pos h, if_pos h, Finset.sum_insert h123,
      Finset.sum_insert h23, Finset.sum_singleton]
    dsimp [f]
    push_cast
    field_simp [hq0] <;> ring
  · rw [if_neg h, if_neg h, Finset.sum_insert h12, Finset.sum_singleton]
    dsimp [f]
    push_cast
    field_simp [hq0] <;> ring


/-! ## Noncancellation in the prime residue field -/

private theorem general_gcd_remove_prime (n a q : ℕ) (hq : Nat.Prime q)
    (hn : ¬ q ∣ n) : Nat.gcd n (a*q) = Nat.gcd n a := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left n (a*q))
    have hc : Nat.Coprime (Nat.gcd n (a*q)) q :=
      ((hq.coprime_iff_not_dvd.mpr hn).symm).of_dvd_left
        (Nat.gcd_dvd_left n (a*q))
    exact hc.dvd_of_dvd_mul_right (Nat.gcd_dvd_right n (a*q))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left n a)
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right n a) q)

private theorem general_moebius_prime_pair (a q : ℕ)
    (ha : Nat.Prime a) (hq : Nat.Prime q) (hne : a ≠ q) :
    ArithmeticFunction.moebius (a*q) = 1 := by
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      ((Nat.coprime_primes ha hq).mpr hne),
    ArithmeticFunction.moebius_apply_prime ha,
    ArithmeticFunction.moebius_apply_prime hq]
  norm_num

/-- The isolated integer numerator has a nonzero residue at the prime
chosen by the selection lemma, for every even index. -/
theorem generalReferenceIsolatedNumerator_ne_zero_zmod (k q R : ℕ)
    (hq : Nat.Prime q) (hq5 : 5 ≤ q) (hex : 7 ≤ q ∨ R < 3*q) :
    (generalReferenceIsolatedNumerator (2*k) q R : ZMod q) ≠ 0 := by
  letI : Fact (Nat.Prime q) := ⟨hq⟩
  have hm1 := ArithmeticFunction.moebius_apply_prime hq
  have hm2 := general_moebius_prime_pair 2 q Nat.prime_two hq (by omega)
  have hm3 := general_moebius_prime_pair 3 q (by decide) hq (by omega)
  have h3z : (3 : ZMod q) ≠ 0 := by
    intro hz
    have hd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using hz)
    have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  have h9z : (9 : ZMod q) ≠ 0 := by
    have h := mul_ne_zero h3z h3z
    norm_num at h ⊢
    exact h
  have h25z (h7 : 7 ≤ q) : (25 : ZMod q) ≠ 0 := by
    have h5z : (5 : ZMod q) ≠ 0 := by
      intro hz
      have hd : q ∣ 5 := (ZMod.natCast_eq_zero_iff 5 q).mp (by simpa using hz)
      have := Nat.le_of_dvd (by decide : 0 < 5) hd
      omega
    have h := mul_ne_zero h5z h5z
    norm_num at h ⊢
    exact h
  by_cases hn : q ∣ 2*k
  · have hg1 : (Nat.gcd (2*k) q : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_gcd hn dvd_rfl)
    have hg2 : (Nat.gcd (2*k) (2*q) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_gcd hn (dvd_mul_left q 2))
    have hg3 : (Nat.gcd (2*k) (3*q) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_gcd hn (dvd_mul_left q 3))
    by_cases hR : 3*q ≤ R
    · simp only [generalReferenceIsolatedNumerator, if_pos hR,
        generalReferenceNumerator, hm1, hm2, hm3]
      push_cast
      rw [hg1, hg2, hg3]
      norm_num
    · simp only [generalReferenceIsolatedNumerator, if_neg hR,
        generalReferenceNumerator, hm1, hm2]
      push_cast
      rw [hg1, hg2]
      norm_num <;> exact h3z
  · have hg1 : Nat.gcd (2*k) q = 1 := by
      rw [general_gcd_prime (2*k) q hq, if_neg hn]
    have hg2 : Nat.gcd (2*k) (2*q) = 2 := by
      rw [general_gcd_remove_prime (2*k) 2 q hq hn]
      exact Nat.gcd_eq_right (dvd_mul_right 2 k)
    have hg3 : Nat.gcd (2*k) (3*q) = if 3 ∣ 2*k then 3 else 1 := by
      rw [general_gcd_remove_prime (2*k) 3 q hq hn,
        general_gcd_prime (2*k) 3 (by decide)]
    by_cases hR : 3*q ≤ R
    · have h7 : 7 ≤ q := hex.resolve_right (by omega)
      by_cases h3 : 3 ∣ 2*k
      · simp only [generalReferenceIsolatedNumerator, if_pos hR,
          generalReferenceNumerator, hm1, hm2, hm3, hg1, hg2, hg3, if_pos h3]
        push_cast
        norm_num <;> exact h25z h7
      · simp only [generalReferenceIsolatedNumerator, if_pos hR,
          generalReferenceNumerator, hm1, hm2, hm3, hg1, hg2, hg3, if_neg h3]
        push_cast
        norm_num <;> exact h9z
    · simp only [generalReferenceIsolatedNumerator, if_neg hR,
        generalReferenceNumerator, hm1, hm2, hg1, hg2]
      push_cast
      norm_num <;> exact h9z

/-- A nonzero isolated residue prevents cancellation of the full weight. -/
theorem generalReferenceWeight_ne_zero_of_isolated_residue (n q R : ℕ)
    (hq : Nat.Prime q) (hlo : 2*q ≤ R) (hhi : R < 4*q)
    (hC : (generalReferenceIsolatedNumerator n q R : ZMod q) ≠ 0) :
    generalReferenceWeight n R ≠ 0 := by
  letI : Fact (Nat.Prime q) := ⟨hq⟩
  obtain ⟨A, B, hB, hqB, hsplit⟩ :=
    generalReferenceWeight_scaled_split n q R hq hlo hhi
  intro hz
  rw [hz, mul_zero] at hsplit
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hB)
  have hr : (6 : ℝ) * (q : ℝ) * (A : ℝ) +
      (generalReferenceIsolatedNumerator n q R : ℝ) * (B : ℝ) = 0 := by
    field_simp [hB0] at hsplit
    linarith
  have hi : (6 : ℤ) * (q : ℤ) * A +
      generalReferenceIsolatedNumerator n q R * (B : ℤ) = 0 := by
    exact_mod_cast hr
  have hcast := congrArg (fun x : ℤ => (x : ZMod q)) hi
  push_cast at hcast
  have hqz : (q : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff q q).mpr dvd_rfl
  have hBz : (B : ZMod q) ≠ 0 := fun h =>
    hqB ((ZMod.natCast_eq_zero_iff B q).mp h)
  rw [hqz, mul_zero, zero_mul, zero_add] at hcast
  exact (mul_ne_zero hC hBz) hcast

/-- Nonvanishing of every admissible reference weight at positive even
indices, without any restriction on the reference cutoff. -/
theorem generalReferenceWeight_ne_zero (k R : ℕ) (hk : 0 < k) (hR : 2 ≤ R) :
    generalReferenceWeight (2*k) R ≠ 0 := by
  by_cases h : R ≤ 9
  · by_cases h' : R ≤ 5
    · exact generalReferenceWeight_ne_zero_small k R hk hR h'
    · exact generalReferenceWeight_ne_zero_middle k R (by omega) h
  · obtain ⟨q, hq, hq5, hlo, hhi, hex⟩ :=
      generalReferenceWeight_exists_isolating_prime R (by omega)
    exact generalReferenceWeight_ne_zero_of_isolated_residue (2*k) q R hq hlo hhi
      (generalReferenceIsolatedNumerator_ne_zero_zmod k q R hq hq5 hex)

/-- Universal recovery: every reference cutoff at least two returns
the same coefficient as the fixed-cutoff-two spectrograph. -/
theorem generalSpectrographCoefficient_eq_fixed_all (k R : ℕ)
    (hk : 0 < k) (hR : 2 ≤ R) :
    generalSpectrographCoefficient k R = spectrographCoefficient k :=
  generalSpectrographCoefficient_eq_fixed k R hk
    (generalReferenceWeight_ne_zero k R hk hR)


/-! ## Finite precision of arbitrary-reference observations -/

/-- Decode from two measured values, with the reference weight known exactly. -/
noncomputable def generalMeasuredCoefficient (k R : ℕ) (u v : ℝ) : ℝ :=
  -(24 * (k : ℝ) * (u-v)) / generalReferenceWeight (2*k) R

/-- Two observation errors below the stated tolerance give a decoded
value strictly within half a unit of the exact coefficient. -/
theorem generalMeasuredCoefficient_error_lt_half (k R : ℕ) (hk : 0 < k)
    (hR : 2 ≤ R) (u v : ℝ)
    (hu : |u - generalCovariance (2*k) R| <
      |generalReferenceWeight (2*k) R| / (96 * (k : ℝ)))
    (hv : |v - generalCovariance (2*k-1) R| <
      |generalReferenceWeight (2*k) R| / (96 * (k : ℝ))) :
    |generalMeasuredCoefficient k R u v - spectrographCoefficient k| < 1/2 := by
  have hw := generalReferenceWeight_ne_zero k R hk hR
  have hwp : 0 < |generalReferenceWeight (2*k) R| := abs_pos.mpr hw
  have hkp : 0 < (k : ℝ) := by exact_mod_cast hk
  have hscale : |generalReferenceWeight (2*k) R| / (48 * (k : ℝ)) =
      2 * (|generalReferenceWeight (2*k) R| / (96 * (k : ℝ))) := by ring
  have hd :
      |(u-generalCovariance (2*k) R) -
        (v-generalCovariance (2*k-1) R)| <
      |generalReferenceWeight (2*k) R| / (48 * (k : ℝ)) := by
    rw [hscale]
    apply abs_lt.mpr
    have hu' := abs_lt.mp hu
    have hv' := abs_lt.mp hv
    constructor <;> linarith
  rw [← generalSpectrographCoefficient_eq_fixed_all k R hk hR]
  unfold generalMeasuredCoefficient generalSpectrographCoefficient
  rw [show -(24 * (k : ℝ) * (u-v)) / generalReferenceWeight (2*k) R -
      -(24 * (k : ℝ) * (generalCovariance (2*k) R -
        generalCovariance (2*k-1) R)) / generalReferenceWeight (2*k) R =
      -(24 * (k : ℝ) * ((u-generalCovariance (2*k) R) -
        (v-generalCovariance (2*k-1) R))) / generalReferenceWeight (2*k) R by ring]
  rw [abs_div, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 24 * (k : ℝ))]
  apply (div_lt_iff₀ hwp).2
  calc
    _ < 24 * (k : ℝ) * (|generalReferenceWeight (2*k) R| / (48 * (k : ℝ))) :=
      mul_lt_mul_of_pos_left hd (by positivity)
    _ = _ := by field_simp [ne_of_gt hkp] <;> ring

/-- Distinct integers cannot both lie strictly within half a unit of
the same real observation. -/
theorem generalMeasuredCoefficient_unique_integer (x : ℝ) (a b : ℤ)
    (ha : |x - (a : ℝ)| < 1/2) (hb : |x - (b : ℝ)| < 1/2) :
    a = b := by
  have ha' := abs_lt.mp ha
  have hb' := abs_lt.mp hb
  have h₁ : (a : ℝ) - (b : ℝ) < 1 := by linarith
  have h₂ : (b : ℝ) - (a : ℝ) < 1 := by linarith
  have h₁' : a - b < 1 := by exact_mod_cast h₁
  have h₂' : b - a < 1 := by exact_mod_cast h₂
  omega

/-- The actual integer coefficient is the unique integer within the
half-unit error margin of the measured reconstruction. -/
theorem generalMeasuredCoefficient_exact_integer (k R : ℕ) (hk : 0 < k)
    (hR : 2 ≤ R) (u v : ℝ)
    (hu : |u - generalCovariance (2*k) R| <
      |generalReferenceWeight (2*k) R| / (96 * (k : ℝ)))
    (hv : |v - generalCovariance (2*k-1) R| <
      |generalReferenceWeight (2*k) R| / (96 * (k : ℝ))) :
    ∃! a : ℤ, |generalMeasuredCoefficient k R u v - (a : ℝ)| < 1/2 := by
  have hc : spectrographCoefficient k =
      ((-ArithmeticFunction.moebius (2*k) : ℤ) : ℝ) := by
    rw [← generalSpectrographCoefficient_eq_fixed_all k R hk hR,
      generalSpectrographCoefficient_eq_neg_moebius k R hk
        (generalReferenceWeight_ne_zero k R hk hR),
      moebiusReal_eq_int_cast]
    push_cast <;> rfl
  have h := generalMeasuredCoefficient_error_lt_half k R hk hR u v hu hv
  rw [hc] at h
  refine ⟨-ArithmeticFunction.moebius (2*k), h, ?_⟩
  intro b hb
  exact generalMeasuredCoefficient_unique_integer _ _ _ hb h


/-! ## Uniform precision from a common denominator -/

/-- The least common multiple of the reference denominators. -/
def generalReferenceLCM (R : ℕ) : ℕ :=
  (Finset.Icc 1 R).lcm id

theorem generalReferenceLCM_pos (R : ℕ) : 0 < generalReferenceLCM R := by
  apply Nat.pos_of_ne_zero
  unfold generalReferenceLCM
  apply Finset.lcm_ne_zero_iff.mpr
  intro d hd
  exact Nat.ne_of_gt (Finset.mem_Icc.mp hd).1

theorem dvd_generalReferenceLCM (R d : ℕ) (hd : d ∈ Finset.Icc 1 R) :
    d ∣ generalReferenceLCM R := by
  unfold generalReferenceLCM
  exact Finset.dvd_lcm hd

/-- Any positive common multiple of the reference denominators clears
all denominators of the weight, giving an integer. -/
theorem generalReferenceWeight_clear_denominators (n R L : ℕ)
    (hL : ∀ d ∈ Finset.Icc 1 R, d ∣ L) :
    ∃ A : ℤ, (L : ℝ) * generalReferenceWeight n R = (A : ℝ) := by
  refine ⟨∑ d ∈ Finset.Icc 1 R,
    generalReferenceNumerator n d * ((L/d : ℕ) : ℤ), ?_⟩
  rw [generalReferenceWeight_eq_integer_numerators, Finset.mul_sum]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 : (d : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Finset.mem_Icc.mp hd).1)
  have he : (L/d : ℕ) * d = L := Nat.div_mul_cancel (hL d hd)
  have he' : ((L/d : ℕ) : ℝ) * (d : ℝ) = (L : ℝ) := by exact_mod_cast he
  rw [← he']
  field_simp [hd0] <;> ring

/-- A nonzero weight has magnitude at least the reciprocal of any
positive common denominator. -/
theorem generalReferenceWeight_abs_lower_bound (k R L : ℕ)
    (hk : 0 < k) (hR : 2 ≤ R) (hLp : 0 < L)
    (hL : ∀ d ∈ Finset.Icc 1 R, d ∣ L) :
    1 / (L : ℝ) ≤ |generalReferenceWeight (2*k) R| := by
  obtain ⟨A, hA⟩ := generalReferenceWeight_clear_denominators (2*k) R L hL
  have hLp' : 0 < (L : ℝ) := by exact_mod_cast hLp
  have hAn : A ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at hA
    exact (mul_ne_zero (ne_of_gt hLp') (generalReferenceWeight_ne_zero k R hk hR)) hA
  have hAi : (1 : ℝ) ≤ |(A : ℝ)| := by
    by_cases h : 0 ≤ A
    · have h1 : (1 : ℤ) ≤ A := by omega
      have h1' : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast h1
      rw [abs_of_nonneg (by positivity : 0 ≤ (A : ℝ))]
      exact h1'
    · have h1 : A ≤ -1 := by omega
      have h1' : (A : ℝ) ≤ -1 := by exact_mod_cast h1
      rw [abs_of_nonpos (by linarith : (A : ℝ) ≤ 0)]
      linarith
  have habs := congrArg (fun x : ℝ => |x|) hA
  rw [abs_mul, abs_of_pos hLp'] at habs
  apply (div_le_iff₀ hLp').2
  rw [mul_comm, habs]
  exact hAi

theorem generalReferenceWeight_abs_lower_bound_lcm (k R : ℕ)
    (hk : 0 < k) (hR : 2 ≤ R) :
    1 / (generalReferenceLCM R : ℝ) ≤ |generalReferenceWeight (2*k) R| :=
  generalReferenceWeight_abs_lower_bound k R (generalReferenceLCM R) hk hR
    (generalReferenceLCM_pos R) (dvd_generalReferenceLCM R)

/-- An observation tolerance depending only on the two cutoff indices
is sufficient for unique integer recovery. -/
theorem generalMeasuredCoefficient_exact_integer_lcm (k R : ℕ) (hk : 0 < k)
    (hR : 2 ≤ R) (u v : ℝ)
    (hu : |u - generalCovariance (2*k) R| <
      1 / (96 * (k : ℝ) * (generalReferenceLCM R : ℝ)))
    (hv : |v - generalCovariance (2*k-1) R| <
      1 / (96 * (k : ℝ) * (generalReferenceLCM R : ℝ))) :
    ∃! a : ℤ, |generalMeasuredCoefficient k R u v - (a : ℝ)| < 1/2 := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hL : 0 < (generalReferenceLCM R : ℝ) := by
    exact_mod_cast generalReferenceLCM_pos R
  have ht : 1 / (96 * (k : ℝ) * (generalReferenceLCM R : ℝ)) ≤
      |generalReferenceWeight (2*k) R| / (96 * (k : ℝ)) := by
    calc
      _ = (1 / (generalReferenceLCM R : ℝ)) / (96 * (k : ℝ)) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (generalReferenceWeight_abs_lower_bound_lcm k R hk hR) (by positivity)
  exact generalMeasuredCoefficient_exact_integer k R hk hR u v
    (lt_of_lt_of_le hu ht) (lt_of_lt_of_le hv ht)


/-! ## Recovery from one measured calibration -/

/-- The product of primes not exceeding the reference cutoff. -/
def generalReferencePrimeProduct (R : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 R).filter Nat.Prime, p

theorem generalReferencePrime_dvd_product (R p : ℕ)
    (hp : Nat.Prime p) (hR : p ≤ R) :
    p ∣ generalReferencePrimeProduct R := by
  unfold generalReferencePrimeProduct
  exact Finset.dvd_prod_of_mem id
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hR⟩, hp⟩)

theorem generalReferenceCoprime_denominator (k R d : ℕ)
    (hk : Nat.Coprime k (generalReferencePrimeProduct R))
    (hd : d ∈ Finset.Icc 1 R) : Nat.Coprime k d := by
  by_contra hn
  obtain ⟨p, hp, hpk, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hpR : p ≤ R :=
    (Nat.le_of_dvd (Finset.mem_Icc.mp hd).1 hpd).trans (Finset.mem_Icc.mp hd).2
  have hc : Nat.Coprime p p :=
    hk.of_dvd hpk (generalReferencePrime_dvd_product R p hp hpR)
  have he : p = 1 := by simpa [Nat.Coprime] using hc
  exact hp.ne_one he

private theorem general_gcd_remove_coprime_factor (a k d : ℕ)
    (h : Nat.Coprime k d) : Nat.gcd (a*k) d = Nat.gcd a d := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right (a*k) d)
    have hc : Nat.Coprime (Nat.gcd (a*k) d) k :=
      h.symm.of_dvd_left (Nat.gcd_dvd_right (a*k) d)
    exact hc.dvd_of_dvd_mul_right (Nat.gcd_dvd_left (a*k) d)
  · exact Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a d) k)
      (Nat.gcd_dvd_right a d)

theorem generalReferenceWeight_eq_calibration (k R : ℕ)
    (hk : Nat.Coprime k (generalReferencePrimeProduct R)) :
    generalReferenceWeight (2*k) R = generalReferenceWeight 2 R := by
  unfold generalReferenceWeight
  apply Finset.sum_congr rfl
  intro d hd
  rw [general_gcd_remove_coprime_factor 2 k d
    (generalReferenceCoprime_denominator k R d hk hd)]

theorem generalCovariance_one (R : ℕ) : generalCovariance 1 R = 0 := by
  rw [generalCovariance_eq_gcd_sum]
  have h : Finset.Icc 1 (1 : ℕ) = {1} := by decide
  rw [h, Finset.sum_singleton]
  simp [Nat.gcd_one_left]

theorem generalCovariance_calibration_identity (R : ℕ) :
    48 * generalCovariance 2 R = -generalReferenceWeight 2 R * 2 := by
  have h := generalCovariance_increment_weight 2 R (by decide)
  norm_num [generalCovariance_one, general_moebius_prime 2 Nat.prime_two] at h
  linarith

theorem generalCovariance_calibration_ne_zero (R : ℕ) (hR : 2 ≤ R) :
    generalCovariance 2 R ≠ 0 := by
  have hw : generalReferenceWeight 2 R ≠ 0 := by
    simpa using generalReferenceWeight_ne_zero 1 R (by decide) hR
  intro hz
  have h := generalCovariance_calibration_identity R
  rw [hz] at h
  apply hw
  linarith

/-- Calibrated reconstruction without evaluating the reference weight:
retain precisely the indices coprime to the reference prime product. -/
noncomputable def generalCalibratedCoefficient (k R : ℕ) : ℝ :=
  if Nat.Coprime k (generalReferencePrimeProduct R) then
    (k : ℝ) * (generalCovariance (2*k) R - generalCovariance (2*k-1) R) /
      generalCovariance 2 R
  else 0

/-- The measured calibration gives the restricted Möbius coefficients. -/
theorem generalCalibratedCoefficient_eq_moebius (k R : ℕ)
    (hk : 0 < k) (hR : 2 ≤ R) :
    generalCalibratedCoefficient k R =
      if Nat.Coprime k (generalReferencePrimeProduct R) then moebiusReal k else 0 := by
  unfold generalCalibratedCoefficient
  by_cases hc : Nat.Coprime k (generalReferencePrimeProduct R)
  · rw [if_pos hc, if_pos hc]
    have hc2 : Nat.Coprime k 2 :=
      generalReferenceCoprime_denominator k R 2 hc (Finset.mem_Icc.mpr ⟨by decide, hR⟩)
    have hm : moebiusReal (2*k) = -moebiusReal k := by
      have h := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc2.symm
      rw [ArithmeticFunction.moebius_apply_prime Nat.prime_two] at h
      simp only [moebiusReal_eq_int_cast]
      exact_mod_cast (show ArithmeticFunction.moebius (2*k) = -ArithmeticFunction.moebius k by
        simpa using h)
    have h := generalCovariance_increment_weight (2*k) R (by omega)
    rw [generalReferenceWeight_eq_calibration k R hc, hm] at h
    push_cast at h
    have hcal := generalCovariance_calibration_identity R
    apply (div_eq_iff (generalCovariance_calibration_ne_zero R hR)).2
    linear_combination (1/24 : ℝ) * h - (moebiusReal k / 48) * hcal
  · rw [if_neg hc, if_neg hc]


/-! ## The calibrated Dirichlet series -/

theorem generalReferencePrimeProduct_pos (R : ℕ) :
    0 < generalReferencePrimeProduct R := by
  unfold generalReferencePrimeProduct
  apply Finset.prod_pos
  intro p hp
  exact (Finset.mem_filter.mp hp).2.pos

private theorem general_prime_dvd_product_mem (p : ℕ) (hp : Nat.Prime p)
    (s : Finset ℕ) (hs : ∀ q ∈ s, Nat.Prime q)
    (hd : p ∣ ∏ q ∈ s, q) : p ∈ s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty] at hd
      exact False.elim (hp.not_dvd_one hd)
  | @insert q s hq ih =>
      rw [Finset.prod_insert hq] at hd
      rcases hp.dvd_mul.mp hd with hdq | hds
      · have hqp : Nat.Prime q := hs q (Finset.mem_insert_self q s)
        have he : p = q := by
          rcases (Nat.dvd_prime hqp).mp hdq with h | h
          · exact False.elim (hp.ne_one h)
          · exact h
        rw [he]
        exact Finset.mem_insert_self q s
      · exact Finset.mem_insert_of_mem
          (ih (fun t ht => hs t (Finset.mem_insert_of_mem ht)) hds)

theorem generalReferencePrimeProduct_primeFactors (R : ℕ) :
    (generalReferencePrimeProduct R).primeFactors =
      (Finset.Icc 1 R).filter Nat.Prime := by
  ext p
  constructor
  · intro hp
    obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact general_prime_dvd_product_mem p hp' _ (fun q hq =>
      (Finset.mem_filter.mp hq).2) hd
  · intro hp
    obtain ⟨hI, hp'⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hp',
      generalReferencePrime_dvd_product R p hp' (Finset.mem_Icc.mp hI).2,
      Nat.ne_of_gt (generalReferencePrimeProduct_pos R)⟩

open scoped ArithmeticFunction.Moebius LSeries.notation

/-- Finite Euler product associated with the reference cutoff. -/
noncomputable def generalCalibratedEulerFactor (R : ℕ) (z : ℂ) : ℂ :=
  ∏ p ∈ (Finset.Icc 1 R).filter Nat.Prime, (1 - (p : ℂ)^(-(2*z)))

private theorem generalCalibratedCoefficient_cast_eq_character (R : ℕ)
    (hR : 2 ≤ R) :
    (fun k => (generalCalibratedCoefficient k R : ℂ)) =
      (↗(1 : DirichletCharacter ℂ (generalReferencePrimeProduct R)) * ↗μ) := by
  funext k
  change (generalCalibratedCoefficient k R : ℂ) =
    (1 : DirichletCharacter ℂ (generalReferencePrimeProduct R))
      (k : ZMod (generalReferencePrimeProduct R)) *
        (ArithmeticFunction.moebius k : ℂ)
  have hu : IsUnit (k : ZMod (generalReferencePrimeProduct R)) ↔
      Nat.Coprime k (generalReferencePrimeProduct R) :=
    ZMod.isUnit_iff_coprime k (generalReferencePrimeProduct R)
  by_cases hk : k = 0
  · subst k
    simp [generalCalibratedCoefficient]
  rw [generalCalibratedCoefficient_eq_moebius k R (Nat.pos_of_ne_zero hk) hR]
  by_cases hc : Nat.Coprime k (generalReferencePrimeProduct R)
  · rw [if_pos hc, MulChar.one_apply (hu.mpr hc), one_mul, moebiusReal_eq_int_cast]
    norm_cast
  · rw [if_neg hc, MulChar.map_nonunit _ (fun h => hc (hu.mp h))]
    simp

/-- Absolute convergence and the exact finite Euler product for the
Dirichlet series of the calibrated covariance coefficients. -/
theorem generalCalibratedDirichletSeries_hasSum (R : ℕ) (hR : 2 ≤ R)
    (z : ℂ) (hz : 1/2 < z.re) :
    LSeriesHasSum (fun k => (generalCalibratedCoefficient k R : ℂ)) (2*z)
      (1 / (generalCalibratedEulerFactor R z * riemannZeta (2*z))) := by
  letI : NeZero (generalReferencePrimeProduct R) :=
    ⟨Nat.ne_of_gt (generalReferencePrimeProduct_pos R)⟩
  have hs : 1 < (2*z).re := by
    rw [two_mul, Complex.add_re]
    linarith
  rw [generalCalibratedCoefficient_cast_eq_character R hR]
  let χ : DirichletCharacter ℂ (generalReferencePrimeProduct R) := 1
  change LSeriesHasSum (↗χ * ↗μ) (2*z) _
  have hsum := χ.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
  have hprod := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  have hne : 2*z ≠ 1 := by
    intro he
    rw [he, Complex.one_re] at hs
    exact (lt_irrefl _ hs)
  have hχ : LSeries (↗χ) (2*z) =
      generalCalibratedEulerFactor R z * riemannZeta (2*z) := by
    rw [← DirichletCharacter.LFunction_eq_LSeries χ hs]
    change DirichletCharacter.LFunctionTrivChar (generalReferencePrimeProduct R) (2*z) = _
    rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hne,
      generalReferencePrimeProduct_primeFactors, generalCalibratedEulerFactor]
  have hχne := χ.LSeries_ne_zero_of_one_lt_re hs
  have he : LSeries (↗χ * ↗μ) (2*z) = 1 / LSeries (↗χ) (2*z) :=
    (eq_div_iff hχne).mpr (by rw [mul_comm]; exact hprod)
  rw [← hχ, ← he]
  exact hsum.LSeriesHasSum

/-- Each finite Euler factor is nonzero throughout the positive half-plane. -/
theorem generalCalibratedEulerFactor_ne_zero (R : ℕ) {z : ℂ}
    (hz : 0 < z.re) : generalCalibratedEulerFactor R z ≠ 0 := by
  unfold generalCalibratedEulerFactor
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have hp' := (Finset.mem_filter.mp hp).2
  have hre : 0 < (2*z).re := by
    rw [two_mul, Complex.add_re]
    linarith
  intro h
  have hn : ‖(p : ℂ)^(-(2*z))‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp'.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp'.one_lt) (by linarith)
  have he : (p : ℂ)^(-(2*z)) = 1 := (sub_eq_zero.mp h).symm
  simp [he] at hn


/-! ## Exact spectral correspondence for every calibrated reference -/

open Filter
open scoped Topology

private theorem generalCalibratedEulerFactor_differentiable (R : ℕ) :
    Differentiable ℂ (generalCalibratedEulerFactor R) := by
  unfold generalCalibratedEulerFactor
  classical
  let s := (Finset.Icc 1 R).filter Nat.Prime
  change Differentiable ℂ (fun z : ℂ => ∏ p ∈ s, (1 - (p : ℂ)^(-(2*z))))
  have h (t : Finset ℕ) (ht : ∀ p ∈ t, Nat.Prime p) :
      Differentiable ℂ (fun z : ℂ => ∏ p ∈ t, (1 - (p : ℂ)^(-(2*z)))) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert p t hp ih =>
        simp only [Finset.prod_insert hp]
        have hp' := ht p (Finset.mem_insert_self p t)
        have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp'.ne_zero
        have hf : Differentiable ℂ (fun z : ℂ => 1 - (p : ℂ)^(-(2*z))) := by
          have hc : Differentiable ℂ (fun _ : ℂ => (1 : ℂ)) := by fun_prop
          have hpw : Differentiable ℂ (fun z : ℂ => (p : ℂ)^(-(2*z))) :=
            (show Differentiable ℂ (fun z : ℂ => -(2*z)) by fun_prop).const_cpow
              (Or.inl hp0)
          exact hc.sub hpw
        exact hf.mul (ih (fun q hq => ht q (Finset.mem_insert_of_mem hq)))
  exact h s (fun p hp => (Finset.mem_filter.mp hp).2)

noncomputable def generalCalibratedDirichletSeries (R : ℕ) (z : ℂ) : ℂ :=
  LSeries (fun k => (generalCalibratedCoefficient k R : ℂ)) (2*z)

theorem generalCalibratedDirichletSeries_eq_zeta (R : ℕ) (hR : 2 ≤ R)
    (z : ℂ) (hz : 1/2 < z.re) :
    generalCalibratedDirichletSeries R z =
      1 / (generalCalibratedEulerFactor R z * riemannZeta (2*z)) :=
  (generalCalibratedDirichletSeries_hasSum R hR z hz).LSeries_eq

/-- The holomorphic spectrograph, with the zeta pole at one removed. -/
noncomputable def generalCalibratedZeroFunction (R : ℕ) (z : ℂ) : ℂ :=
  (generalCalibratedEulerFactor R) z * riemannZeta₁ (2*z)

theorem generalCalibratedZeroFunction_analyticAt (R : ℕ) (z : ℂ) :
    AnalyticAt ℂ (generalCalibratedZeroFunction R) z := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  apply Filter.Eventually.of_forall
  intro w
  exact ((generalCalibratedEulerFactor_differentiable R).mul
    (differentiable_riemannZeta₁.comp (by fun_prop))) w

theorem generalCalibratedZeroFunction_half (R : ℕ) :
    generalCalibratedZeroFunction R (1/2 : ℂ) =
      ∏ p ∈ (Finset.Icc 1 R).filter Nat.Prime, (1 - (p : ℂ)⁻¹) := by
  have h : (2 : ℂ) * (1/2 : ℂ) = 1 := by norm_num
  rw [generalCalibratedZeroFunction, h, riemannZeta₁_one, mul_one]
  unfold generalCalibratedEulerFactor
  rw [h]
  simp only [Complex.cpow_neg, Complex.cpow_one]

theorem generalCalibratedZeroFunction_half_ne_zero (R : ℕ) :
    generalCalibratedZeroFunction R (1/2 : ℂ) ≠ 0 := by
  have h : (2 : ℂ) * (1/2 : ℂ) = 1 := by norm_num
  rw [generalCalibratedZeroFunction, h, riemannZeta₁_one, mul_one]
  exact generalCalibratedEulerFactor_ne_zero (z := (1/2 : ℂ)) (R := R) (by norm_num)

theorem generalCalibratedZeroFunction_eq_zeta (R : ℕ) {z : ℂ} (hz : 2*z ≠ 1) :
    (generalCalibratedZeroFunction R) z =
      ((generalCalibratedEulerFactor R) z * (2*z-1)) * riemannZeta (2*z) := by
  rw [generalCalibratedZeroFunction, riemannZeta_eq_inv_sub_mul hz]
  field_simp [sub_ne_zero.mpr hz]

/-- Every zero of the holomorphic spectrograph comes from the critical strip,
and every nontrivial zeta zero is recovered at half its argument. -/
theorem generalCalibratedZeroFunction_eq_zero_iff (R : ℕ) (z : ℂ) (hz : 0 < z.re) :
    (generalCalibratedZeroFunction R) z = 0 ↔
      riemannZeta (2*z) = 0 ∧ 0 < (2*z).re ∧ (2*z).re < 1 := by
  have hre : 0 < (2*z).re := by
    rw [two_mul, Complex.add_re]
    linarith
  by_cases h : 2*z = 1
  · have hh : z = 1/2 := by linear_combination h / 2
    have hn : generalCalibratedZeroFunction R z ≠ 0 := hh ▸ generalCalibratedZeroFunction_half_ne_zero R
    simp only [h, Complex.one_re, lt_irrefl, and_false, iff_false]
    exact hn
  · rw [(generalCalibratedZeroFunction_eq_zeta R) h,
      mul_eq_zero, or_iff_right (mul_ne_zero ((generalCalibratedEulerFactor_ne_zero R) hz) (sub_ne_zero.mpr h))]
    refine ⟨fun hζ => ⟨hζ, hre, ?_⟩, fun hζ => hζ.1⟩
    exact lt_of_not_ge (fun hge => (riemannZeta_ne_zero_of_one_le_re hge) hζ)

theorem generalCalibratedZeroFunction_order (R : ℕ) (z : ℂ) (hz : 0 < z.re) (h : 2*z ≠ 1) :
    analyticOrderAt (generalCalibratedZeroFunction R) z = analyticOrderAt riemannZeta (2*z) := by
  have hlin : AnalyticAt ℂ (fun w : ℂ => 2*w) z := by fun_prop
  have hd : HasDerivAt (fun w : ℂ => 2*w) 2 z := by
    simpa using (hasDerivAt_id z).const_mul (2 : ℂ)
  have he : AnalyticAt ℂ (generalCalibratedEulerFactor R) z := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    exact Filter.Eventually.of_forall (generalCalibratedEulerFactor_differentiable R)
  have hfac : AnalyticAt ℂ (fun w => (generalCalibratedEulerFactor R) w * (2*w-1)) z :=
    he.mul (by fun_prop)
  have hfac0 : (generalCalibratedEulerFactor R) z * (2*z-1) ≠ 0 :=
    mul_ne_zero ((generalCalibratedEulerFactor_ne_zero R) hz) (sub_ne_zero.mpr h)
  have hζ := analyticOn_riemannZeta (2*z) (by simpa using h)
  have heq : (generalCalibratedZeroFunction R) =ᶠ[𝓝 z]
      (fun w => (generalCalibratedEulerFactor R) w * (2*w-1)) *
        (fun w => riemannZeta (2*w)) := by
    have H : ∀ᶠ w in 𝓝 z, 2*w ≠ (1 : ℂ) :=
      (show ContinuousAt (fun w : ℂ => 2*w) z by fun_prop).tendsto.eventually_ne h
    filter_upwards [H] with w hw
    exact (generalCalibratedZeroFunction_eq_zeta R) hw
  have hζcomp : AnalyticAt ℂ (fun w : ℂ => riemannZeta (2*w)) z := hζ.comp hlin
  rw [analyticOrderAt_congr heq, analyticOrderAt_mul hfac hζcomp,
    hfac.analyticOrderAt_eq_zero.mpr hfac0, zero_add]
  exact analyticOrderAt_comp_of_deriv_ne_zero (f := riemannZeta) hlin
    (by rw [hd.deriv]; norm_num)

/-- The zero spectrum has no spurious zeros and preserves multiplicities. -/
theorem generalCalibratedZeroFunction_zero_order_iff (R : ℕ) (z : ℂ) (hz : 0 < z.re) (r : ℕ) :
    ((generalCalibratedZeroFunction R) z = 0 ∧ analyticOrderAt (generalCalibratedZeroFunction R) z = r) ↔
      riemannZeta (2*z) = 0 ∧ 0 < (2*z).re ∧ (2*z).re < 1 ∧
        analyticOrderAt riemannZeta (2*z) = r := by
  by_cases h : 2*z = 1
  · rw [(generalCalibratedZeroFunction_eq_zero_iff R) z hz, h]
    norm_num
  · rw [(generalCalibratedZeroFunction_eq_zero_iff R) z hz, (generalCalibratedZeroFunction_order R) z hz h]
    tauto

/-- The meromorphic continuation of the series of covariance increments. -/
noncomputable def generalCalibratedContinuation (R : ℕ) (z : ℂ) : ℂ :=
  (2*z-1) / (generalCalibratedZeroFunction R) z

theorem generalCalibratedContinuation_meromorphicAt (R : ℕ) (z : ℂ) :
    MeromorphicAt (generalCalibratedContinuation R) z := by
  have hn : AnalyticAt ℂ (fun w : ℂ => 2*w-1) z := by fun_prop
  exact hn.meromorphicAt.div ((generalCalibratedZeroFunction_analyticAt R) z).meromorphicAt

theorem generalCalibratedContinuation_eq_reciprocal (R : ℕ) {z : ℂ} (hz : 2*z ≠ 1) :
    (generalCalibratedContinuation R) z =
      1 / ((generalCalibratedEulerFactor R) z * riemannZeta (2*z)) := by
  rw [generalCalibratedContinuation, (generalCalibratedZeroFunction_eq_zeta R) hz]
  rw [show ((generalCalibratedEulerFactor R) z * (2*z-1)) * riemannZeta (2*z) =
    (2*z-1) * ((generalCalibratedEulerFactor R) z * riemannZeta (2*z)) by ring,
    ← div_div, div_self (sub_ne_zero.mpr hz)]

theorem generalCalibratedContinuation_eq_dirichletSeries (R : ℕ) (hR : 2 ≤ R) (z : ℂ) (hz : 1/2 < z.re) :
    (generalCalibratedContinuation R) z = (generalCalibratedDirichletSeries R) z := by
  have hre : 1 < (2*z).re := by
    rw [two_mul, Complex.add_re]
    linarith
  have he : 2*z ≠ 1 := by
    intro he
    rw [he, Complex.one_re] at hre
    exact (lt_irrefl _ hre)
  rw [(generalCalibratedContinuation_eq_reciprocal R) he, generalCalibratedDirichletSeries_eq_zeta R hR z hz]

theorem generalCalibratedContinuation_analyticAt_half (R : ℕ) :
    AnalyticAt ℂ (generalCalibratedContinuation R) (1/2 : ℂ) := by
  have hn : AnalyticAt ℂ (fun w : ℂ => 2*w-1) (1/2) := by fun_prop
  exact hn.div ((generalCalibratedZeroFunction_analyticAt R) _) (by
    exact generalCalibratedZeroFunction_half_ne_zero R)

open WithTop.LinearOrderedAddCommGroup in
/-- The poles and their orders recover exactly the nontrivial zeta zeros. -/
theorem generalCalibratedContinuation_pole_order_iff (R : ℕ) (z : ℂ) (hz : 0 < z.re)
    (r : ℕ) (hr : 0 < r) :
    meromorphicOrderAt (generalCalibratedContinuation R) z = -((r : ℤ) : WithTop ℤ) ↔
      riemannZeta (2*z) = 0 ∧ 0 < (2*z).re ∧ (2*z).re < 1 ∧
        analyticOrderAt riemannZeta (2*z) = r := by
  by_cases he : 2*z = 1
  · have hh : z = 1/2 := by linear_combination he / 2
    have hn := hh ▸ (generalCalibratedContinuation_analyticAt_half R)
    have hnot : meromorphicOrderAt (generalCalibratedContinuation R) z ≠ ((-(r : ℤ)) : WithTop ℤ) := by
      intro h
      have hnonneg := hn.meromorphicOrderAt_nonneg
      rw [h] at hnonneg
      exact (not_le_of_gt (by exact_mod_cast (show -(r : ℤ) < 0 by omega))) hnonneg
    simp only [he, Complex.one_re, lt_irrefl, false_and, and_false, iff_false]
    simpa only [coe_neg] using hnot
  · have hn : AnalyticAt ℂ (fun w : ℂ => 2*w-1) z := by fun_prop
    have hzero := (generalCalibratedZeroFunction_analyticAt R) z
    have hlin : meromorphicOrderAt (fun w : ℂ => 2*w-1) z = 0 := by
      rw [hn.meromorphicOrderAt_eq, hn.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr he)]
      simp
    have horder : meromorphicOrderAt (generalCalibratedContinuation R) z =
        -(ENat.map (Nat.cast : ℕ → ℤ) (analyticOrderAt (generalCalibratedZeroFunction R) z)) := by
      change meromorphicOrderAt ((fun w : ℂ => 2*w-1) / (generalCalibratedZeroFunction R)) z = _
      rw [meromorphicOrderAt_div hn.meromorphicAt hzero.meromorphicAt,
        hlin, hzero.meromorphicOrderAt_eq, zero_sub]
    have hneg : -((r : ℤ) : WithTop ℤ) =
        -(ENat.map (Nat.cast : ℕ → ℤ) (r : ℕ∞)) := by
      rw [ENat.map_natCast]
    rw [horder, hneg, neg_inj, ENat.map_natCast_inj]
    have horderζ := (generalCalibratedZeroFunction_order R) z hz he
    constructor
    · intro hm
      have hv : (generalCalibratedZeroFunction R) z = 0 := by
        by_contra hv
        have h0 := hzero.analyticOrderAt_eq_zero.mpr hv
        rw [hm] at h0
        exact (Nat.ne_of_gt hr) (by exact_mod_cast h0)
      obtain ⟨hζ, hpos, hlt⟩ := ((generalCalibratedZeroFunction_eq_zero_iff R) z hz).mp hv
      exact ⟨hζ, hpos, hlt, horderζ ▸ hm⟩
    · rintro ⟨_, _, _, hm⟩
      exact horderζ.trans hm


/-! ## Unified general-reference spectrograph theorem -/

/-- The reference may change at each positive index without changing the
decoded Dirichlet series or its convergence half-plane. -/
theorem generalVariableReferenceDirichletSeries_hasSum (r : ℕ → ℕ)
    (hr : ∀ k, 0 < k → 2 ≤ r k) (z : ℂ) (hz : 1/2 < z.re) :
    LSeriesHasSum (fun k => (generalSpectrographCoefficient k (r k) : ℂ)) (2*z)
      (spectrographContinuation z) := by
  have he : (fun k => (generalSpectrographCoefficient k (r k) : ℂ)) =
      (fun k => (spectrographCoefficient k : ℂ)) := by
    funext k
    by_cases hk : k = 0
    · simp [hk, generalSpectrographCoefficient, spectrographCoefficient]
    · rw [generalSpectrographCoefficient_eq_fixed_all k (r k)
        (Nat.pos_of_ne_zero hk) (hr k (Nat.pos_of_ne_zero hk))]
  rw [he, spectrographContinuation_eq_dirichletSeries z hz]
  have hs := spectrographDirichletSeries_hasSum z hz
  rw [← spectrographDirichletSeries_eq_zeta z hz] at hs
  exact hs

/-- Under the uniform observation tolerance the integer identified by
rounding is precisely the desired Möbius coefficient. -/
theorem generalMeasuredCoefficient_lcm_integer_iff (k R : ℕ)
    (hk : 0 < k) (hR : 2 ≤ R) (u v : ℝ)
    (hu : |u - generalCovariance (2*k) R| <
      1 / (96 * (k : ℝ) * (generalReferenceLCM R : ℝ)))
    (hv : |v - generalCovariance (2*k-1) R| <
      1 / (96 * (k : ℝ) * (generalReferenceLCM R : ℝ))) (a : ℤ) :
    |generalMeasuredCoefficient k R u v - (a : ℝ)| < 1/2 ↔
      a = -ArithmeticFunction.moebius (2*k) := by
  have ht : 1 / (96 * (k : ℝ) * (generalReferenceLCM R : ℝ)) ≤
      |generalReferenceWeight (2*k) R| / (96 * (k : ℝ)) := by
    calc
      _ = (1 / (generalReferenceLCM R : ℝ)) / (96 * (k : ℝ)) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (generalReferenceWeight_abs_lower_bound_lcm k R hk hR) (by positivity)
  have hc : spectrographCoefficient k =
      ((-ArithmeticFunction.moebius (2*k) : ℤ) : ℝ) := by
    rw [spectrographCoefficient_eq_neg_moebius k hk, moebiusReal_eq_int_cast]
    push_cast <;> rfl
  have h := generalMeasuredCoefficient_error_lt_half k R hk hR u v
    (lt_of_lt_of_le hu ht) (lt_of_lt_of_le hv ht)
  rw [hc] at h
  constructor
  · intro ha
    exact generalMeasuredCoefficient_unique_integer _ _ _ ha h
  · intro ha
    rwa [ha]

open WithTop.LinearOrderedAddCommGroup in
/-- Unified research statement for M008 §2.2.1: complete-period covariance,
universal decoding, uniform finite precision, variable-reference and
single-calibration series, and exact spectral correspondence.
The independent comparison statement is a separate research milestone. -/
theorem general_arithmetic_spectrograph :
    (∀ B R T : ℕ, 0 < T →
      (∀ d ∈ Finset.Icc 1 B, d ∣ T) →
      (∀ d ∈ Finset.Icc 1 R, d ∣ T) →
      generalCovariance B R = empiricalGeneralCovariance B R T) ∧
    (∀ k R : ℕ, 0 < k → 2 ≤ R →
      generalReferenceWeight (2*k) R ≠ 0 ∧
      generalSpectrographCoefficient k R = -moebiusReal (2*k) ∧
      1 / (generalReferenceLCM R : ℝ) ≤ |generalReferenceWeight (2*k) R|) ∧
    (∀ (k R : ℕ), 0 < k → 2 ≤ R → ∀ u v : ℝ,
      |u - generalCovariance (2*k) R| <
        1 / (96 * (k : ℝ) * (generalReferenceLCM R : ℝ)) →
      |v - generalCovariance (2*k-1) R| <
        1 / (96 * (k : ℝ) * (generalReferenceLCM R : ℝ)) →
      ∀ a : ℤ, (|generalMeasuredCoefficient k R u v - (a : ℝ)| < 1/2 ↔
        a = -ArithmeticFunction.moebius (2*k))) ∧
    (∀ r : ℕ → ℕ, (∀ k, 0 < k → 2 ≤ r k) →
      ∀ z : ℂ, 1/2 < z.re →
        LSeriesHasSum (fun k => (generalSpectrographCoefficient k (r k) : ℂ))
          (2*z) (spectrographContinuation z)) ∧
    (∀ R : ℕ, 2 ≤ R → generalCovariance 2 R ≠ 0 ∧
      ∀ k : ℕ, 0 < k → generalCalibratedCoefficient k R =
        if Nat.Coprime k (generalReferencePrimeProduct R) then moebiusReal k else 0) ∧
    (∀ R : ℕ, 2 ≤ R → ∀ z : ℂ, 1/2 < z.re →
      LSeriesHasSum (fun k => (generalCalibratedCoefficient k R : ℂ)) (2*z)
        (generalCalibratedContinuation R z)) ∧
    (∀ (R : ℕ) (z : ℂ), 2*z ≠ 1 →
      generalCalibratedContinuation R z =
        1 / (generalCalibratedEulerFactor R z * riemannZeta (2*z))) ∧
    (∀ (R : ℕ) (z : ℂ), MeromorphicAt (generalCalibratedContinuation R) z ∧
      AnalyticAt ℂ (generalCalibratedZeroFunction R) z) ∧
    (∀ R : ℕ, generalCalibratedZeroFunction R (1/2 : ℂ) =
      ∏ p ∈ (Finset.Icc 1 R).filter Nat.Prime, (1 - (p : ℂ)⁻¹)) ∧
    (∀ R : ℕ, generalCalibratedZeroFunction R (1/2 : ℂ) ≠ 0) ∧
    (∀ (R : ℕ) (z : ℂ), 0 < z.re →
      (generalCalibratedZeroFunction R z = 0 ↔
        riemannZeta (2*z) = 0 ∧ 0 < (2*z).re ∧ (2*z).re < 1) ∧
      (generalCalibratedZeroFunction R z = 0 →
        analyticOrderAt (generalCalibratedZeroFunction R) z =
          analyticOrderAt riemannZeta (2*z))) ∧
    (∀ (R : ℕ) (z : ℂ) (m : ℕ), 0 < z.re → 0 < m →
      (meromorphicOrderAt (generalCalibratedContinuation R) z = -((m : ℤ) : WithTop ℤ) ↔
        riemannZeta (2*z) = 0 ∧ 0 < (2*z).re ∧ (2*z).re < 1 ∧
          analyticOrderAt riemannZeta (2*z) = m)) := by
  refine ⟨generalCovariance_eq_common_period, ?_, ?_,
    generalVariableReferenceDirichletSeries_hasSum, ?_, ?_,
    ?_, ?_, generalCalibratedZeroFunction_half,
    generalCalibratedZeroFunction_half_ne_zero, ?_, ?_⟩
  · intro k R hk hR
    have hw := generalReferenceWeight_ne_zero k R hk hR
    exact ⟨hw, generalSpectrographCoefficient_eq_neg_moebius k R hk hw,
      generalReferenceWeight_abs_lower_bound_lcm k R hk hR⟩
  · exact generalMeasuredCoefficient_lcm_integer_iff
  · intro R hR
    exact ⟨generalCovariance_calibration_ne_zero R hR,
      fun k hk => generalCalibratedCoefficient_eq_moebius k R hk hR⟩
  · intro R hR z hz
    rw [generalCalibratedContinuation_eq_dirichletSeries R hR z hz,
      generalCalibratedDirichletSeries_eq_zeta R hR z hz]
    exact generalCalibratedDirichletSeries_hasSum R hR z hz
  · intro R z hz
    exact generalCalibratedContinuation_eq_reciprocal R hz
  · intro R z
    exact ⟨generalCalibratedContinuation_meromorphicAt R z,
      generalCalibratedZeroFunction_analyticAt R z⟩
  · intro R z hz
    refine ⟨generalCalibratedZeroFunction_eq_zero_iff R z hz, ?_⟩
    intro hzero
    have hne : 2*z ≠ 1 := by
      intro he
      have hh : z = 1/2 := by linear_combination he / 2
      exact generalCalibratedZeroFunction_half_ne_zero R (hh ▸ hzero)
    exact generalCalibratedZeroFunction_order R z hz hne
  · intro R z m hz hm
    exact generalCalibratedContinuation_pole_order_iff R z hz m hm


/-! ## M008 §2.2.2: diagonal observations with unknown multiplicative signs -/

/-- The unknown-sign model, with the sign at two fixed and nonsquarefree
coefficients zero. The odd prime signs are not supplied to the observer. -/
structure DiagonalSignModel (f : ℕ → ℝ) : Prop where
  one : f 1 = 1
  two : f 2 = -1
  multiplicative : ∀ m n : ℕ, Nat.Coprime m n → f (m*n) = f m * f n
  prime_sign : ∀ p : ℕ, Nat.Prime p → f p = 1 ∨ f p = -1
  nonsquarefree : ∀ n : ℕ, ¬ Squarefree n → f n = 0

noncomputable def signedRoundingError (f : ℕ → ℝ) (m B : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 B, f d * (((m % d : ℕ) : ℝ) / (d : ℝ))

noncomputable def signedErrorMean (f : ℕ → ℝ) (B T : ℕ) : ℝ :=
  (∑ m ∈ Finset.range T, signedRoundingError f m B) / (T : ℝ)

theorem signedErrorMean_eq_sum (f : ℕ → ℝ) (B T : ℕ) :
    signedErrorMean f B T =
      ∑ d ∈ Finset.Icc 1 B, f d * modularFractionMean d T := by
  classical
  unfold signedErrorMean signedRoundingError modularFractionMean
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  simp only [div_eq_mul_inv]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  ring

theorem signedCentered_eq_sum (f : ℕ → ℝ) (m B T : ℕ) :
    signedRoundingError f m B - signedErrorMean f B T =
      ∑ d ∈ Finset.Icc 1 B, f d * centeredModularFraction m d T := by
  rw [signedRoundingError, signedErrorMean_eq_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  unfold centeredModularFraction
  ring

/-- The covariance of two centered rounding signals on a finite period. -/
noncomputable def signedEmpiricalCovariance (f : ℕ → ℝ) (B R T : ℕ) : ℝ :=
  (∑ m ∈ Finset.range T,
    (signedRoundingError f m B - signedErrorMean f B T) *
    (signedRoundingError f m R - signedErrorMean f R T)) / (T : ℝ)

theorem signedEmpiricalCovariance_eq_pairwise_sum (f : ℕ → ℝ) (B R T : ℕ) :
    signedEmpiricalCovariance f B R T =
      (∑ m ∈ Finset.range T,
        ∑ a ∈ Finset.Icc 1 B,
        ∑ b ∈ Finset.Icc 1 R,
          (f a * centeredModularFraction m a T) *
          (f b * centeredModularFraction m b T)) / (T : ℝ) := by
  unfold signedEmpiricalCovariance
  apply congrArg (fun y : ℝ => y / (T : ℝ))
  apply Finset.sum_congr rfl
  intro m hm
  rw [signedCentered_eq_sum, signedCentered_eq_sum]
  exact Finset.sum_mul_sum (Finset.Icc 1 B) (Finset.Icc 1 R)
    (fun d => f d * centeredModularFraction m d T)
    (fun d => f d * centeredModularFraction m d T)

theorem signedEmpiricalCovariance_eq_covariance_sum (f : ℕ → ℝ) (B R T : ℕ) :
    signedEmpiricalCovariance f B R T =
      ∑ a ∈ Finset.Icc 1 B,
      ∑ b ∈ Finset.Icc 1 R,
        (f a * f b) *
          empiricalModularCovariance a b T := by
  classical
  rw [signedEmpiricalCovariance_eq_pairwise_sum]
  calc
    (∑ m ∈ Finset.range T,
        ∑ a ∈ Finset.Icc 1 B,
        ∑ b ∈ Finset.Icc 1 R,
          (f a * centeredModularFraction m a T) *
            (f b * centeredModularFraction m b T)) / (T : ℝ) =
      (∑ a ∈ Finset.Icc 1 B,
        ∑ b ∈ Finset.Icc 1 R,
        ∑ m ∈ Finset.range T,
          (f a * centeredModularFraction m a T) *
            (f b * centeredModularFraction m b T)) / (T : ℝ) := by
        apply congrArg (fun z : ℝ => z / (T : ℝ))
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_comm]
    _ = ∑ a ∈ Finset.Icc 1 B,
        ∑ b ∈ Finset.Icc 1 R,
        (f a * f b) *
          empiricalModularCovariance a b T := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro b hb
        unfold empiricalModularCovariance
        calc
          (∑ m ∈ Finset.range T,
              (f a * centeredModularFraction m a T) *
                (f b * centeredModularFraction m b T)) / (T : ℝ) =
            ((f a * f b) *
              ∑ m ∈ Finset.range T,
                centeredModularFraction m a T *
                  centeredModularFraction m b T) / (T : ℝ) := by
                congr 1
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro m hm
                ring
          _ = (f a * f b) *
                ((∑ m ∈ Finset.range T,
                  centeredModularFraction m a T *
                    centeredModularFraction m b T) / (T : ℝ)) := by ring

/-- Rectangular version of the established GCD quadratic form. -/
theorem signedEmpiricalCovariance_eq_gcd_sum (f : ℕ → ℝ) (B R T : ℕ)
    (hTpos : 0 < T)
    (hB : ∀ d ∈ Finset.Icc 1 B, d ∣ T)
    (hR : ∀ d ∈ Finset.Icc 1 R, d ∣ T) :
    signedEmpiricalCovariance f B R T =
      ∑ a ∈ Finset.Icc 1 B, ∑ b ∈ Finset.Icc 1 R,
        (f a * f b) *
          (((Nat.gcd a b : ℝ)^2 - 1) / (12 * (a : ℝ) * (b : ℝ))) := by
  rw [signedEmpiricalCovariance_eq_covariance_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [empiricalModularCovariance_gcd_general
    a b T (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1
      hTpos (hB a ha) (hR b hb)]

/-- Canonical covariance, using a factorial common period. -/
noncomputable def signedCovariance (f : ℕ → ℝ) (B R : ℕ) : ℝ :=
  signedEmpiricalCovariance f B R (max B R).factorial

theorem signedCovariance_eq_gcd_sum (f : ℕ → ℝ) (B R : ℕ) :
    signedCovariance f B R =
      ∑ a ∈ Finset.Icc 1 B, ∑ b ∈ Finset.Icc 1 R,
        (f a * f b) *
          (((Nat.gcd a b : ℝ)^2 - 1) / (12 * (a : ℝ) * (b : ℝ))) := by
  apply signedEmpiricalCovariance_eq_gcd_sum f B R _ (Nat.factorial_pos _)
  · intro d hd
    exact Nat.dvd_factorial (Finset.mem_Icc.mp hd).1
      ((Finset.mem_Icc.mp hd).2.trans (le_max_left B R))
  · intro d hd
    exact Nat.dvd_factorial (Finset.mem_Icc.mp hd).1
      ((Finset.mem_Icc.mp hd).2.trans (le_max_right B R))

theorem signedCovariance_eq_common_period (f : ℕ → ℝ) (B R T : ℕ) (hTpos : 0 < T)
    (hB : ∀ d ∈ Finset.Icc 1 B, d ∣ T)
    (hR : ∀ d ∈ Finset.Icc 1 R, d ∣ T) :
    signedCovariance f B R = signedEmpiricalCovariance f B R T := by
  rw [signedCovariance_eq_gcd_sum,
    signedEmpiricalCovariance_eq_gcd_sum f B R T hTpos hB hR]


/-- The diagonal variance is a special case of the covariance of the
unknown-sign signal, not the variance with the Möbius values supplied. -/
noncomputable def signedVariance (f : ℕ → ℝ) (B : ℕ) : ℝ :=
  signedCovariance f B B

theorem signedVariance_eq_empirical_second_moment (f : ℕ → ℝ) (B T : ℕ)
    (hT : 0 < T) (hdiv : ∀ d ∈ Finset.Icc 1 B, d ∣ T) :
    signedVariance f B =
      (∑ m ∈ Finset.range T, (signedRoundingError f m B - signedErrorMean f B T)^2) /
        (T : ℝ) := by
  rw [signedVariance, signedCovariance_eq_common_period f B B T hT hdiv hdiv]
  simp only [signedEmpiricalCovariance, pow_two]

noncomputable def signedVarianceKernel (f : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (f i * f j) * (((Nat.gcd i j : ℝ)^2 - 1) / (12 * (i : ℝ) * (j : ℝ)))

theorem signedVarianceKernel_symm (f : ℕ → ℝ) (i j : ℕ) :
    signedVarianceKernel f i j = signedVarianceKernel f j i := by
  unfold signedVarianceKernel
  rw [Nat.gcd_comm i j]
  ring

theorem signedVariance_eq_kernel_sum (f : ℕ → ℝ) (B : ℕ) :
    signedVariance f B =
      ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc 1 B, signedVarianceKernel f i j := by
  rw [signedVariance, signedCovariance_eq_gcd_sum]
  rfl

theorem signedVariance_succ_sub (f : ℕ → ℝ) (B : ℕ) :
    signedVariance f (B+1) - signedVariance f B =
      signedVarianceKernel f (B+1) (B+1) +
        2 * ∑ d ∈ Finset.Icc 1 B, signedVarianceKernel f (B+1) d := by
  have hset : Finset.Icc 1 (B+1) = insert (B+1) (Finset.Icc 1 B) := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : B+1 ∉ Finset.Icc 1 B := by simp
  have hs : (∑ d ∈ Finset.Icc 1 B, signedVarianceKernel f d (B+1)) =
      ∑ d ∈ Finset.Icc 1 B, signedVarianceKernel f (B+1) d := by
    apply Finset.sum_congr rfl
    intro d hd
    exact signedVarianceKernel_symm f d (B+1)
  simp only [signedVariance_eq_kernel_sum, hset, Finset.sum_insert hnot,
    Finset.sum_add_distrib, hs]
  ring

/-- Exact row-and-column increment, valid for arbitrary real coefficients. -/
theorem signedVariance_increment (f : ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    12 * (n : ℝ)^2 * (signedVariance f n - signedVariance f (n-1)) =
      ((n : ℝ)^2 - 1) * (f n)^2 +
        2 * (n : ℝ) * f n *
          ∑ d ∈ Finset.Icc 1 (n-1),
            f d * (((Nat.gcd n d : ℝ)^2 - 1) / (d : ℝ)) := by
  have hsucc : n-1+1 = n := by omega
  have h := signedVariance_succ_sub f (n-1)
  rw [hsucc] at h
  rw [h, mul_add, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · unfold signedVarianceKernel
    rw [Nat.gcd_self]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    field_simp [hn0] <;> ring
  · apply Finset.sum_congr rfl
    intro d hd
    unfold signedVarianceKernel
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    have hd0 : (d : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Finset.mem_Icc.mp hd).1)
    field_simp [hn0, hd0] <;> ring

/-- Before twice a prime, that prime has no off-diagonal interaction.
Changing only its sign cannot change any of those diagonal observations. -/
theorem signedVariance_prime_invisible (f g : ℕ → ℝ) (p B : ℕ)
    (hp : Nat.Prime p) (hB : B < 2*p)
    (hag : ∀ d ∈ Finset.Icc 1 B, d ≠ p → f d = g d)
    (hsq : (f p)^2 = (g p)^2) :
    signedVariance f B = signedVariance g B := by
  have hcop (d : ℕ) (hd : d ∈ Finset.Icc 1 B) (hne : d ≠ p) :
      Nat.gcd d p = 1 := by
    rw [general_gcd_prime d p hp]
    have hnd : ¬ p ∣ d := by
      rintro ⟨t, ht⟩
      have ht0 : t ≠ 0 := by
        intro hz
        rw [hz, mul_zero] at ht
        exact (Nat.ne_of_gt (Finset.mem_Icc.mp hd).1) ht
      have ht1 : t ≠ 1 := by
        intro he
        rw [he, mul_one] at ht
        exact hne ht
      have hle := Nat.mul_le_mul_left p (show 2 ≤ t by omega)
      have hdB := (Finset.mem_Icc.mp hd).2
      rw [← ht, mul_comm p 2] at hle
      omega
    simp [hnd]
  rw [signedVariance_eq_kernel_sum, signedVariance_eq_kernel_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hip : i = p
  · subst i
    by_cases hjp : j = p
    · subst j
      simp only [signedVarianceKernel, ← pow_two, hsq]
    · have h := hcop j hj hjp
      simp [signedVarianceKernel, Nat.gcd_comm p j, h]
  · by_cases hjp : j = p
    · subst j
      simp [signedVarianceKernel, hcop i hi hip]
    · simp only [signedVarianceKernel, hag i hi hip, hag j hj hjp]

/-- Two possible signs with nonzero response can be distinguished from
a noisy observation whenever the noise is less than half their gap. -/
theorem diagonal_sign_response_unique (base response x : ℝ) (s t : ℝ)
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hu : |x - (base + s*response)| < |response|)
    (hv : |x - (base + t*response)| < |response|) : s = t := by
  by_contra hne
  have hdist : |(base + s*response) - (base + t*response)| = 2 * |response| := by
    rcases hs with hs | hs <;> rcases ht with ht | ht
    · exact False.elim (hne (hs.trans ht.symm))
    · rw [hs, ht]
      rw [show base + 1*response - (base + -1*response) = 2*response by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    · rw [hs, ht]
      rw [show base + -1*response - (base + 1*response) = -(2*response) by ring,
        abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    · exact False.elim (hne (hs.trans ht.symm))
  have htriangle := abs_add_le ((base + s*response)-x) (x-(base+t*response))
  rw [show (base+s*response)-x + (x-(base+t*response)) =
      (base+s*response)-(base+t*response) by ring, hdist, abs_sub_comm (base+s*response) x] at htriangle
  linarith


/-! ## Noncancellation of the first diagonal response -/

/-- Every coefficient of the model is one of the three signed integers. -/
theorem DiagonalSignModel.coefficient_values {f : ℕ → ℝ}
    (hf : DiagonalSignModel f) (n : ℕ) (hn : 0 < n) :
    f n = 0 ∨ f n = 1 ∨ f n = -1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · exact Or.inr (Or.inl (h1 ▸ hf.one))
    by_cases hs : Squarefree n
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 from h1)
      obtain ⟨m, hm⟩ := hpd
      have hm0 : 0 < m := by
        by_contra h
        have hmz : m = 0 := by omega
        simp [hmz] at hm
        omega
      have hmn : m < n := by
        rw [hm]
        have := Nat.mul_le_mul_right m hp.two_le
        omega
      have hcop : Nat.Coprime p m :=
        Nat.coprime_of_squarefree_mul (hm ▸ hs)
      rw [hm, hf.multiplicative p m hcop]
      rcases hf.prime_sign p hp with h | h <;>
        rcases ih m hmn hm0 with h' | h' | h' <;>
        simp [h, h']
    · exact Or.inl (hf.nonsquarefree n hs)

/-- Integer-valuedness is the arithmetic input to denominator isolation. -/
theorem DiagonalSignModel.coefficient_integer {f : ℕ → ℝ}
    (hf : DiagonalSignModel f) (n : ℕ) (hn : 0 < n) :
    ∃ a : ℤ, f n = (a : ℝ) := by
  rcases hf.coefficient_values n hn with h | h | h
  · exact ⟨0, by simpa using h⟩
  · exact ⟨1, by simpa using h⟩
  · exact ⟨-1, by simpa using h⟩

noncomputable def diagonalOddResponse (f : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ j ∈ (Finset.Icc 1 (p-1)).filter (fun j => ¬ 2 ∣ j),
    f j / (j : ℝ)

/-- A prime in the upper half of the summation interval occurs in exactly
one denominator. Its nonzero signed numerator prevents cancellation. -/
theorem diagonalOddResponse_ne_zero_of_prime {f : ℕ → ℝ}
    (hf : DiagonalSignModel f) (p q : ℕ) (hq : Nat.Prime q)
    (hq2 : 2 < q) (hqp : q < p) (hpq : p ≤ 2*q) :
    diagonalOddResponse f p ≠ 0 := by
  classical
  let s := (Finset.Icc 1 (p-1)).filter (fun j => ¬ 2 ∣ j)
  have hqodd : ¬ 2 ∣ q := by
    intro hd
    rcases (Nat.dvd_prime hq).mp hd with h | h <;> omega
  have hqs : q ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hq.pos, by omega⟩, hqodd⟩
  have hfree (d : ℕ) (hd : d ∈ s.erase q) : 0 < d ∧ ¬ q ∣ d := by
    have hds := Finset.mem_of_mem_erase hd
    have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hds).1
    refine ⟨hI.1, ?_⟩
    rintro ⟨m, hm⟩
    have hm0 : m ≠ 0 := by
      intro h
      rw [h, mul_zero] at hm
      omega
    have hm1 : m ≠ 1 := by
      intro h
      rw [h, mul_one] at hm
      exact (Finset.ne_of_mem_erase hd) hm
    have hle := Nat.mul_le_mul_left q (show 2 ≤ m by omega)
    rw [← hm, mul_comm q 2] at hle
    omega
  let a : ℕ → ℤ := fun d =>
    if h : 0 < d then Classical.choose (hf.coefficient_integer d h) else 0
  have ha (d : ℕ) (hd : 0 < d) : f d = (a d : ℝ) := by
    unfold a
    rw [dif_pos hd]
    exact Classical.choose_spec (hf.coefficient_integer d hd)
  obtain ⟨A, B, hB, hqB, hsum⟩ :=
    generalReferenceWeight_prime_free_denominator q hq (s.erase q) a hfree
  have hsplit : diagonalOddResponse f p = f q / (q : ℝ) + (A : ℝ) / (B : ℝ) := by
    unfold diagonalOddResponse
    change (∑ j ∈ s, f j / (j : ℝ)) = _
    rw [← Finset.insert_erase hqs, Finset.sum_insert (Finset.notMem_erase q s)]
    congr 1
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [← ha d (hfree d hd).1]
  intro hz
  rw [hz] at hsplit
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hB)
  rcases hf.prime_sign q hq with hsign | hsign
  · rw [hsign] at hsplit
    have hr : (B : ℝ) + (q : ℝ) * (A : ℝ) = 0 := by
      field_simp [hq0, hB0] at hsplit
      linarith
    have hi : (B : ℤ) + (q : ℤ) * A = 0 := by exact_mod_cast hr
    have hc := congrArg (fun x : ℤ => (x : ZMod q)) hi
    push_cast at hc
    have hqz : (q : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff q q).mpr dvd_rfl
    rw [hqz, zero_mul, add_zero] at hc
    exact hqB ((ZMod.natCast_eq_zero_iff B q).mp hc)
  · rw [hsign] at hsplit
    have hr : -(B : ℝ) + (q : ℝ) * (A : ℝ) = 0 := by
      field_simp [hq0, hB0] at hsplit
      linarith
    have hi : -(B : ℤ) + (q : ℤ) * A = 0 := by exact_mod_cast hr
    have hc := congrArg (fun x : ℤ => (x : ZMod q)) hi
    push_cast at hc
    have hqz : (q : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff q q).mpr dvd_rfl
    rw [hqz, zero_mul, add_zero, neg_eq_zero] at hc
    exact hqB ((ZMod.natCast_eq_zero_iff B q).mp hc)

/-- The first diagonal response is nonzero at every odd prime, for
every admissible assignment of the unknown prime signs. -/
theorem diagonalOddResponse_ne_zero {f : ℕ → ℝ}
    (hf : DiagonalSignModel f) (p : ℕ) (hp : Nat.Prime p) (hp2 : 2 < p) :
    diagonalOddResponse f p ≠ 0 := by
  by_cases h3 : p = 3
  · subst p
    have hset : (Finset.Icc 1 (3-1 : ℕ)).filter (fun j => ¬ 2 ∣ j) =
        ({1} : Finset ℕ) := by decide
    rw [diagonalOddResponse, hset]
    simp [hf.one]
  have hp4 : p ≠ 4 := by
    intro h
    subst p
    exact (by decide : ¬ Nat.Prime 4) hp
  have hn : (p-1)/2 ≠ 0 := by omega
  obtain ⟨q, hq, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul ((p-1)/2) hn
  exact diagonalOddResponse_ne_zero_of_prime hf p q hq (by omega)
    (by omega) (by omega)


/-! ## Exact first-visible diagonal increment -/

private theorem diagonal_prime_not_dvd_of_lt_twice (p d : ℕ)
    (hd : 0 < d) (hlt : d < 2*p) (hne : d ≠ p) : ¬ p ∣ d := by
  rintro ⟨t, ht⟩
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, mul_zero] at ht
    omega
  have ht1 : t ≠ 1 := by
    intro h
    rw [h, mul_one] at ht
    exact hne ht
  have hle := Nat.mul_le_mul_left p (show 2 ≤ t by omega)
  rw [← ht, mul_comm p 2] at hle
  omega

private theorem DiagonalSignModel.even_coefficient {f : ℕ → ℝ}
    (hf : DiagonalSignModel f) (j : ℕ) :
    f (2*j) = if 2 ∣ j then 0 else -f j := by
  by_cases hj : 2 ∣ j
  · rw [if_pos hj]
    apply hf.nonsquarefree
    intro hs
    exact (Nat.prime_two.coprime_iff_not_dvd.mp
      (Nat.coprime_of_squarefree_mul hs)) hj
  · rw [if_neg hj, hf.multiplicative 2 j
      (Nat.prime_two.coprime_iff_not_dvd.mpr hj), hf.two]
    ring

private theorem diagonal_prime_odd (p : ℕ) (hp : Nat.Prime p) (hp2 : 2 < p) :
    ¬ 2 ∣ p := by
  intro hd
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

/-- At the cutoff twice an odd prime, only that prime and the even
squarefree predecessors contribute to the weighted row. -/
theorem signedVariance_prime_row {f : ℕ → ℝ} (hf : DiagonalSignModel f)
    (p : ℕ) (hp : Nat.Prime p) (hp2 : 2 < p) :
    (∑ d ∈ Finset.Icc 1 (2*p-1),
      f d * (((Nat.gcd (2*p) d : ℝ)^2 - 1) / (d : ℝ))) =
      f p * (((p : ℝ)^2 - 1) / (p : ℝ)) -
        (3/2 : ℝ) * diagonalOddResponse f p := by
  classical
  let s := (Finset.Icc 1 (p-1)).filter (fun j => ¬ 2 ∣ j)
  let t := s.image (fun j => 2*j)
  let F : ℕ → ℝ := fun d =>
    f d * (((Nat.gcd (2*p) d : ℝ)^2 - 1) / (d : ℝ))
  have hpodd := diagonal_prime_odd p hp hp2
  have hpt : p ∉ t := by
    intro hm
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hm
    exact hpodd ⟨j, he.symm⟩
  have hsubset : insert p t ⊆ Finset.Icc 1 (2*p-1) := by
    intro d hd
    rcases Finset.mem_insert.mp hd with h | h
    · subst d
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hg (d : ℕ) (hd : 0 < d) (hlt : d < 2*p) (hne : d ≠ p) :
      Nat.gcd (2*p) d = Nat.gcd d 2 := by
    rw [Nat.gcd_comm (2*p) d]
    exact general_gcd_remove_prime d 2 p hp
      (diagonal_prime_not_dvd_of_lt_twice p d hd hlt hne)
  have hsum : (∑ d ∈ insert p t, F d) =
      ∑ d ∈ Finset.Icc 1 (2*p-1), F d := by
    apply Finset.sum_subset hsubset
    intro d hd hnot
    have hI := Finset.mem_Icc.mp hd
    have hne : d ≠ p := fun h => hnot (Finset.mem_insert.mpr (Or.inl h))
    have hg' := hg d hI.1 (by omega) hne
    by_cases he : 2 ∣ d
    · obtain ⟨j, rfl⟩ := he
      have hjpos : 0 < j := by omega
      have hjlt : j ≤ p-1 := by omega
      have hj : 2 ∣ j := by
        by_contra hn
        have hjs : j ∈ s := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hjpos, hjlt⟩, hn⟩
        exact hnot (Finset.mem_insert.mpr (Or.inr
          (Finset.mem_image.mpr ⟨j, hjs, rfl⟩)))
      simp [F, hf.even_coefficient, hj]
    · have h1 : Nat.gcd d 2 = 1 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr he).symm.gcd_eq_one
      simp [F, hg', h1]
  change (∑ d ∈ Finset.Icc 1 (2*p-1), F d) = _
  rw [← hsum, Finset.sum_insert hpt]
  have hpp : Nat.gcd (2*p) p = p :=
    Nat.gcd_eq_right (dvd_mul_left p 2)
  have hpterm : F p = f p * (((p : ℝ)^2 - 1) / (p : ℝ)) := by
    simp only [F, hpp]
  rw [hpterm]
  have ht : (∑ d ∈ t, F d) =
      -(3/2 : ℝ) * diagonalOddResponse f p := by
    unfold t diagonalOddResponse
    change (∑ d ∈ s.image (fun j => 2*j), F d) =
      -(3/2 : ℝ) * ∑ j ∈ s, f j / (j : ℝ)
    rw [Finset.sum_image (by
      intro i hi j hj hij
      change 2*i = 2*j at hij
      omega), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
    have hjodd := (Finset.mem_filter.mp hj).2
    have hne : 2*j ≠ p := fun he => hpodd ⟨j, he.symm⟩
    have hgg := hg (2*j) (by omega) (by omega) hne
    have h2 : Nat.gcd (2*j) 2 = 2 := Nat.gcd_eq_right (dvd_mul_right 2 j)
    have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hI.1)
    simp only [F, hgg, h2, hf.even_coefficient, if_neg hjodd, Nat.cast_mul,
      Nat.cast_ofNat]
    field_simp [hj0] <;> ring
  rw [ht]
  ring

/-- The first increment sensitive to the unknown prime sign. -/
theorem signedVariance_prime_increment {f : ℕ → ℝ} (hf : DiagonalSignModel f)
    (p : ℕ) (hp : Nat.Prime p) (hp2 : 2 < p) :
    16 * (p : ℝ)^2 * (signedVariance f (2*p) - signedVariance f (2*p-1)) =
      1 + 2 * (p : ℝ) * f p * diagonalOddResponse f p := by
  have h := signedVariance_increment f (2*p) (by omega)
  rw [signedVariance_prime_row hf p hp hp2,
    hf.even_coefficient, if_neg (diagonal_prime_odd p hp hp2)] at h
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  push_cast at h
  rcases hf.prime_sign p hp with hs | hs
  · rw [hs] at h ⊢
    have h' : (16 : ℝ) * (p : ℝ)^2 *
        (signedVariance f (2*p) - signedVariance f (2*p-1)) =
        1 + 2 * (p : ℝ) * 1 * diagonalOddResponse f p := by
      calc
        _ = (12 * (2 * (p : ℝ))^2 *
            (signedVariance f (2*p) - signedVariance f (2*p-1))) / 3 := by ring
        _ = _ := by rw [h]; field_simp [hp0] <;> ring
    exact h'
  · rw [hs] at h ⊢
    calc
      _ = (12 * (2 * (p : ℝ))^2 *
          (signedVariance f (2*p) - signedVariance f (2*p-1))) / 3 := by ring
      _ = _ := by rw [h]; field_simp [hp0] <;> ring

/-- Explicit separation of the two predicted increments, expressed as
a nonzero response times the unknown sign. -/
theorem signedVariance_prime_increment_eq {f : ℕ → ℝ} (hf : DiagonalSignModel f)
    (p : ℕ) (hp : Nat.Prime p) (hp2 : 2 < p) :
    signedVariance f (2*p) - signedVariance f (2*p-1) =
      1 / (16 * (p : ℝ)^2) + f p * (diagonalOddResponse f p / (8 * (p : ℝ))) := by
  have h := signedVariance_prime_increment hf p hp hp2
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  calc
    _ = (1 + 2 * (p : ℝ) * f p * diagonalOddResponse f p) /
        (16 * (p : ℝ)^2) := by
      apply (eq_div_iff (by positivity : (16 : ℝ) * (p : ℝ)^2 ≠ 0)).2
      rw [mul_comm]
      exact h
    _ = _ := by field_simp [hp0] <;> ring

/-- If the lower-cutoff variance and the lower-index response are known,
one noisy observation at twice the prime determines its sign uniquely. -/
theorem signedVariance_prime_observation_unique {f : ℕ → ℝ}
    (hf : DiagonalSignModel f) (p : ℕ) (hp : Nat.Prime p) (hp2 : 2 < p)
    (x t : ℝ) (ht : t = 1 ∨ t = -1)
    (hx : |x - signedVariance f (2*p)| <
      |diagonalOddResponse f p / (8 * (p : ℝ))|)
    (hpred : |x - (signedVariance f (2*p-1) + 1 / (16 * (p : ℝ)^2) +
      t * (diagonalOddResponse f p / (8 * (p : ℝ))))| <
      |diagonalOddResponse f p / (8 * (p : ℝ))|) : t = f p := by
  have he := signedVariance_prime_increment_eq hf p hp hp2
  have hval : signedVariance f (2*p) =
      signedVariance f (2*p-1) + 1 / (16 * (p : ℝ)^2) +
        f p * (diagonalOddResponse f p / (8 * (p : ℝ))) := by linarith
  rw [hval] at hx
  exact diagonal_sign_response_unique _ _ _ _ _ ht (hf.prime_sign p hp) hpred hx


/-! ## Identifiability from sparse diagonal observations -/

/-- Agreement of the prime signs below a cutoff implies agreement of all
positive coefficients below that cutoff. -/
theorem DiagonalSignModel.agree_below {f g : ℕ → ℝ}
    (hf : DiagonalSignModel f) (hg : DiagonalSignModel g) (P : ℕ)
    (h : ∀ q : ℕ, Nat.Prime q → q < P → f q = g q) :
    ∀ n : ℕ, 0 < n → n < P → f n = g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hnP
    by_cases h1 : n = 1
    · subst n
      rw [hf.one, hg.one]
    by_cases hp : Nat.Prime n
    · exact h n hp hnP
    by_cases hs : Squarefree n
    · obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨m, hm⟩ := hqd
      have hm0 : 0 < m := by
        by_contra he
        have hmz : m = 0 := by omega
        simp [hmz] at hm
        omega
      have hmn : m < n := by
        rw [hm]
        have := Nat.mul_le_mul_right m hq.two_le
        omega
      have hqn : q ≤ n := Nat.le_of_dvd hn ⟨m, hm⟩
      have hc : Nat.Coprime q m :=
        Nat.coprime_of_squarefree_mul (hm ▸ hs)
      rw [hm, hf.multiplicative q m hc, hg.multiplicative q m hc,
        h q hq (by omega), ih m hmn hm0 (by omega)]
    · rw [hf.nonsquarefree n hs, hg.nonsquarefree n hs]

/-- Every composite predecessor of twice the target prime depends only
on earlier prime signs; the prime itself is the only possible large
prime factor of a prime predecessor. -/
theorem DiagonalSignModel.agree_composite_below_twice {f g : ℕ → ℝ}
    (hf : DiagonalSignModel f) (hg : DiagonalSignModel g) (P n : ℕ)
    (h : ∀ q : ℕ, Nat.Prime q → q < P → f q = g q)
    (hn : 0 < n) (hnP : n < 2*P) (hnprime : ¬ Nat.Prime n) :
    f n = g n := by
  by_cases h1 : n = 1
  · subst n
    rw [hf.one, hg.one]
  by_cases hs : Squarefree n
  · obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨m, hm⟩ := hqd
    have hm0 : 0 < m := by
      by_contra he
      have hmz : m = 0 := by omega
      simp [hmz] at hm
      omega
    have hm1 : m ≠ 1 := by
      intro he
      rw [he, mul_one] at hm
      exact hnprime (hm.symm ▸ hq)
    have hqP : q < P := by
      have hh := Nat.mul_le_mul_left q (show 2 ≤ m by omega)
      rw [← hm, mul_comm q 2] at hh
      omega
    have hmP : m < P := by
      have hh := Nat.mul_le_mul_right m hq.two_le
      rw [← hm] at hh
      omega
    have hc : Nat.Coprime q m :=
      Nat.coprime_of_squarefree_mul (hm ▸ hs)
    rw [hm, hf.multiplicative q m hc, hg.multiplicative q m hc,
      h q hq hqP, hf.agree_below hg P h m hm0 hmP]
  · rw [hf.nonsquarefree n hs, hg.nonsquarefree n hs]

private theorem diagonal_large_prime_square {f g : ℕ → ℝ}
    (hf : DiagonalSignModel f) (hg : DiagonalSignModel g)
    (q : ℕ) (hq : Nat.Prime q) : f q * f q = g q * g q := by
  rcases hf.prime_sign q hq with h | h <;>
    rcases hg.prime_sign q hq with h' | h' <;> rw [h, h'] <;> norm_num

/-- All variance observations below twice the next unknown prime are
independent of the as-yet unknown prime signs, not merely of a single
coefficient change. -/
theorem signedVariance_eq_of_earlier_prime_signs {f g : ℕ → ℝ}
    (hf : DiagonalSignModel f) (hg : DiagonalSignModel g) (P B : ℕ)
    (h : ∀ q : ℕ, Nat.Prime q → q < P → f q = g q)
    (hB : B < 2*P) :
    signedVariance f B = signedVariance g B := by
  have hag (d : ℕ) (hd : d ∈ Finset.Icc 1 B)
      (hx : ¬ (Nat.Prime d ∧ P ≤ d)) : f d = g d := by
    have hI := Finset.mem_Icc.mp hd
    by_cases hp : Nat.Prime d
    · exact h d hp (by
        by_contra hn
        exact hx ⟨hp, by omega⟩)
    · exact hf.agree_composite_below_twice hg P d h hI.1 (by omega) hp
  have hcop (q d : ℕ) (hq : Nat.Prime q) (hqP : P ≤ q)
      (hd : d ∈ Finset.Icc 1 B) (hne : d ≠ q) :
      Nat.gcd d q = 1 := by
    rw [general_gcd_prime d q hq,
      if_neg (diagonal_prime_not_dvd_of_lt_twice q d
        (Finset.mem_Icc.mp hd).1 (by
          have hdB := (Finset.mem_Icc.mp hd).2
          omega) hne)]
  rw [signedVariance_eq_kernel_sum, signedVariance_eq_kernel_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hiP : Nat.Prime i ∧ P ≤ i
  · by_cases he : j = i
    · subst j
      simp only [signedVarianceKernel, diagonal_large_prime_square hf hg i hiP.1]
    · have h1 := hcop i j hiP.1 hiP.2 hj he
      simp [signedVarianceKernel, Nat.gcd_comm i j, h1]
  · by_cases hjP : Nat.Prime j ∧ P ≤ j
    · have hne : i ≠ j := by
        intro he
        subst i
        exact hiP hjP
      simp [signedVarianceKernel, hcop j i hjP.1 hjP.2 hi hne]
    · simp only [signedVarianceKernel, hag i hi hiP, hag j hj hjP]

theorem diagonalOddResponse_eq_of_earlier_prime_signs {f g : ℕ → ℝ}
    (hf : DiagonalSignModel f) (hg : DiagonalSignModel g) (p : ℕ)
    (h : ∀ q : ℕ, Nat.Prime q → q < p → f q = g q) :
    diagonalOddResponse f p = diagonalOddResponse g p := by
  unfold diagonalOddResponse
  apply Finset.sum_congr rfl
  intro j hj
  have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
  have hjp : j < p := by omega
  rw [hf.agree_below hg p h j hI.1 hjp]

/-- A common noisy observation at twice the prime cannot be compatible
with two distinct signs once all earlier signs agree. -/
theorem signedVariance_prime_two_models_unique {f g : ℕ → ℝ}
    (hf : DiagonalSignModel f) (hg : DiagonalSignModel g)
    (p : ℕ) (hp : Nat.Prime p) (hp2 : 2 < p)
    (hprev : ∀ q : ℕ, Nat.Prime q → q < p → f q = g q)
    (x : ℝ)
    (hx : |x - signedVariance f (2*p)| <
      |diagonalOddResponse f p / (8 * (p : ℝ))|)
    (hy : |x - signedVariance g (2*p)| <
      |diagonalOddResponse g p / (8 * (p : ℝ))|) :
    f p = g p := by
  have hbase := signedVariance_eq_of_earlier_prime_signs hf hg p (2*p-1)
    hprev (by omega)
  have hresp := diagonalOddResponse_eq_of_earlier_prime_signs hf hg p hprev
  have he := signedVariance_prime_increment_eq hg p hp hp2
  have hval : signedVariance g (2*p) =
      signedVariance g (2*p-1) + 1 / (16 * (p : ℝ)^2) +
        g p * (diagonalOddResponse g p / (8 * (p : ℝ))) := by linarith
  rw [hval, ← hbase, ← hresp] at hy
  exact (signedVariance_prime_observation_unique hf p hp hp2 x (g p)
    (hg.prime_sign p hp) hx hy).symm

/-- Sparse diagonal observations identify all positive coefficients up
to N, with model-dependent strict half-gap error bounds on both models.
Only the values at twice an odd prime up to N are used. -/
theorem signedVariance_sparse_noisy_identifiability {f g : ℕ → ℝ}
    (hf : DiagonalSignModel f) (hg : DiagonalSignModel g)
    (N : ℕ) (x : ℕ → ℝ)
    (hx : ∀ p : ℕ, Nat.Prime p → 2 < p → p ≤ N →
      |x p - signedVariance f (2*p)| <
        |diagonalOddResponse f p / (8 * (p : ℝ))|)
    (hy : ∀ p : ℕ, Nat.Prime p → 2 < p → p ≤ N →
      |x p - signedVariance g (2*p)| <
        |diagonalOddResponse g p / (8 * (p : ℝ))|) :
    ∀ n : ℕ, 0 < n → n ≤ N → f n = g n := by
  have hprime : ∀ p : ℕ, Nat.Prime p → p ≤ N → f p = g p := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp hpN
      by_cases hp2 : p = 2
      · subst p
        rw [hf.two, hg.two]
      have hpgt : 2 < p := by have := hp.two_le; omega
      exact signedVariance_prime_two_models_unique hf hg p hp hpgt
        (fun q hq hqp => ih q hqp hq (by omega))
        (x p) (hx p hp hpgt hpN) (hy p hp hpgt hpN)
  intro n hn hnN
  exact hf.agree_below hg (N+1)
    (fun q hq hqN => hprime q hq (by omega)) n hn (by omega)

/-- Exact recovery from just one diagonal variance value per odd prime.
Neither model is assumed to be the Möbius function. -/
theorem signedVariance_sparse_exact_identifiability {f g : ℕ → ℝ}
    (hf : DiagonalSignModel f) (hg : DiagonalSignModel g) (N : ℕ)
    (h : ∀ p : ℕ, Nat.Prime p → 2 < p → p ≤ N →
      signedVariance f (2*p) = signedVariance g (2*p)) :
    ∀ n : ℕ, 0 < n → n ≤ N → f n = g n := by
  apply signedVariance_sparse_noisy_identifiability hf hg N
    (fun p => signedVariance f (2*p))
  · intro p hp hp2 hpN
    rw [sub_self, abs_zero]
    exact abs_pos.mpr (div_ne_zero (diagonalOddResponse_ne_zero hf p hp hp2)
      (by have := hp.pos; positivity))
  · intro p hp hp2 hpN
    rw [h p hp hp2 hpN, sub_self, abs_zero]
    exact abs_pos.mpr (div_ne_zero (diagonalOddResponse_ne_zero hg p hp hp2)
      (by have := hp.pos; positivity))


/-! ## Quantitative diagonal separation at a product of two primes -/

noncomputable def diagonalReciprocalSum (f : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (p-1), f j / (j : ℝ)

noncomputable def diagonalAuxResponse (f : ℕ → ℝ) (l p : ℕ) : ℝ :=
  diagonalReciprocalSum f p - f l / (l : ℝ)

/-- The two auxiliary responses cannot both be small: the inequality
is independent of the unknown assignment of prime signs. -/
theorem diagonalAuxResponse_pair_separation {f : ℕ → ℝ}
    (hf : DiagonalSignModel f) (u v p : ℕ)
    (hu : Nat.Prime u) (hv : Nat.Prime v) (huv : u < v) :
    1 / (u : ℝ) - 1 / (v : ℝ) ≤
      |diagonalAuxResponse f u p| + |diagonalAuxResponse f v p| := by
  have hu0 : 0 < (u : ℝ) := by exact_mod_cast hu.pos
  have hv0 : 0 < (v : ℝ) := by exact_mod_cast hv.pos
  have ha : 0 ≤ 1 / (u : ℝ) := by positivity
  have hb : 0 ≤ 1 / (v : ℝ) := by positivity
  have htri := abs_add_le (diagonalAuxResponse f v p) (-diagonalAuxResponse f u p)
  rw [abs_neg] at htri
  have he : diagonalAuxResponse f v p + -diagonalAuxResponse f u p =
      f u / (u : ℝ) - f v / (v : ℝ) := by
    unfold diagonalAuxResponse
    ring
  rw [he, add_comm |diagonalAuxResponse f v p|] at htri
  apply le_trans _ htri
  rcases hf.prime_sign u hu with hs | hs <;> rcases hf.prime_sign v hv with ht | ht
  · rw [hs, ht]
    exact le_abs_self _
  · rw [hs, ht, neg_div]
    linarith [le_abs_self (1 / (u : ℝ) - -(1 / (v : ℝ)))]
  · rw [hs, ht, neg_div]
    linarith [neg_le_abs (-(1 / (u : ℝ)) - 1 / (v : ℝ))]
  · rw [hs, ht, neg_div, neg_div]
    linarith [neg_le_abs (-(1 / (u : ℝ)) - -(1 / (v : ℝ)))]

/-- A prime pair with reciprocal gap greater than 1/(5p) provides a
response larger than 1/(10p), regardless of the previous signs. -/
theorem diagonalAuxResponse_exists_large {f : ℕ → ℝ}
    (hf : DiagonalSignModel f) (u v p : ℕ)
    (hu : Nat.Prime u) (hv : Nat.Prime v) (huv : u < v)
    (hp : 0 < p)
    (hgap : 1 / (5 * (p : ℝ)) < 1 / (u : ℝ) - 1 / (v : ℝ)) :
    ∃ l : ℕ, (l = u ∨ l = v) ∧
      1 / (10 * (p : ℝ)) < |diagonalAuxResponse f l p| := by
  have h := diagonalAuxResponse_pair_separation hf u v p hu hv huv
  have hscale : 1 / (5 * (p : ℝ)) = 2 * (1 / (10 * (p : ℝ))) := by ring
  rw [hscale] at hgap
  by_cases hu' : 1 / (10 * (p : ℝ)) < |diagonalAuxResponse f u p|
  · exact ⟨u, Or.inl rfl, hu'⟩
  · exact ⟨v, Or.inr rfl, by linarith⟩

private theorem diagonal_mul_prime_coefficient {f : ℕ → ℝ}
    (hf : DiagonalSignModel f) (l j : ℕ) (hl : Nat.Prime l) :
    f (l*j) = if l ∣ j then 0 else f l * f j := by
  by_cases hd : l ∣ j
  · rw [if_pos hd]
    apply hf.nonsquarefree
    intro hs
    exact (hl.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul hs)) hd
  · rw [if_neg hd, hf.multiplicative l j (hl.coprime_iff_not_dvd.mpr hd)]

private theorem diagonal_prime_not_dvd_prime_mul (l p j : ℕ)
    (hl : Nat.Prime l) (hp : Nat.Prime p) (hne : l ≠ p)
    (hj : 0 < j) (hjp : j < p) : ¬ p ∣ l*j := by
  intro hd
  rcases hp.dvd_mul.mp hd with hd | hd
  · rcases (Nat.dvd_prime hl).mp hd with he | he
    · exact hp.ne_one he
    · exact hne he.symm
  · exact (not_le_of_gt hjp) (Nat.le_of_dvd hj hd)

/-- Exact row at a product of two primes in the required range.
The two images isolate multiples of each prime; nonsquarefree
multiples make no contribution. -/
theorem signedVariance_prime_product_row {f : ℕ → ℝ}
    (hf : DiagonalSignModel f) (l p : ℕ)
    (hl : Nat.Prime l) (hp : Nat.Prime p) (hlp : l < p) (hpl : p < 2*l) :
    (∑ d ∈ Finset.Icc 1 (l*p-1),
      f d * (((Nat.gcd (l*p) d : ℝ)^2 - 1) / (d : ℝ))) =
      f l * (((l : ℝ)^2 - 1) / (l : ℝ)) * diagonalAuxResponse f l p +
      f p * (((p : ℝ)^2 - 1) / (p : ℝ)) * diagonalReciprocalSum f l := by
  classical
  let s := (Finset.Icc 1 (p-1)).erase l
  let t := Finset.Icc 1 (l-1)
  let A := s.image (fun j => l*j)
  let B := t.image (fun j => p*j)
  let F : ℕ → ℝ := fun d =>
    f d * (((Nat.gcd (l*p) d : ℝ)^2 - 1) / (d : ℝ))
  have hlpos := hl.pos
  have hppos := hp.pos
  have hne : l ≠ p := Nat.ne_of_lt hlp
  have hsI (j : ℕ) (hj : j ∈ s) : 0 < j ∧ j < p := by
    have h := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)
    exact ⟨h.1, by omega⟩
  have htI (j : ℕ) (hj : j ∈ t) : 0 < j ∧ j < l := by
    have h := Finset.mem_Icc.mp hj
    exact ⟨h.1, by omega⟩
  have hA (d : ℕ) (hd : d ∈ A) : l ∣ d ∧ ¬ p ∣ d := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
    exact ⟨dvd_mul_right l j, diagonal_prime_not_dvd_prime_mul l p j hl hp hne
      (hsI j hj).1 (hsI j hj).2⟩
  have hB (d : ℕ) (hd : d ∈ B) : p ∣ d ∧ ¬ l ∣ d := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
    exact ⟨dvd_mul_right p j, diagonal_prime_not_dvd_prime_mul p l j hp hl hne.symm
      (htI j hj).1 (htI j hj).2⟩
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr
    (fun d hd he => (hA d hd).2 (hB d he).1)
  have hsubset : A ∪ B ⊆ Finset.Icc 1 (l*p-1) := by
    intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
      have hh := Nat.mul_lt_mul_of_pos_left (hsI j hj).2 hlpos
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hlpos (hsI j hj).1, by omega⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
      have hh := Nat.mul_lt_mul_of_pos_left (htI j hj).2 hppos
      rw [mul_comm p l] at hh
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hppos (htI j hj).1, by omega⟩
  have hsum : (∑ d ∈ A ∪ B, F d) = ∑ d ∈ Finset.Icc 1 (l*p-1), F d := by
    apply Finset.sum_subset hsubset
    intro d hd hnot
    have hI := Finset.mem_Icc.mp hd
    have hdlt : d < l*p := by omega
    by_cases hld : l ∣ d
    · obtain ⟨j, rfl⟩ := hld
      have hj0 : 0 < j := by
        by_contra he
        have hz : j = 0 := by omega
        simp [hz] at hI
      have hjp : j < p := by
        by_contra he
        have hh := Nat.mul_le_mul_left l (show p ≤ j by omega)
        omega
      have hjl : j = l := by
        by_contra he
        have hjs : j ∈ s := Finset.mem_erase.mpr
          ⟨he, Finset.mem_Icc.mpr ⟨hj0, by omega⟩⟩
        have hmem : l*j ∈ A := Finset.mem_image.mpr ⟨j, hjs, rfl⟩
        exact hnot (Finset.mem_union.mpr (Or.inl hmem))
      subst j
      simp [F, diagonal_mul_prime_coefficient hf l l hl]
    · by_cases hpd : p ∣ d
      · obtain ⟨j, rfl⟩ := hpd
        have hj0 : 0 < j := by
          by_contra he
          have hz : j = 0 := by omega
          simp [hz] at hI
        have hjl : j < l := by
          by_contra he
          have hh := Nat.mul_le_mul_left p (show l ≤ j by omega)
          rw [mul_comm p l] at hh
          omega
        have hjt : j ∈ t := Finset.mem_Icc.mpr ⟨hj0, by omega⟩
        have hmem : p*j ∈ B := Finset.mem_image.mpr ⟨j, hjt, rfl⟩
        exact False.elim (hnot (Finset.mem_union.mpr (Or.inr hmem)))
      · have hg : Nat.gcd (l*p) d = 1 := by
          rw [Nat.gcd_comm (l*p) d, general_gcd_remove_prime d l p hp hpd,
            general_gcd_prime d l hl, if_neg hld]
        simp [F, hg]
  have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hls : (∑ j ∈ s, f j / (j : ℝ)) = diagonalAuxResponse f l p := by
    have hm : l ∈ Finset.Icc 1 (p-1) := Finset.mem_Icc.mpr ⟨hlpos, by omega⟩
    have he := Finset.sum_erase_add (s := Finset.Icc 1 (p-1))
      (f := fun j => f j / (j : ℝ)) hm
    unfold diagonalAuxResponse diagonalReciprocalSum
    change (∑ j ∈ s, f j / (j : ℝ)) + f l / (l : ℝ) = _ at he
    linarith
  have hAsum : (∑ d ∈ A, F d) =
      f l * (((l : ℝ)^2 - 1) / (l : ℝ)) * diagonalAuxResponse f l p := by
    rw [← hls]
    unfold A
    rw [Finset.sum_image (by
      intro i hi j hj hij
      change l*i = l*j at hij
      exact Nat.eq_of_mul_eq_mul_left hlpos hij), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjI := hsI j hj
    have hjl : ¬ l ∣ j := diagonal_prime_not_dvd_of_lt_twice l j hjI.1
      (by omega) (Finset.ne_of_mem_erase hj)
    have hpd := diagonal_prime_not_dvd_prime_mul l p j hl hp hne hjI.1 hjI.2
    have hg : Nat.gcd (l*p) (l*j) = l := by
      rw [Nat.gcd_comm (l*p) (l*j), general_gcd_remove_prime (l*j) l p hp hpd]
      exact Nat.gcd_eq_right (dvd_mul_right l j)
    have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hjI.1)
    simp only [F, hg, diagonal_mul_prime_coefficient hf l j hl, if_neg hjl, Nat.cast_mul]
    field_simp [hl0, hj0] <;> ring
  have hBsum : (∑ d ∈ B, F d) =
      f p * (((p : ℝ)^2 - 1) / (p : ℝ)) * diagonalReciprocalSum f l := by
    unfold B diagonalReciprocalSum
    change (∑ d ∈ t.image (fun j => p*j), F d) = _ * ∑ j ∈ t, f j / (j : ℝ)
    rw [Finset.sum_image (by
      intro i hi j hj hij
      change p*i = p*j at hij
      exact Nat.eq_of_mul_eq_mul_left hppos hij), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjI := htI j hj
    have hjp : ¬ p ∣ j := fun hd => (not_le_of_gt (show j < p by omega))
      (Nat.le_of_dvd hjI.1 hd)
    have hld := diagonal_prime_not_dvd_prime_mul p l j hp hl hne.symm hjI.1 hjI.2
    have hg : Nat.gcd (l*p) (p*j) = p := by
      rw [Nat.gcd_comm (l*p) (p*j), mul_comm l p,
        general_gcd_remove_prime (p*j) p l hl hld]
      exact Nat.gcd_eq_right (dvd_mul_right p j)
    have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hjI.1)
    simp only [F, hg, diagonal_mul_prime_coefficient hf p j hp, if_neg hjp, Nat.cast_mul]
    field_simp [hp0, hj0] <;> ring
  change (∑ d ∈ Finset.Icc 1 (l*p-1), F d) = _
  rw [← hsum, Finset.sum_union hdisj, hAsum, hBsum]

/-- At the auxiliary product cutoff the increment is affine in the
next unknown prime sign. All other terms involve earlier signs. -/
theorem signedVariance_prime_product_increment {f : ℕ → ℝ}
    (hf : DiagonalSignModel f) (l p : ℕ)
    (hl : Nat.Prime l) (hp : Nat.Prime p) (hlp : l < p) (hpl : p < 2*l) :
    12 * (l : ℝ)^2 * (p : ℝ)^2 *
      (signedVariance f (l*p) - signedVariance f (l*p-1)) =
      (l : ℝ)^2 * (p : ℝ)^2 - 1 +
      2 * (p : ℝ) * ((l : ℝ)^2 - 1) * f p * diagonalAuxResponse f l p +
      2 * (l : ℝ) * ((p : ℝ)^2 - 1) * f l * diagonalReciprocalSum f l := by
  have h := signedVariance_increment f (l*p) (Nat.mul_pos hl.pos hp.pos)
  rw [signedVariance_prime_product_row hf l p hl hp hlp hpl,
    hf.multiplicative l p ((Nat.coprime_primes hl hp).mpr (Nat.ne_of_lt hlp))] at h
  push_cast at h
  have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hls : f l ^ 2 = 1 := by
    rcases hf.prime_sign l hl with he | he <;> rw [he] <;> norm_num
  have hps : f p ^ 2 = 1 := by
    rcases hf.prime_sign p hp with he | he <;> rw [he] <;> norm_num
  calc
    _ = 12 * ((l : ℝ) * (p : ℝ))^2 *
        (signedVariance f (l*p) - signedVariance f (l*p-1)) := by ring
    _ = _ := by
      rw [h]
      rcases hf.prime_sign l hl with he | he <;>
        rcases hf.prime_sign p hp with he' | he' <;>
        rw [he, he'] <;> field_simp [hl0, hp0] <;> ring


/-! ## Quantitative separation of two compatible diagonal models -/

theorem diagonalReciprocalSum_eq_of_earlier_prime_signs {f g : ℕ → ℝ}
    (hf : DiagonalSignModel f) (hg : DiagonalSignModel g) (p t : ℕ)
    (ht : t ≤ p) (h : ∀ q : ℕ, Nat.Prime q → q < p → f q = g q) :
    diagonalReciprocalSum f t = diagonalReciprocalSum g t := by
  unfold diagonalReciprocalSum
  apply Finset.sum_congr rfl
  intro j hj
  have hI := Finset.mem_Icc.mp hj
  rw [hf.agree_below hg p h j hI.1 (by omega)]

theorem diagonalAuxResponse_eq_of_earlier_prime_signs {f g : ℕ → ℝ}
    (hf : DiagonalSignModel f) (hg : DiagonalSignModel g) (l p : ℕ)
    (hl : Nat.Prime l) (hlp : l < p)
    (h : ∀ q : ℕ, Nat.Prime q → q < p → f q = g q) :
    diagonalAuxResponse f l p = diagonalAuxResponse g l p := by
  unfold diagonalAuxResponse
  rw [diagonalReciprocalSum_eq_of_earlier_prime_signs hf hg p p le_rfl h, h l hl hlp]

/-- Difference of product-cutoff increments for models agreeing at earlier
primes; all terms other than the target sign cancel. -/
theorem signedVariance_prime_product_difference {f g : ℕ → ℝ}
    (hf : DiagonalSignModel f) (hg : DiagonalSignModel g) (l p : ℕ)
    (hl : Nat.Prime l) (hp : Nat.Prime p) (hlp : l < p) (hpl : p < 2*l)
    (hprev : ∀ q : ℕ, Nat.Prime q → q < p → f q = g q) :
    (signedVariance f (l*p) - signedVariance f (l*p-1)) -
      (signedVariance g (l*p) - signedVariance g (l*p-1)) =
      (((l : ℝ)^2 - 1) / (6 * (l : ℝ)^2 * (p : ℝ))) *
        (f p - g p) * diagonalAuxResponse f l p := by
  have h1 := signedVariance_prime_product_increment hf l p hl hp hlp hpl
  have h2 := signedVariance_prime_product_increment hg l p hl hp hlp hpl
  rw [← hprev l hl hlp,
    ← diagonalReciprocalSum_eq_of_earlier_prime_signs hf hg p l (le_of_lt hlp) hprev,
    ← diagonalAuxResponse_eq_of_earlier_prime_signs hf hg l p hl hlp hprev] at h2
  have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  calc
    _ = (2 * (p : ℝ) * ((l : ℝ)^2 - 1) *
        (f p - g p) * diagonalAuxResponse f l p) /
        (12 * (l : ℝ)^2 * (p : ℝ)^2) := by
      apply (eq_div_iff (by positivity : 12 * (l : ℝ)^2 * (p : ℝ)^2 ≠ 0)).2
      linear_combination h1 - h2
    _ = _ := by field_simp [hl0, hp0] <;> ring

/-- A large auxiliary response produces a strict gap greater than
1/(40 p²) between the two possible increments. -/
theorem signedVariance_prime_product_gap {f g : ℕ → ℝ}
    (hf : DiagonalSignModel f) (hg : DiagonalSignModel g) (l p : ℕ)
    (hl : Nat.Prime l) (hp : Nat.Prime p) (hlp : l < p) (hpl : p < 2*l)
    (hprev : ∀ q : ℕ, Nat.Prime q → q < p → f q = g q)
    (hne : f p ≠ g p)
    (hlarge : 1 / (10 * (p : ℝ)) < |diagonalAuxResponse f l p|) :
    1 / (40 * (p : ℝ)^2) <
      |(signedVariance f (l*p) - signedVariance f (l*p-1)) -
        (signedVariance g (l*p) - signedVariance g (l*p-1))| := by
  have hlpos : 0 < (l : ℝ) := by exact_mod_cast hl.pos
  have hppos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl.two_le
  have hls : (4 : ℝ) ≤ (l : ℝ)^2 := by nlinarith
  have hnum : 0 ≤ (l : ℝ)^2 - 1 := by linarith
  have hsign : |f p - g p| = 2 := by
    rcases hf.prime_sign p hp with h | h <;> rcases hg.prime_sign p hp with h' | h'
    · exact False.elim (hne (h.trans h'.symm))
    · rw [h, h']; norm_num
    · rw [h, h']; norm_num
    · exact False.elim (hne (h.trans h'.symm))
  rw [signedVariance_prime_product_difference hf hg l p hl hp hlp hpl hprev,
    abs_mul, abs_mul, hsign, abs_of_nonneg (div_nonneg hnum (by positivity))]
  have hfactor : 1 / (4 * (p : ℝ)) ≤
      ((l : ℝ)^2 - 1) / (3 * (l : ℝ)^2 * (p : ℝ)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hh := mul_nonneg (show 0 ≤ (l : ℝ)^2 - 4 by linarith) hppos.le
    nlinarith
  calc
    _ = (1 / (4 * (p : ℝ))) * (1 / (10 * (p : ℝ))) := by ring
    _ < (1 / (4 * (p : ℝ))) * |diagonalAuxResponse f l p| :=
      mul_lt_mul_of_pos_left hlarge (by positivity)
    _ ≤ (((l : ℝ)^2 - 1) / (3 * (l : ℝ)^2 * (p : ℝ))) *
        |diagonalAuxResponse f l p| :=
      mul_le_mul_of_nonneg_right hfactor (abs_nonneg _)
    _ = _ := by ring

/-- With an appropriate pair of auxiliary primes, observations bounded by
1/(160 N²) separate distinct signs at p ≤ N. Only the two neighboring
cutoffs for each of the two auxiliary products are used. -/
theorem signedVariance_auxiliary_pair_noisy_unique {f g : ℕ → ℝ}
    (hf : DiagonalSignModel f) (hg : DiagonalSignModel g) (u v p N : ℕ)
    (hu : Nat.Prime u) (hv : Nat.Prime v) (hp : Nat.Prime p)
    (huv : u < v) (hvp : v < p) (hpu : p < 2*u) (hpN : p ≤ N)
    (hgap : 1 / (5 * (p : ℝ)) < 1 / (u : ℝ) - 1 / (v : ℝ))
    (hprev : ∀ q : ℕ, Nat.Prime q → q < p → f q = g q)
    (x : ℕ → ℝ)
    (hx : ∀ B : ℕ, B ≤ N^2 →
      |x B - signedVariance f B| < 1 / (160 * (N : ℝ)^2))
    (hy : ∀ B : ℕ, B ≤ N^2 →
      |x B - signedVariance g B| < 1 / (160 * (N : ℝ)^2)) :
    f p = g p := by
  by_contra hne
  obtain ⟨l, hlcase, hlarge⟩ :=
    diagonalAuxResponse_exists_large hf u v p hu hv huv hp.pos hgap
  have hl : Nat.Prime l := by
    rcases hlcase with h | h
    · simpa [h] using hu
    · simpa [h] using hv
  have hlp : l < p := by rcases hlcase with h | h <;> omega
  have hpl : p < 2*l := by rcases hlcase with h | h <;> omega
  have hprod : l*p ≤ N^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) hpN
  have hpred : l*p-1 ≤ N^2 := by omega
  have he := signedVariance_prime_product_gap hf hg l p hl hp hlp hpl hprev hne hlarge
  have h1 := abs_lt.mp (hx (l*p) hprod)
  have h2 := abs_lt.mp (hx (l*p-1) hpred)
  have h3 := abs_lt.mp (hy (l*p) hprod)
  have h4 := abs_lt.mp (hy (l*p-1) hpred)
  have hscale : 1 / (40 * (N : ℝ)^2) = 4 * (1 / (160 * (N : ℝ)^2)) := by ring
  have hbound :
      |(signedVariance f (l*p) - signedVariance f (l*p-1)) -
        (signedVariance g (l*p) - signedVariance g (l*p-1))| <
        1 / (40 * (N : ℝ)^2) := by
    rw [hscale]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hppos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le hp.pos hpN)
  have hpN' : (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hpN
  have hmon : 1 / (40 * (N : ℝ)^2) ≤ 1 / (40 * (p : ℝ)^2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith
  exact (not_lt_of_ge hmon) (lt_trans he hbound)

/-! ## A diagonal-data reconstruction operator and its ideal spectrum -/

/-- Compatibility uses only the supplied observations and the unknown-sign
model. It does not assume the Möbius function or any prime signs except two. -/
def DiagonalCompatible (x : ℕ → ℝ) (N : ℕ) (f : ℕ → ℝ) : Prop :=
  DiagonalSignModel f ∧
    ∀ p : ℕ, Nat.Prime p → 2 < p → p ≤ N →
      |x p - signedVariance f (2*p)| <
        |diagonalOddResponse f p / (8 * (p : ℝ))|

/-- Noncomputable finite-data inverse, defined by the admissible model
constraint. Uniqueness on the requested positive range is proved below.
The value at zero is fixed to zero as a convention for Dirichlet series. -/
noncomputable def diagonalDecode (x : ℕ → ℝ) (N n : ℕ) : ℝ := by
  classical
  exact if n = 0 then 0 else
    if h : ∃ f : ℕ → ℝ, DiagonalCompatible x N f then
      Classical.choose h n
    else 0

theorem diagonalDecode_eq_of_compatible {x f : ℕ → ℝ} (N n : ℕ)
    (hf : DiagonalCompatible x N f) (hn : 0 < n) (hnN : n ≤ N) :
    diagonalDecode x N n = f n := by
  classical
  have he : ∃ g : ℕ → ℝ, DiagonalCompatible x N g := ⟨f, hf⟩
  unfold diagonalDecode
  rw [if_neg (Nat.ne_of_gt hn), dif_pos he]
  have hg := Classical.choose_spec he
  exact signedVariance_sparse_noisy_identifiability hg.1 hf.1 N x hg.2 hf.2 n hn hnN

/-- The infinite decoded sequence uses only the finite prefix needed
for each coefficient. -/
noncomputable def diagonalDecodedSequence (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  diagonalDecode x n n

theorem moebiusReal_diagonalSignModel : DiagonalSignModel moebiusReal := by
  refine ⟨?_, general_moebius_prime 2 Nat.prime_two, ?_, ?_, ?_⟩
  · rw [moebiusReal_eq_int_cast]
    simp
  · intro m n hc
    simp only [moebiusReal_eq_int_cast]
    exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc
  · intro p hp
    exact Or.inr (general_moebius_prime p hp)
  · exact general_moebius_non_squarefree

/-- Exact observations are compatible with their generating model. -/
theorem diagonalCompatible_exact {f : ℕ → ℝ} (hf : DiagonalSignModel f) (N : ℕ) :
    DiagonalCompatible (fun p => signedVariance f (2*p)) N f := by
  refine ⟨hf, ?_⟩
  intro p hp hp2 hpN
  rw [sub_self, abs_zero]
  exact abs_pos.mpr (div_ne_zero (diagonalOddResponse_ne_zero hf p hp hp2)
    (by have := hp.pos; positivity))

theorem diagonalDecodedSequence_eq_moebius (x : ℕ → ℝ)
    (hx : ∀ N : ℕ, DiagonalCompatible x N moebiusReal) :
    diagonalDecodedSequence x = moebiusReal := by
  funext n
  by_cases hn : n = 0
  · subst n
    simp [diagonalDecodedSequence, diagonalDecode, moebiusReal_eq_int_cast]
  · exact diagonalDecode_eq_of_compatible n n (hx n) (Nat.pos_of_ne_zero hn) le_rfl

/-- The data-derived sequence, not a supplied arithmetic coefficient
sequence, has the full reciprocal-zeta Dirichlet series. -/
theorem diagonalDecodedSequence_hasSum (x : ℕ → ℝ)
    (hx : ∀ N : ℕ, DiagonalCompatible x N moebiusReal)
    (z : ℂ) (hz : 1/2 < z.re) :
    LSeriesHasSum (fun n => (diagonalDecodedSequence x n : ℂ)) (2*z)
      (1 / riemannZeta (2*z)) := by
  rw [diagonalDecodedSequence_eq_moebius x hx]
  have hs : 1 < (2*z).re := by
    rw [two_mul, Complex.add_re]
    linarith
  have hseq : (fun n => (moebiusReal n : ℂ)) =
      (fun n => (ArithmeticFunction.moebius n : ℂ)) := by
    funext n
    simp only [moebiusReal_eq_int_cast, Complex.ofReal_intCast]
  rw [hseq]
  have hm := ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  have hprod := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at hprod
  have he : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) (2*z) =
      1 / riemannZeta (2*z) := by
    apply (eq_div_iff (riemannZeta_ne_zero_of_one_lt_re hs)).2
    rw [mul_comm]
    exact hprod
  rw [← he]
  exact hm.LSeriesHasSum

/-- A unitary data-to-spectrum statement. The same inverse is valid for
all admissible signs; compatible Möbius observations determine a series
with a global meromorphic continuation and exact zero and pole orders.
No finite zero-counting or effective complexity claim is made. -/
theorem ideal_zeta_spectrometer (x : ℕ → ℝ)
    (hx : ∀ N : ℕ, DiagonalCompatible x N moebiusReal) :
    (∀ (y f : ℕ → ℝ) (N n : ℕ), DiagonalCompatible y N f →
      0 < n → n ≤ N → diagonalDecode y N n = f n) ∧
    diagonalDecodedSequence x = moebiusReal ∧
    ∃ H Z : ℂ → ℂ,
      (∀ z : ℂ, 1/2 < z.re →
        LSeriesHasSum (fun n => (diagonalDecodedSequence x n : ℂ)) (2*z) (H z)) ∧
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
            analyticOrderAt riemannZeta (2*z) = m)) := by
  refine ⟨fun y f N n hf hn hnN => diagonalDecode_eq_of_compatible N n hf hn hnN,
    diagonalDecodedSequence_eq_moebius x hx, ?_⟩
  have hfactor (z : ℂ) : generalCalibratedEulerFactor 0 z = 1 := by
    have he : Finset.Icc 1 (0 : ℕ) = ∅ := by decide
    simp [generalCalibratedEulerFactor, he]
  obtain ⟨_, _, _, _, _, _, hrecip, han, hhalf, _, hzeros, hpoles⟩ :=
    general_arithmetic_spectrograph
  refine ⟨generalCalibratedContinuation 0, generalCalibratedZeroFunction 0,
    ?_, ?_, fun _ => rfl, han 0, ?_, hzeros 0, hpoles 0⟩
  · intro z hz
    have hs : 1 < (2*z).re := by
      rw [two_mul, Complex.add_re]
      linarith
    have hne : 2*z ≠ 1 := by
      intro he
      rw [he, Complex.one_re] at hs
      exact (lt_irrefl _ hs)
    rw [hrecip 0 z hne, hfactor, one_mul]
    exact diagonalDecodedSequence_hasSum x hx z hz
  · intro z hz
    rw [hrecip 0 z hz, hfactor, one_mul]
  · rw [hhalf]
    have he : Finset.Icc 1 (0 : ℕ) = ∅ := by decide
    simp [he]


/-! ## Explicit sequential sign reconstruction -/

/-- Completion of a prime-sign assignment using finite products, with
zero on nonsquarefree indices. This is independent of Möbius data. -/
noncomputable def diagonalSignCompletion (s : ℕ → ℝ) (n : ℕ) : ℝ :=
  if Squarefree n then ∏ q ∈ n.primeFactors, s q else 0

theorem diagonalSignCompletion_prime (s : ℕ → ℝ) (p : ℕ) (hp : Nat.Prime p) :
    diagonalSignCompletion s p = s p := by
  simp [diagonalSignCompletion, hp.squarefree, hp.primeFactors]

theorem diagonalSignCompletion_model (s : ℕ → ℝ) (h2 : s 2 = -1)
    (hs : ∀ q : ℕ, s q = 1 ∨ s q = -1) :
    DiagonalSignModel (diagonalSignCompletion s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [diagonalSignCompletion]
  · rw [diagonalSignCompletion_prime s 2 Nat.prime_two, h2]
  · intro m n hc
    unfold diagonalSignCompletion
    by_cases hm : Squarefree m <;> by_cases hn : Squarefree n
    · have hmn : Squarefree (m*n) := (Nat.squarefree_mul hc).2 ⟨hm, hn⟩
      simp only [hm, hn, hmn, if_true]
      rw [hc.primeFactors_mul, Finset.prod_union hc.disjoint_primeFactors]
    · have hmn : ¬ Squarefree (m*n) := fun h => hn ((Nat.squarefree_mul hc).1 h).2
      simp [hm, hn, hmn]
    · have hmn : ¬ Squarefree (m*n) := fun h => hm ((Nat.squarefree_mul hc).1 h).1
      simp [hm, hn, hmn]
    · have hmn : ¬ Squarefree (m*n) := fun h => hm ((Nat.squarefree_mul hc).1 h).1
      simp [hm, hn, hmn]
  · intro p hp
    rw [diagonalSignCompletion_prime s p hp]
    exact hs p
  · intro n hn
    simp [diagonalSignCompletion, hn]

/-- Deterministic two-way comparison. A tie is assigned the positive
sign; strict half-gap observations never create a wrong tie. -/
noncomputable def diagonalNearestSign (x base response : ℝ) : ℝ :=
  if |x - (base + (1 : ℝ)*response)| ≤ |x - (base + (-1 : ℝ)*response)|
  then 1 else -1

theorem diagonalNearestSign_values (x base response : ℝ) :
    diagonalNearestSign x base response = 1 ∨
      diagonalNearestSign x base response = -1 := by
  unfold diagonalNearestSign
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem diagonalNearestSign_correct (x base response t : ℝ)
    (ht : t = 1 ∨ t = -1)
    (hx : |x - (base+t*response)| < |response|) :
    diagonalNearestSign x base response = t := by
  apply diagonal_sign_response_unique base response x _ t
    (diagonalNearestSign_values x base response) ht _ hx
  unfold diagonalNearestSign
  split
  · rename_i h
    rcases ht with ht | ht
    · simpa only [ht] using hx
    · rw [ht] at hx
      exact lt_of_le_of_lt h hx
  · rename_i h
    rcases ht with ht | ht
    · rw [ht] at hx
      exact lt_trans (lt_of_not_ge h) hx
    · simpa only [ht] using hx

/-- Predict the next sign from the previous finite prefix, filling
unprocessed prime signs arbitrarily. No supplied true sign is used. -/
noncomputable def diagonalPredictSign (x : ℕ → ℝ) (p : ℕ) (s : ℕ → ℝ) : ℝ :=
  diagonalNearestSign (x p)
    (signedVariance (diagonalSignCompletion s) (2*p-1) + 1 / (16 * (p : ℝ)^2))
    (diagonalOddResponse (diagonalSignCompletion s) p / (8 * (p : ℝ)))

noncomputable def diagonalGreedyStep (x : ℕ → ℝ) (p : ℕ) (s : ℕ → ℝ) : ℕ → ℝ :=
  fun q => if Nat.Prime p ∧ 2 < p ∧ q = p then diagonalPredictSign x p s else s q

/-- Explicit recursion through the integer cutoff. Only odd prime
steps update the assignment, and each reads just one observation. -/
noncomputable def diagonalGreedySigns (x : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun q => if q = 2 then -1 else 1
  | n+1 => diagonalGreedyStep x (n+1) (diagonalGreedySigns x n)

theorem diagonalGreedySigns_two (x : ℕ → ℝ) (N : ℕ) :
    diagonalGreedySigns x N 2 = -1 := by
  induction N with
  | zero => simp [diagonalGreedySigns]
  | succ n ih =>
    rw [diagonalGreedySigns, diagonalGreedyStep]
    have h : ¬ (Nat.Prime (n+1) ∧ 2 < n+1 ∧ 2 = n+1) := by omega
    rw [if_neg h]
    exact ih

theorem diagonalGreedySigns_values (x : ℕ → ℝ) (N q : ℕ) :
    diagonalGreedySigns x N q = 1 ∨ diagonalGreedySigns x N q = -1 := by
  induction N with
  | zero =>
    simp only [diagonalGreedySigns]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  | succ n ih =>
    rw [diagonalGreedySigns, diagonalGreedyStep]
    split
    · exact diagonalNearestSign_values _ _ _
    · exact ih

/-- Every reconstructed prefix is completed to a valid sign model. -/
theorem diagonalGreedyCompletion_model (x : ℕ → ℝ) (N : ℕ) :
    DiagonalSignModel (diagonalSignCompletion (diagonalGreedySigns x N)) :=
  diagonalSignCompletion_model _ (diagonalGreedySigns_two x N)
    (diagonalGreedySigns_values x N)

/-- The predictor is correct whenever the earlier signs are correct and
the observation of the next prime is within its strict half gap. -/
theorem diagonalPredictSign_correct {x f : ℕ → ℝ} (hf : DiagonalSignModel f)
    (p : ℕ) (hp : Nat.Prime p) (hp2 : 2 < p) (s : ℕ → ℝ)
    (hs2 : s 2 = -1) (hs : ∀ q : ℕ, s q = 1 ∨ s q = -1)
    (hprev : ∀ q : ℕ, Nat.Prime q → q < p → s q = f q)
    (hx : |x p - signedVariance f (2*p)| <
      |diagonalOddResponse f p / (8 * (p : ℝ))|) :
    diagonalPredictSign x p s = f p := by
  have hm := diagonalSignCompletion_model s hs2 hs
  have hag : ∀ q : ℕ, Nat.Prime q → q < p → diagonalSignCompletion s q = f q := by
    intro q hq hqp
    rw [diagonalSignCompletion_prime s q hq, hprev q hq hqp]
  have hb := signedVariance_eq_of_earlier_prime_signs hm hf p (2*p-1) hag (by omega)
  have hr := diagonalOddResponse_eq_of_earlier_prime_signs hm hf p hag
  have he := signedVariance_prime_increment_eq hf p hp hp2
  have hval : signedVariance f (2*p) =
      signedVariance f (2*p-1) + 1 / (16 * (p : ℝ)^2) +
        f p * (diagonalOddResponse f p / (8 * (p : ℝ))) := by linarith
  unfold diagonalPredictSign
  rw [hb, hr]
  apply diagonalNearestSign_correct _ _ _ _ (hf.prime_sign p hp)
  simpa only [hval] using hx

theorem diagonalGreedySigns_correct {x f : ℕ → ℝ} (N : ℕ)
    (hf : DiagonalCompatible x N f) :
    ∀ q : ℕ, Nat.Prime q → q ≤ N → diagonalGreedySigns x N q = f q := by
  induction N with
  | zero =>
    intro q hq hqN
    have := hq.pos
    omega
  | succ n ih =>
    have hsmall : DiagonalCompatible x n f :=
      ⟨hf.1, fun p hp hp2 hpN => hf.2 p hp hp2 (by omega)⟩
    intro q hq hqN
    by_cases he : q = n+1
    · subst q
      by_cases h2 : n+1 = 2
      · rw [h2, diagonalGreedySigns_two, hf.1.two]
      · have hp2 : 2 < n+1 := by have := hq.two_le; omega
        rw [diagonalGreedySigns, diagonalGreedyStep, if_pos ⟨hq, hp2, rfl⟩]
        exact diagonalPredictSign_correct hf.1 (n+1) hq hp2 _
          (diagonalGreedySigns_two x n) (diagonalGreedySigns_values x n)
          (fun p hp hpn => ih hsmall p hp (by omega))
          (hf.2 (n+1) hq hp2 le_rfl)
    · rw [diagonalGreedySigns, diagonalGreedyStep, if_neg (by
        intro h
        exact he h.2.2)]
      exact ih hsmall q hq (by omega)

/-- Explicit finite inverse: complete the sign prefix through N, then
read the coefficient at n. The definition contains no model selection. -/
noncomputable def diagonalGreedyDecode (x : ℕ → ℝ) (N n : ℕ) : ℝ :=
  diagonalSignCompletion (diagonalGreedySigns x N) n

theorem diagonalGreedyDecode_correct {x f : ℕ → ℝ} (N n : ℕ)
    (hf : DiagonalCompatible x N f) (hn : 0 < n) (hnN : n ≤ N) :
    diagonalGreedyDecode x N n = f n := by
  unfold diagonalGreedyDecode
  apply (diagonalGreedyCompletion_model x N).agree_below hf.1 (N+1) _ n hn (by omega)
  intro q hq hqN
  rw [diagonalSignCompletion_prime _ q hq,
    diagonalGreedySigns_correct N hf q hq (by omega)]

/-- The explicit recursion agrees with the existential inverse on every
compatible finite input. -/
theorem diagonalGreedyDecode_eq_decode {x f : ℕ → ℝ} (N n : ℕ)
    (hf : DiagonalCompatible x N f) (hn : 0 < n) (hnN : n ≤ N) :
    diagonalGreedyDecode x N n = diagonalDecode x N n := by
  rw [diagonalGreedyDecode_correct N n hf hn hnN, diagonalDecode_eq_of_compatible N n hf hn hnN]


/-! ## Executable rational realization of the explicit inverse -/

/-- Rational completion of the known prime signs. -/
def rationalDiagonalCompletion (s : ℕ → ℚ) (n : ℕ) : ℚ :=
  if Squarefree n then ∏ q ∈ n.primeFactors, s q else 0

/-- The finite covariance kernel avoids enumerating a factorial period. -/
def rationalDiagonalVariance (f : ℕ → ℚ) (B : ℕ) : ℚ :=
  ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc 1 B,
    (f i * f j) * (((Nat.gcd i j : ℚ)^2 - 1) / (12 * (i : ℚ) * (j : ℚ)))

def rationalDiagonalOddResponse (f : ℕ → ℚ) (p : ℕ) : ℚ :=
  ∑ j ∈ (Finset.Icc 1 (p-1)).filter (fun j => ¬ 2 ∣ j), f j / (j : ℚ)

def rationalDiagonalNearestSign (x base response : ℚ) : ℚ :=
  if |x - (base + (1 : ℚ)*response)| ≤ |x - (base + (-1 : ℚ)*response)|
  then 1 else -1

def rationalDiagonalPredictSign (x : ℕ → ℚ) (p : ℕ) (s : ℕ → ℚ) : ℚ :=
  rationalDiagonalNearestSign (x p)
    (rationalDiagonalVariance (rationalDiagonalCompletion s) (2*p-1) +
      1 / (16 * (p : ℚ)^2))
    (rationalDiagonalOddResponse (rationalDiagonalCompletion s) p / (8 * (p : ℚ)))

def rationalDiagonalGreedyStep (x : ℕ → ℚ) (p : ℕ) (s : ℕ → ℚ) : ℕ → ℚ :=
  fun q => if Nat.Prime p ∧ 2 < p ∧ q = p then rationalDiagonalPredictSign x p s else s q

def rationalDiagonalGreedySigns (x : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0 => fun q => if q = 2 then -1 else 1
  | n+1 => rationalDiagonalGreedyStep x (n+1) (rationalDiagonalGreedySigns x n)

def rationalDiagonalDecode (x : ℕ → ℚ) (N n : ℕ) : ℚ :=
  rationalDiagonalCompletion (rationalDiagonalGreedySigns x N) n

theorem rationalDiagonalCompletion_cast (s : ℕ → ℚ) (n : ℕ) :
    (rationalDiagonalCompletion s n : ℝ) =
      diagonalSignCompletion (fun q => (s q : ℝ)) n := by
  by_cases h : Squarefree n
  · simp only [rationalDiagonalCompletion, diagonalSignCompletion, if_pos h]
    push_cast <;> rfl
  · simp [rationalDiagonalCompletion, diagonalSignCompletion, h]

theorem rationalDiagonalVariance_cast (f : ℕ → ℚ) (B : ℕ) :
    (rationalDiagonalVariance f B : ℝ) =
      signedVariance (fun q => (f q : ℝ)) B := by
  rw [signedVariance_eq_kernel_sum]
  unfold rationalDiagonalVariance signedVarianceKernel
  push_cast <;> rfl

theorem rationalDiagonalOddResponse_cast (f : ℕ → ℚ) (p : ℕ) :
    (rationalDiagonalOddResponse f p : ℝ) =
      diagonalOddResponse (fun q => (f q : ℝ)) p := by
  unfold rationalDiagonalOddResponse diagonalOddResponse
  push_cast <;> rfl

theorem rationalDiagonalNearestSign_cast (x base response : ℚ) :
    (rationalDiagonalNearestSign x base response : ℝ) =
      diagonalNearestSign (x : ℝ) (base : ℝ) (response : ℝ) := by
  have he :
      (|x - (base + (1 : ℚ)*response)| ≤ |x - (base + (-1 : ℚ)*response)|) ↔
      (|(x : ℝ) - ((base : ℝ) + (1 : ℝ)*(response : ℝ))| ≤
       |(x : ℝ) - ((base : ℝ) + (-1 : ℝ)*(response : ℝ))|) := by
    norm_cast
  by_cases h : |x - (base + (1 : ℚ)*response)| ≤ |x - (base + (-1 : ℚ)*response)|
  · unfold rationalDiagonalNearestSign diagonalNearestSign
    rw [if_pos h, if_pos (he.mp h)] <;> norm_num
  · have hn := fun h' => h (he.mpr h')
    unfold rationalDiagonalNearestSign diagonalNearestSign
    rw [if_neg h, if_neg hn] <;> norm_num

theorem rationalDiagonalPredictSign_cast (x : ℕ → ℚ) (p : ℕ) (s : ℕ → ℚ) :
    (rationalDiagonalPredictSign x p s : ℝ) =
      diagonalPredictSign (fun q => (x q : ℝ)) p (fun q => (s q : ℝ)) := by
  have hcompletion :
      (fun q => (rationalDiagonalCompletion s q : ℝ)) =
        diagonalSignCompletion (fun q => (s q : ℝ)) := by
    funext q
    exact rationalDiagonalCompletion_cast s q
  unfold rationalDiagonalPredictSign diagonalPredictSign
  rw [rationalDiagonalNearestSign_cast]
  push_cast
  rw [rationalDiagonalVariance_cast, rationalDiagonalOddResponse_cast, hcompletion]

theorem rationalDiagonalGreedySigns_cast (x : ℕ → ℚ) (N q : ℕ) :
    (rationalDiagonalGreedySigns x N q : ℝ) =
      diagonalGreedySigns (fun i => (x i : ℝ)) N q := by
  induction N generalizing q with
  | zero =>
    by_cases h : q = 2 <;> simp [rationalDiagonalGreedySigns, diagonalGreedySigns, h]
  | succ n ih =>
    rw [rationalDiagonalGreedySigns, diagonalGreedySigns]
    unfold rationalDiagonalGreedyStep diagonalGreedyStep
    by_cases h : Nat.Prime (n+1) ∧ 2 < n+1 ∧ q = n+1
    · rw [if_pos h, if_pos h, rationalDiagonalPredictSign_cast]
      have he :
          (fun i => (rationalDiagonalGreedySigns x n i : ℝ)) =
            diagonalGreedySigns (fun i => (x i : ℝ)) n := funext ih
      rw [he]
    · rw [if_neg h, if_neg h]
      exact ih q

theorem rationalDiagonalDecode_cast (x : ℕ → ℚ) (N n : ℕ) :
    (rationalDiagonalDecode x N n : ℝ) =
      diagonalGreedyDecode (fun i => (x i : ℝ)) N n := by
  unfold rationalDiagonalDecode diagonalGreedyDecode
  rw [rationalDiagonalCompletion_cast]
  have he :
      (fun q => (rationalDiagonalGreedySigns x N q : ℝ)) =
        diagonalGreedySigns (fun i => (x i : ℝ)) N :=
    funext (rationalDiagonalGreedySigns_cast x N)
  rw [he]

/-- Executable rational reconstruction is correct for every compatible
real sign model, under the same observation tolerance. -/
theorem rationalDiagonalDecode_correct {f : ℕ → ℝ} (x : ℕ → ℚ) (N n : ℕ)
    (hf : DiagonalCompatible (fun i => (x i : ℝ)) N f)
    (hn : 0 < n) (hnN : n ≤ N) :
    (rationalDiagonalDecode x N n : ℝ) = f n := by
  rw [rationalDiagonalDecode_cast]
  exact diagonalGreedyDecode_correct N n hf hn hnN

/-- Realization of the full decoded sequence by the explicit recursion. -/
theorem diagonalGreedySequence_eq_decoded {x f : ℕ → ℝ}
    (hf : ∀ N : ℕ, DiagonalCompatible x N f) :
    (fun n => diagonalGreedyDecode x n n) = diagonalDecodedSequence x := by
  funext n
  by_cases hn : n = 0
  · subst n
    simp [diagonalGreedyDecode, diagonalSignCompletion, diagonalDecodedSequence, diagonalDecode]
  · exact diagonalGreedyDecode_eq_decode n n (hf n) (Nat.pos_of_ne_zero hn) le_rfl

theorem rationalDiagonalDecodedSequence_hasSum (x : ℕ → ℚ)
    (hx : ∀ N : ℕ, DiagonalCompatible (fun i => (x i : ℝ)) N moebiusReal)
    (z : ℂ) (hz : 1/2 < z.re) :
    LSeriesHasSum (fun n => ((rationalDiagonalDecode x n n : ℝ) : ℂ)) (2*z)
      (1 / riemannZeta (2*z)) := by
  have he : (fun n => (rationalDiagonalDecode x n n : ℝ)) =
      diagonalDecodedSequence (fun i => (x i : ℝ)) := by
    calc
      _ = (fun n => diagonalGreedyDecode (fun i => (x i : ℝ)) n n) := by
        funext n
        exact rationalDiagonalDecode_cast x n n
      _ = _ := diagonalGreedySequence_eq_decoded hx
  have hc :
      (fun n => ((rationalDiagonalDecode x n n : ℝ) : ℂ)) =
        (fun n => (diagonalDecodedSequence (fun i => (x i : ℝ)) n : ℂ)) := by
    funext n
    exact congrArg (fun r : ℝ => (r : ℂ)) (congrFun he n)
  rw [hc]
  exact diagonalDecodedSequence_hasSum _ hx z hz


/-! ## From local separation to uniform finite-data identification -/

/-- The small primes need no auxiliary product observations: the
constant term of the odd reciprocal response dominates the other terms. -/
theorem diagonalOddResponse_small_lower_bound {f : ℕ → ℝ}
    (hf : DiagonalSignModel f) (p : ℕ) (hp2 : 2 < p) (hp11 : p ≤ 11) :
    (1/5 : ℝ) ≤ |diagonalOddResponse f p| := by
  classical
  let s := (Finset.Icc 1 (p-1)).filter (fun j => ¬ 2 ∣ j)
  have h1 : 1 ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by decide⟩
  have hsubset : s.erase 1 ⊆ ({3,5,7,9} : Finset ℕ) := by
    intro j hj
    have hjne := Finset.ne_of_mem_erase hj
    have hjm := Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)
    have hji := Finset.mem_Icc.mp hjm.1
    have hjodd := hjm.2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hupper : (∑ j ∈ s.erase 1, (1 : ℝ) / (j : ℝ)) ≤ 4/5 := by
    calc
      _ ≤ ∑ j ∈ ({3,5,7,9} : Finset ℕ), (1 : ℝ) / (j : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun j _ _ => by positivity)
      _ ≤ _ := by norm_num [Finset.sum_insert, Finset.sum_singleton]
  have hlow :
      -(∑ j ∈ s.erase 1, (1 : ℝ) / (j : ℝ)) ≤
        ∑ j ∈ s.erase 1, f j / (j : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro j hj
    have hjpos := (Finset.mem_Icc.mp
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).1).1
    have hfj : (-1 : ℝ) ≤ f j := by
      rcases hf.coefficient_values j hjpos with h | h | h <;> rw [h] <;> norm_num
    rw [← neg_div]
    exact div_le_div_of_nonneg_right hfj (by positivity)
  have he : diagonalOddResponse f p = 1 + ∑ j ∈ s.erase 1, f j / (j : ℝ) := by
    unfold diagonalOddResponse
    change (∑ j ∈ s, f j / (j : ℝ)) = _
    rw [← Finset.insert_erase h1, Finset.sum_insert (Finset.notMem_erase 1 s), hf.one]
    norm_num
  have hreal : (1/5 : ℝ) ≤ diagonalOddResponse f p := by linarith
  exact le_trans hreal (le_abs_self _)

/-- The only remaining prime-distribution input for polynomial precision.
Both auxiliary primes are below p, and their reciprocal gap is explicit. -/
def SeparatedAuxiliaryPrimes (p : ℕ) : Prop :=
  ∃ u v : ℕ, Nat.Prime u ∧ Nat.Prime v ∧ u < v ∧ v < p ∧ p < 2*u ∧
    1 / (5 * (p : ℝ)) < 1 / (u : ℝ) - 1 / (v : ℝ)

/-- The finite initial range of the auxiliary-prime requirement is
discharged explicitly, leaving only the prime-distribution tail. -/
theorem separatedAuxiliaryPrimes_small (p : ℕ) (hp : Nat.Prime p)
    (h13 : 13 ≤ p) (h53 : p < 53) : SeparatedAuxiliaryPrimes p := by
  unfold SeparatedAuxiliaryPrimes
  interval_cases p <;> norm_num at hp
  all_goals first
    | exact ⟨7, 11, by decide, by decide, by decide, by decide, by decide, by norm_num⟩
    | exact ⟨11, 13, by decide, by decide, by decide, by decide, by decide, by norm_num⟩
    | exact ⟨13, 17, by decide, by decide, by decide, by decide, by decide, by norm_num⟩
    | exact ⟨17, 23, by decide, by decide, by decide, by decide, by decide, by norm_num⟩
    | exact ⟨19, 23, by decide, by decide, by decide, by decide, by decide, by norm_num⟩
    | exact ⟨23, 29, by decide, by decide, by decide, by decide, by decide, by norm_num⟩
    | exact ⟨29, 37, by decide, by decide, by decide, by decide, by decide, by norm_num⟩

/-- At small primes the requested uniform tolerance is contained in the
local half gap, with no assumption on unknown signs. -/
theorem diagonal_small_prime_tolerance {f : ℕ → ℝ}
    (hf : DiagonalSignModel f) (p N : ℕ) (hp2 : 2 < p) (hp11 : p ≤ 11)
    (hpN : p ≤ N) :
    1 / (160 * (N : ℝ)^2) ≤ |diagonalOddResponse f p / (8 * (p : ℝ))| := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hpN' : (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hpN
  have hN0 : 0 < (N : ℝ) := by linarith
  have hsq : (N : ℝ) ≤ (N : ℝ)^2 := by
    nlinarith [mul_nonneg hN0.le (sub_nonneg.mpr hN1)]
  rw [abs_div, abs_of_pos (show 0 < 8 * (p : ℝ) by positivity)]
  calc
    _ ≤ (1/5 : ℝ) / (8 * (p : ℝ)) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith
    _ ≤ _ := div_le_div_of_nonneg_right
      (diagonalOddResponse_small_lower_bound hf p hp2 hp11) (by positivity)

/-- Global uniform polynomial precision conditional only on the explicit
prime-distribution tail. All coefficients through N are identified by
variance values through N²; the tolerance is independent of the model. -/
theorem signedVariance_uniform_polynomial_identifiability_conditional {f g : ℕ → ℝ}
    (hf : DiagonalSignModel f) (hg : DiagonalSignModel g)
    (N : ℕ) (x : ℕ → ℝ)
    (htail : ∀ p : ℕ, Nat.Prime p → 53 ≤ p → p ≤ N → SeparatedAuxiliaryPrimes p)
    (hx : ∀ B : ℕ, B ≤ N^2 →
      |x B - signedVariance f B| < 1 / (160 * (N : ℝ)^2))
    (hy : ∀ B : ℕ, B ≤ N^2 →
      |x B - signedVariance g B| < 1 / (160 * (N : ℝ)^2)) :
    ∀ n : ℕ, 0 < n → n ≤ N → f n = g n := by
  have hprime : ∀ p : ℕ, Nat.Prime p → p ≤ N → f p = g p := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp hpN
      by_cases hp2 : p = 2
      · subst p
        rw [hf.two, hg.two]
      have hpgt : 2 < p := by have := hp.two_le; omega
      have hprev : ∀ q : ℕ, Nat.Prime q → q < p → f q = g q :=
        fun q hq hqp => ih q hqp hq (by omega)
      by_cases hp11 : p ≤ 11
      · have hB : 2*p ≤ N^2 := by
          rw [pow_two]
          exact Nat.mul_le_mul (by omega) hpN
        exact signedVariance_prime_two_models_unique hf hg p hp hpgt hprev (x (2*p))
          (lt_of_lt_of_le (hx (2*p) hB) (diagonal_small_prime_tolerance hf p N hpgt hp11 hpN))
          (lt_of_lt_of_le (hy (2*p) hB) (diagonal_small_prime_tolerance hg p N hpgt hp11 hpN))
      · have h13 : 13 ≤ p := by
          by_contra h
          have he : p = 12 := by omega
          subst p
          exact (by decide : ¬ Nat.Prime 12) hp
        have hpair : SeparatedAuxiliaryPrimes p := by
          by_cases h53 : p < 53
          · exact separatedAuxiliaryPrimes_small p hp h13 h53
          · exact htail p hp (by omega) hpN
        obtain ⟨u, v, hu, hv, huv, hvp, hpu, hgap⟩ := hpair
        exact signedVariance_auxiliary_pair_noisy_unique hf hg u v p N hu hv hp
          huv hvp hpu hpN hgap hprev x hx hy
  intro n hn hnN
  exact hf.agree_below hg (N+1)
    (fun q hq hqN => hprime q hq (by omega)) n hn (by omega)

/-- In particular, the polynomial bound needs no additional prime
distribution hypothesis on finite ranges below 53. -/
theorem signedVariance_uniform_polynomial_identifiability_small {f g : ℕ → ℝ}
    (hf : DiagonalSignModel f) (hg : DiagonalSignModel g)
    (N : ℕ) (hN : N < 53) (x : ℕ → ℝ)
    (hx : ∀ B : ℕ, B ≤ N^2 →
      |x B - signedVariance f B| < 1 / (160 * (N : ℝ)^2))
    (hy : ∀ B : ℕ, B ≤ N^2 →
      |x B - signedVariance g B| < 1 / (160 * (N : ℝ)^2)) :
    ∀ n : ℕ, 0 < n → n ≤ N → f n = g n :=
  signedVariance_uniform_polynomial_identifiability_conditional hf hg N x
    (fun p _ hp53 hpN => False.elim (by omega)) hx hy

end TruncatedSieveFlux
