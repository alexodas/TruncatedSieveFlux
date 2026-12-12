module

public import SpectrographResearch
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

end TruncatedSieveFlux
