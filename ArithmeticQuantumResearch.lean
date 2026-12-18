module

public import VarianceResearch
public import QuantumRegisterResearch
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.Normed.Group.Tannery

public section

namespace TruncatedSieveFlux
namespace ArithmeticQuantum

/-!
# Arithmetic–Quantum Correspondence: arithmetic foundations

First supporting lemmas for the designated M012 research target.
These concern the existing squarefree density and the elementary
triangular-sum error needed for the restricted totient estimate.
The quantum model and the three elected theorems are not yet established.
-/

/-- Restricted squarefree count on a window of consecutive positive integers.
Use the established count, rather than introducing a second density. -/
noncomputable def windowCount (B H q : ℕ) : ℝ :=
  coprimeSquarefreeCount (B + H) 1 q -
    coprimeSquarefreeCount B 1 q

/-- The window inherits an explicit error from the two endpoint counts. -/
theorem windowCount_sub_density_le (B H q : ℕ)
    (hB : 0 < B) (hq : 0 < q) :
    |windowCount B H q - (H : ℝ) * squarefreeDensity q| ≤
      4 * ((Nat.sqrt (B + H) : ℝ) + (Nat.sqrt B : ℝ)) *
        (q.divisors.card : ℝ) := by
  have hBH : 0 < B + H := by omega
  have h₁ := coprimeSquarefreeCount_sub_density_le (B + H) 1 q
    hBH (by decide) hq
  have h₂ := coprimeSquarefreeCount_sub_density_le B 1 q
    hB (by decide) hq
  simp only [one_mul] at h₁ h₂
  unfold windowCount
  calc
    _ = |(coprimeSquarefreeCount (B + H) 1 q -
          ((B + H : ℕ) : ℝ) * squarefreeDensity q) +
        (- (coprimeSquarefreeCount B 1 q -
          (B : ℝ) * squarefreeDensity q))| := by
      congr 1
      push_cast
      ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_neg]
      calc
        _ ≤ 4 * (Nat.sqrt (B + H) : ℝ) * (q.divisors.card : ℝ) +
            4 * (Nat.sqrt B : ℝ) * (q.divisors.card : ℝ) :=
          add_le_add h₁ h₂
        _ = _ := by ring

/-- The absolute normalization needed for division by a limiting variance
is already available without evaluating an infinite Euler product. -/
theorem density_one_pos : 0 < squarefreeDensity 1 := by
  linarith [squarefreeDensity_one_ge_quarter]

/-- Elementary triangular-sum approximation, independent of arithmetic
functions. The hypotheses express that t is the lower integer endpoint of y. -/
theorem triangular_error (t y : ℝ)
    (ht : 0 ≤ t) (hty : t ≤ y) (hyt : y ≤ t + 1) :
    |t * (t + 1) - y ^ 2| ≤ 2 * y := by
  have hy : 0 ≤ y := ht.trans hty
  have hs : 0 ≤ y + t := add_nonneg hy ht
  have hp0 : 0 ≤ (y - t) * (y + t) :=
    mul_nonneg (sub_nonneg.mpr hty) hs
  have hp : (y - t) * (y + t) ≤ 2 * y := by
    calc
      _ ≤ 1 * (y + t) :=
        mul_le_mul_of_nonneg_right (by linarith) hs
      _ ≤ _ := by linarith
  exact abs_le.mpr ⟨by nlinarith only [hp, ht], by nlinarith only [hp0, hty, hy]⟩

/-- Specialization to the integer quotient used in sums of multiples. -/
theorem quotient_triangular_error (X l : ℕ) (hl : 0 < l) :
    |((X / l : ℕ) : ℝ) * (((X / l : ℕ) : ℝ) + 1) -
      ((X : ℝ) / (l : ℝ)) ^ 2| ≤ 2 * ((X : ℝ) / (l : ℝ)) := by
  have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hmod : (X : ℝ) =
      ((X % l : ℕ) : ℝ) + (l : ℝ) * ((X / l : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div X l).symm
  have hmodLt : ((X % l : ℕ) : ℝ) < (l : ℝ) := by
    exact_mod_cast Nat.mod_lt X hl
  have hmodNonneg : (0 : ℝ) ≤ ((X % l : ℕ) : ℝ) := by positivity
  apply triangular_error
  · positivity
  · apply (le_div_iff₀ hlR).2
    nlinarith
  · apply (div_le_iff₀ hlR).2
    nlinarith

/-- The contribution of a single common-multiple sum to the totient
divisor expansion has an error at most X/d. -/
theorem weighted_quotient_triangular_error (X d l : ℕ)
    (hd : 0 < d) (hl : 0 < l) :
    |((l : ℝ) / (2 * (d : ℝ))) *
        ((X / l : ℕ) : ℝ) * (((X / l : ℕ) : ℝ) + 1) -
      (X : ℝ)^2 / (2 * (d : ℝ) * (l : ℝ))| ≤
      (X : ℝ) / (d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hc : 0 ≤ (l : ℝ) / (2 * (d : ℝ)) := by positivity
  calc
    _ = |((l : ℝ) / (2 * (d : ℝ))) *
      (((X / l : ℕ) : ℝ) * (((X / l : ℕ) : ℝ) + 1) -
        ((X : ℝ) / (l : ℝ))^2)| := by
      congr 1
      field_simp
      <;> ring
    _ = ((l : ℝ) / (2 * (d : ℝ))) *
      |((X / l : ℕ) : ℝ) * (((X / l : ℕ) : ℝ) + 1) -
        ((X : ℝ) / (l : ℝ))^2| := by rw [abs_mul, abs_of_nonneg hc]
    _ ≤ ((l : ℝ) / (2 * (d : ℝ))) *
      (2 * ((X : ℝ) / (l : ℝ))) :=
      mul_le_mul_of_nonneg_left (quotient_triangular_error X l hl) hc
    _ = _ := by field_simp <;> ring

/-- The quadratic coefficient tail is controlled by the existing density
tail theorem. This is the final tail step of the planned totient estimate,
not the totient estimate itself. -/
theorem quadratic_density_tail_le (X q : ℕ) (hX : 0 < X) :
    |(X : ℝ)^2 / 2 * (squarefreeDensityPartial X q - squarefreeDensity q)| ≤
      (X : ℝ) * (q.divisors.card : ℝ) / 2 := by
  have hXR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hc : 0 ≤ (X : ℝ)^2 / 2 := by positivity
  have ht := squarefreeDensity_sub_partial_abs_le q X hX
  rw [abs_sub_comm] at ht
  rw [abs_mul, abs_of_nonneg hc]
  calc
    _ ≤ (X : ℝ)^2 / 2 * ((q.divisors.card : ℝ) / (X : ℝ)) :=
      mul_le_mul_of_nonneg_left ht hc
    _ = _ := by field_simp <;> ring

/-! ## Exact restricted totient expansion and common density estimate -/

/-- The restricted summatory totient is defined independently of the
squarefree density and independently of its divisor expansion. -/
noncomputable def restrictedTotientSum (X q : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 X, if m.Coprime q then (m.totient : ℝ) else 0

/-- Möbius inversion of the ordinary divisor sum of Euler's totient. -/
theorem totient_eq_moebius_divisor_sum (m : ℕ) (hm : 0 < m) :
    (m.totient : ℝ) =
      ∑ d ∈ m.divisors, moebiusReal d * ((m / d : ℕ) : ℝ) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun n : ℕ => (n.totient : ℝ))
    (g := fun n : ℕ => (n : ℝ))).mp
      (fun n _ => by exact_mod_cast Nat.sum_totient n) m hm
  rw [Nat.sum_divisorsAntidiagonal
    (fun a b => (ArithmeticFunction.moebius a : ℝ) * (b : ℝ))] at h
  simpa only [moebiusReal_eq_int_cast] using h.symm

/-- The LCM coefficients of the two inclusion-exclusion expansions agree
on the support of the Möbius function. -/
theorem lcm_sq_eq_mul_lcm_of_squarefree (d e : ℕ) (hd : 0 < d)
    (he : Squarefree e) :
    Nat.lcm (d ^ 2) e = d * Nat.lcm d e := by
  have hg : Nat.gcd (d ^ 2) e = Nat.gcd d e := by
    apply Nat.dvd_antisymm
    · have hsf : Squarefree (Nat.gcd (d ^ 2) e) :=
        he.squarefree_of_dvd (Nat.gcd_dvd_right _ _)
      exact Nat.dvd_gcd
        ((hsf.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0)).mp
          (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)
    · exact Nat.dvd_gcd
        ((Nat.gcd_dvd_left d e).trans (by
          rw [pow_two]
          exact dvd_mul_right d d)) (Nat.gcd_dvd_right _ _)
  have hpos : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left e hd
  have h₁ := Nat.gcd_mul_lcm (d ^ 2) e
  have h₂ := Nat.gcd_mul_lcm d e
  rw [hg] at h₁
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc
    Nat.gcd d e * Nat.lcm (d ^ 2) e = d ^ 2 * e := h₁
    _ = d * (d * e) := by ring
    _ = d * (Nat.gcd d e * Nat.lcm d e) := by rw [h₂]
    _ = Nat.gcd d e * (d * Nat.lcm d e) := by ring

/-- A single density summand can be written with the ordinary common
multiple in place of the squared-divisor common multiple. -/
theorem density_coefficient_eq_lcm (d e : ℕ) (hd : 0 < d) :
    moebiusReal d * moebiusReal e / (Nat.lcm (d ^ 2) e : ℝ) =
      moebiusReal d * moebiusReal e /
        ((d : ℝ) * (Nat.lcm d e : ℝ)) := by
  by_cases he : Squarefree e
  · rw [lcm_sq_eq_mul_lcm_of_squarefree d e hd he, Nat.cast_mul]
  · have hz : moebiusReal e = 0 := by
      rw [moebiusReal_eq_int_cast,
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree he]
      norm_num
    simp [hz]

/-- The two divisor conditions select exactly the multiples of their LCM. -/
theorem common_multiple_filter (X d e : ℕ) :
    (Finset.Icc 1 X).filter (fun m => d ∣ m ∧ e ∣ m) =
      (Finset.Icc 1 X).filter (fun m => Nat.lcm d e ∣ m) := by
  ext m
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hm, hd, he⟩
    exact ⟨hm, Nat.lcm_dvd hd he⟩
  · rintro ⟨hm, h⟩
    exact ⟨hm, (Nat.dvd_lcm_left _ _).trans h,
      (Nat.dvd_lcm_right _ _).trans h⟩

/-- The positive integers divisible by l up to X are l times
the interval from 1 to the integer quotient X/l. -/
theorem sum_positive_multiples (X l : ℕ) (hl : 0 < l) :
    (∑ m ∈ (Finset.Icc 1 X).filter (fun m => l ∣ m), (m : ℝ)) =
      (l : ℝ) * ∑ k ∈ Finset.Icc 1 (X/l), (k : ℝ) := by
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij' (fun k _ => l*k) (fun m _ => m/l) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ⟨k, rfl⟩⟩
    · exact Nat.mul_pos hl (by omega)
    · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hl).mp hk'.2
  · intro m hm
    obtain ⟨hm', hdvd⟩ := Finset.mem_filter.mp hm
    have hm'' := Finset.mem_Icc.mp hm'
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hl,
      Nat.div_le_div_right hm''.2⟩
  · intro k _
    exact Nat.mul_div_cancel_left k hl
  · intro m hm
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2
  · intro k _
    push_cast
    ring

/-- The ordinary triangular sum over the positive interval. -/
theorem positive_interval_sum (t : ℕ) :
    (∑ k ∈ Finset.Icc 1 t, (k : ℝ)) = (t : ℝ) * ((t : ℝ) + 1) / 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hset : Finset.Icc 1 (t+1) = insert (t+1) (Finset.Icc 1 t) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hn : t+1 ∉ Finset.Icc 1 t := by simp
    rw [hset, Finset.sum_insert hn, ih]
    push_cast
    ring

/-- Exact triangular formula for the sum of positive multiples. -/
theorem sum_positive_multiples_eq (X l : ℕ) (hl : 0 < l) :
    (∑ m ∈ (Finset.Icc 1 X).filter (fun m => l ∣ m), (m : ℝ)) =
      (l : ℝ) * (((X/l : ℕ) : ℝ) * (((X/l : ℕ) : ℝ) + 1) / 2) := by
  rw [sum_positive_multiples X l hl, positive_interval_sum]

/-- Divisor expansion of the totient, expressed over the common cutoff
so that the order of its finite sums can subsequently be exchanged. -/
theorem totient_eq_cutoff_sum (X m : ℕ) (hm : 0 < m) (hmX : m ≤ X) :
    (m.totient : ℝ) =
      ∑ d ∈ Finset.Icc 1 X, if d ∣ m then
        moebiusReal d * ((m : ℝ) / (d : ℝ)) else 0 := by
  rw [← Finset.sum_filter]
  have hs : (Finset.Icc 1 X).filter (fun d => d ∣ m) = m.divisors := by
    ext d
    constructor
    · intro hd
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, hm.ne'⟩
    · intro hd
      have hdvd := Nat.dvd_of_mem_divisors hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.pos_of_mem_divisors hd, (Nat.le_of_dvd hm hdvd).trans hmX⟩, hdvd⟩
  rw [hs, totient_eq_moebius_divisor_sum m hm]
  apply Finset.sum_congr rfl
  intro d hd
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
  have he : (((m/d : ℕ) : ℝ)) * (d : ℝ) = (m : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
  rw [(eq_div_iff hdR.ne').2 he]

/-- Finite double inclusion-exclusion for the actual totient sum. -/
theorem restrictedTotientSum_eq_double (X q : ℕ) (hq : 0 < q) :
    restrictedTotientSum X q =
      ∑ d ∈ Finset.Icc 1 X, ∑ e ∈ q.divisors,
        (moebiusReal d * moebiusReal e) *
          ((Nat.lcm d e : ℝ) / (2 * (d : ℝ)) *
            ((X / Nat.lcm d e : ℕ) : ℝ) *
            (((X / Nat.lcm d e : ℕ) : ℝ) + 1)) := by
  classical
  let N := Finset.Icc 1 X
  let E := q.divisors
  unfold restrictedTotientSum
  calc
    _ = ∑ m ∈ N, (m.totient : ℝ) * (if m.Coprime q then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro m _
      by_cases h : m.Coprime q <;> simp [h]
    _ = ∑ m ∈ N, ∑ d ∈ N, ∑ e ∈ E,
        if d ∣ m ∧ e ∣ m then
          (moebiusReal d * moebiusReal e) * ((m : ℝ) / (d : ℝ)) else 0 := by
      apply Finset.sum_congr rfl
      intro m hm
      have hm' := Finset.mem_Icc.mp hm
      rw [totient_eq_cutoff_sum X m (by omega) hm'.2,
        coprime_indicator_eq_moebius_divisors m q hq]
      simp only [Finset.sum_filter, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      by_cases hdv : d ∣ m <;> by_cases hev : e ∣ m <;>
        simp [hdv, hev] <;> ring
    _ = ∑ d ∈ N, ∑ e ∈ E, ∑ m ∈ N,
        if d ∣ m ∧ e ∣ m then
          (moebiusReal d * moebiusReal e) * ((m : ℝ) / (d : ℝ)) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
      have hepos : 0 < e := Nat.pos_of_mem_divisors he
      rw [← Finset.sum_filter, common_multiple_filter]
      calc
        _ = ((moebiusReal d * moebiusReal e) / (d : ℝ)) *
            (∑ m ∈ (Finset.Icc 1 X).filter (fun m => Nat.lcm d e ∣ m),
              (m : ℝ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m _
          ring
        _ = _ := by
          rw [sum_positive_multiples_eq X _ (Nat.lcm_pos hdpos hepos)]
          have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
          field_simp
          <;> ring

/-- Sum of the termwise triangular errors, before the existing density
tail is applied. -/
theorem restrictedTotientSum_sub_partial_le (X q : ℕ) (hq : 0 < q) :
    |restrictedTotientSum X q -
      (X : ℝ)^2 / 2 * squarefreeDensityPartial X q| ≤
      (X : ℝ) * (q.divisors.card : ℝ) *
        ∑ d ∈ Finset.Icc 1 X, 1 / (d : ℝ) := by
  classical
  rw [restrictedTotientSum_eq_double X q hq, squarefreeDensityPartial_eq_double_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 X, (q.divisors.card : ℝ) * ((X : ℝ) / (d : ℝ)) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro d hd
      have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ e ∈ q.divisors, (X : ℝ) / (d : ℝ) := by
          apply Finset.sum_le_sum
          intro e he
          have hepos := Nat.pos_of_mem_divisors he
          rw [density_coefficient_eq_lcm d e hdpos]
          have hw : |moebiusReal d * moebiusReal e| ≤ 1 := by
            rw [abs_mul]
            calc
              _ ≤ 1 * 1 := mul_le_mul (moebiusReal_abs_le_one d)
                (moebiusReal_abs_le_one e) (abs_nonneg _) (by norm_num)
              _ = 1 := by ring
          have ht := weighted_quotient_triangular_error X d (Nat.lcm d e)
            hdpos (Nat.lcm_pos hdpos hepos)
          have hh :
              (moebiusReal d * moebiusReal e) *
                ((Nat.lcm d e : ℝ) / (2 * (d : ℝ)) *
                  ((X / Nat.lcm d e : ℕ) : ℝ) *
                  (((X / Nat.lcm d e : ℕ) : ℝ) + 1)) -
                (X : ℝ)^2 / 2 *
                  (moebiusReal d * moebiusReal e /
                    ((d : ℝ) * (Nat.lcm d e : ℝ))) =
              (moebiusReal d * moebiusReal e) *
                ((Nat.lcm d e : ℝ) / (2 * (d : ℝ)) *
                  ((X / Nat.lcm d e : ℕ) : ℝ) *
                  (((X / Nat.lcm d e : ℕ) : ℝ) + 1) -
                    (X : ℝ)^2 / (2 * (d : ℝ) * (Nat.lcm d e : ℝ))) := by
            have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
            have hlR : (0 : ℝ) < (Nat.lcm d e : ℝ) := by
              exact_mod_cast Nat.lcm_pos hdpos hepos
            field_simp
            <;> ring
          rw [hh, abs_mul]
          calc
            _ ≤ 1 * ((X : ℝ) / (d : ℝ)) :=
              mul_le_mul hw ht (abs_nonneg _) (by norm_num)
            _ = _ := one_mul _
        _ = _ := by simp [nsmul_eq_mul]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      ring

/-- Common density theorem with an explicit finite harmonic error.
It uses exactly the established squarefreeDensity, without any second
infinite coefficient or evaluation of the zeta function. -/
theorem restrictedTotientSum_sub_density_le (X q : ℕ)
    (hX : 0 < X) (hq : 0 < q) :
    |restrictedTotientSum X q - (X : ℝ)^2 / 2 * squarefreeDensity q| ≤
      (X : ℝ) * (q.divisors.card : ℝ) *
        (1/2 + ∑ d ∈ Finset.Icc 1 X, 1 / (d : ℝ)) := by
  have ha := restrictedTotientSum_sub_partial_le X q hq
  have hb := quadratic_density_tail_le X q hX
  calc
    _ = |(restrictedTotientSum X q -
          (X : ℝ)^2 / 2 * squarefreeDensityPartial X q) +
        (X : ℝ)^2 / 2 * (squarefreeDensityPartial X q - squarefreeDensity q)| := by
      congr 1 <;> ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by
      calc
        _ ≤ (X : ℝ) * (q.divisors.card : ℝ) *
            (∑ d ∈ Finset.Icc 1 X, 1 / (d : ℝ)) +
              (X : ℝ) * (q.divisors.card : ℝ) / 2 := add_le_add ha hb
        _ = _ := by ring

/-! ## Relative squarefree densities -/

/-- The set counted by the existing density, with no change of normalization. -/
noncomputable def squarefreeSet (X q : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter (fun m => m.Coprime q ∧ Squarefree m)

theorem count_eq_squarefreeSet_card (X q : ℕ) :
    coprimeSquarefreeCount X 1 q = ((squarefreeSet X q).card : ℝ) :=
  coprimeSquarefreeCount_one_eq_card X q

theorem mem_squarefreeSet (m X q : ℕ) :
    m ∈ squarefreeSet X q ↔ 0 < m ∧ m ≤ X ∧ m.Coprime q ∧ Squarefree m := by
  classical
  simp only [squarefreeSet, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hm, hx⟩, hc, hsf⟩
    exact ⟨by omega, hx, hc, hsf⟩
  · rintro ⟨hm, hx, hc, hsf⟩
    exact ⟨⟨by omega, hx⟩, hc, hsf⟩

/-- Split the squarefree count into integers avoiding p and those equal
to p times a squarefree integer avoiding both p and q. -/
theorem squarefreeSet_card_prime_split (X q p : ℕ)
    (hp : p.Prime) (hpq : ¬ p ∣ q) :
    (squarefreeSet X q).card =
      (squarefreeSet X (p*q)).card + (squarefreeSet (X/p) (p*q)).card := by
  classical
  let S := squarefreeSet X q
  have hcop : p.Coprime q := hp.coprime_iff_not_dvd.mpr hpq
  have havoid : S.filter (fun m => ¬ p ∣ m) = squarefreeSet X (p*q) := by
    ext m
    simp only [S, Finset.mem_filter, mem_squarefreeSet, Nat.coprime_mul_iff_right]
    have hc : m.Coprime p ↔ ¬ p ∣ m := by
      rw [Nat.coprime_comm]
      exact hp.coprime_iff_not_dvd
    rw [hc]
    tauto
  have hdiv : (squarefreeSet (X/p) (p*q)).card =
      (S.filter (fun m => p ∣ m)).card := by
    refine Finset.card_bij' (fun m _ => p*m) (fun m _ => m/p) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hmpos, hmX, hmc, hms⟩ := (mem_squarefreeSet m (X/p) (p*q)).mp hm
      obtain ⟨hmp, hmq⟩ := Nat.coprime_mul_iff_right.mp hmc
      apply Finset.mem_filter.mpr
      refine ⟨(mem_squarefreeSet (p*m) X q).mpr ⟨Nat.mul_pos hp.pos hmpos, ?_, ?_, ?_⟩,
        ⟨m, rfl⟩⟩
      · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hmX
      · exact Nat.coprime_mul_iff_left.mpr ⟨hcop, hmq⟩
      · exact Nat.squarefree_mul_iff.mpr ⟨hmp.symm, hp.squarefree, hms⟩
    · intro m hm
      obtain ⟨hm', hd⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmpos, hmX, hmq, hms⟩ := (mem_squarefreeSet m X q).mp hm'
      have hmul : p*(m/p) = m := Nat.mul_div_cancel' hd
      have hsf : Squarefree (p*(m/p)) := by rwa [hmul]
      obtain ⟨hpc, _, hms'⟩ := Nat.squarefree_mul_iff.mp hsf
      have hcq : (m/p).Coprime q := by
        apply hmq.of_dvd_left
        exact ⟨p, by rw [Nat.mul_comm, hmul]⟩
      refine (mem_squarefreeSet (m/p) (X/p) (p*q)).mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hmpos hd) hp.pos,
          Nat.div_le_div_right hmX, Nat.coprime_mul_iff_right.mpr ⟨hpc.symm, hcq⟩, hms'⟩
    · intro m _
      exact Nat.mul_div_cancel_left m hp.pos
    · intro m hm
      exact Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun m => p ∣ m)
  rw [← hdiv, havoid] at hsplit
  change (squarefreeSet (X/p) (p*q)).card +
    (squarefreeSet X (p*q)).card = (squarefreeSet X q).card at hsplit
  calc
    (squarefreeSet X q).card =
        (squarefreeSet (X/p) (p*q)).card + (squarefreeSet X (p*q)).card :=
      hsplit.symm
    _ = _ := Nat.add_comm _ _

theorem squarefreeCount_prime_split (X q p : ℕ)
    (hp : p.Prime) (hpq : ¬ p ∣ q) :
    coprimeSquarefreeCount X 1 q =
      coprimeSquarefreeCount X 1 (p*q) + coprimeSquarefreeCount (X/p) 1 (p*q) := by
  simp only [count_eq_squarefreeSet_card]
  exact_mod_cast squarefreeSet_card_prime_split X q p hp hpq

/-- A coefficient with quadratic growth cannot be bounded by a fixed
linear error on every positive integer. -/
theorem coefficient_eq_zero_of_quadratic_bound (a C : ℝ)
    (hC : 0 ≤ C)
    (h : ∀ k : ℕ, 0 < k → |(k : ℝ)^2 * a| ≤ (k : ℝ) * C) :
    a = 0 := by
  by_contra ha
  have ha' : 0 < |a| := abs_pos.mpr ha
  obtain ⟨k, hk⟩ := exists_nat_gt (C / |a|)
  have hkposR : 0 < (k : ℝ) := lt_of_le_of_lt (div_nonneg hC ha'.le) hk
  have hkpos : 0 < k := by exact_mod_cast hkposR
  have hlarge := (div_lt_iff₀ ha').mp hk
  have hbound := h k hkpos
  rw [abs_mul, abs_of_nonneg (sq_nonneg (k : ℝ))] at hbound
  have hcontra := mul_lt_mul_of_pos_left hlarge hkposR
  nlinarith only [hbound, hcontra]

/-- Passing the exact count split to the existing square-root estimates
gives the prime density factor, without an infinite Euler product. -/
theorem density_prime_recurrence (p q : ℕ)
    (hp : p.Prime) (hq : 0 < q) (hpq : ¬ p ∣ q) :
    (p : ℝ) * squarefreeDensity q =
      ((p : ℝ) + 1) * squarefreeDensity (p*q) := by
  let C : ℝ := 4 * (p : ℝ) * (q.divisors.card : ℝ) +
    4 * ((p : ℝ) + 1) * ((p*q).divisors.card : ℝ)
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have hz : (p : ℝ) * squarefreeDensity q -
      ((p : ℝ) + 1) * squarefreeDensity (p*q) = 0 := by
    apply coefficient_eq_zero_of_quadratic_bound _ C hc
    intro k hk
    have hk2 : 0 < k^2 := by positivity
    have hpqpos : 0 < p*q := Nat.mul_pos hp.pos hq
    have hX : 0 < p*k^2 := Nat.mul_pos hp.pos hk2
    have hsplit := squarefreeCount_prime_split (p*k^2) q p hp hpq
    rw [Nat.mul_div_cancel_left _ hp.pos] at hsplit
    have h₁ := coprimeSquarefreeCount_sub_density_le (p*k^2) 1 q hX
      (by decide) hq
    have h₂ := coprimeSquarefreeCount_sub_density_le (p*k^2) 1 (p*q) hX
      (by decide) hpqpos
    have h₃ := coprimeSquarefreeCount_sub_density_le (k^2) 1 (p*q) hk2
      (by decide) hpqpos
    simp only [one_mul, Nat.sqrt_eq', Nat.cast_mul, Nat.cast_pow] at h₁ h₂ h₃
    have hs : Nat.sqrt (p*k^2) ≤ p*k := by
      have hpp : p ≤ p*p := by nlinarith [hp.pos]
      have hle : p*k^2 ≤ (p*k)^2 := by
        calc
          _ ≤ (p*p)*k^2 := Nat.mul_le_mul_right _ hpp
          _ = _ := by ring
      simpa only [Nat.sqrt_eq'] using Nat.sqrt_le_sqrt hle
    have hsR : (Nat.sqrt (p*k^2) : ℝ) ≤ (p : ℝ)*(k : ℝ) := by exact_mod_cast hs
    have hb₁ : |coprimeSquarefreeCount (p*k^2) 1 q -
        (p : ℝ)*(k : ℝ)^2*squarefreeDensity q| ≤
          4*((p : ℝ)*(k : ℝ))*(q.divisors.card : ℝ) :=
      h₁.trans (by gcongr)
    have hb₂ : |coprimeSquarefreeCount (p*k^2) 1 (p*q) -
        (p : ℝ)*(k : ℝ)^2*squarefreeDensity (p*q)| ≤
          4*((p : ℝ)*(k : ℝ))*((p*q).divisors.card : ℝ) :=
      h₂.trans (by gcongr)
    have he₁ := abs_le.mp hb₁
    have he₂ := abs_le.mp hb₂
    have he₃ := abs_le.mp h₃
    dsimp [C]
    exact abs_le.mpr ⟨by nlinarith only [he₁.2, he₂.1, he₃.1, hsplit],
      by nlinarith only [he₁.1, he₂.2, he₃.2, hsplit]⟩
  linarith

/-- Adding a prime already dividing q changes neither the count nor the
density; the proof uses the same quadratic-error uniqueness argument. -/
theorem density_mul_prime_of_dvd (p q : ℕ) (hp : p.Prime)
    (hq : 0 < q) (hpq : p ∣ q) :
    squarefreeDensity (p*q) = squarefreeDensity q := by
  have hcount (X : ℕ) : coprimeSquarefreeCount X 1 (p*q) =
      coprimeSquarefreeCount X 1 q := by
    have hs : squarefreeSet X (p*q) = squarefreeSet X q := by
      ext m
      simp only [mem_squarefreeSet, Nat.coprime_mul_iff_right]
      constructor
      · rintro ⟨hm, hx, ⟨_, hc⟩, hsf⟩
        exact ⟨hm, hx, hc, hsf⟩
      · rintro ⟨hm, hx, hc, hsf⟩
        exact ⟨hm, hx, ⟨hc.of_dvd_right hpq, hc⟩, hsf⟩
    simp only [count_eq_squarefreeSet_card, hs]
  let C : ℝ := 4 * (((p*q).divisors.card : ℝ) + (q.divisors.card : ℝ))
  have hz : squarefreeDensity (p*q) - squarefreeDensity q = 0 := by
    apply coefficient_eq_zero_of_quadratic_bound _ C (by dsimp [C]; positivity)
    intro k hk
    have hk2 : 0 < k^2 := by positivity
    have ha := coprimeSquarefreeCount_sub_density_le (k^2) 1 (p*q) hk2
      (by decide) (Nat.mul_pos hp.pos hq)
    have hb := coprimeSquarefreeCount_sub_density_le (k^2) 1 q hk2
      (by decide) hq
    simp only [one_mul, Nat.sqrt_eq', Nat.cast_pow, hcount] at ha hb
    have ha' := abs_le.mp ha
    have hb' := abs_le.mp hb
    dsimp [C]
    exact abs_le.mpr ⟨by nlinarith only [ha'.2, hb'.1],
      by nlinarith only [ha'.1, hb'.2]⟩
  linarith

/-- The relative density is the finite product over the distinct prime
divisors. Repeated prime factors do not affect it. -/
theorem density_eq_prime_product (q : ℕ) (hq : 0 < q) :
    squarefreeDensity q = squarefreeDensity 1 *
      ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ)+1)) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hq1 : q = 1
    · subst q
      simp
    · have hqgt : 1 < q := by omega
      let p := q.minFac
      have hp : p.Prime := Nat.minFac_prime hq1
      have hd : p ∣ q := Nat.minFac_dvd q
      let m := q/p
      have hmpos : 0 < m := Nat.div_pos (Nat.le_of_dvd hq hd) hp.pos
      have hmlt : m < q := Nat.div_lt_self hq hp.one_lt
      have hmul : p*m = q := Nat.mul_div_cancel' hd
      have hi := ih m hmlt hmpos
      have hpf : (p*m).primeFactors = insert p m.primeFactors := by
        rw [Nat.primeFactors_mul hp.ne_zero hmpos.ne']
        simp [hp]
      rw [← hmul, hpf]
      by_cases hpd : p ∣ m
      · rw [density_mul_prime_of_dvd p m hp hmpos hpd,
          Finset.insert_eq_of_mem (hp.mem_primeFactors hpd hmpos.ne')]
        exact hi
      · have hnmem : p ∉ m.primeFactors :=
          fun h => hpd (Nat.dvd_of_mem_primeFactors h)
        rw [Finset.prod_insert hnmem]
        have hr := density_prime_recurrence p m hp hmpos hpd
        have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        calc
          squarefreeDensity (p*m) = ((p : ℝ) / ((p : ℝ)+1)) * squarefreeDensity m := by
            have hden : (p : ℝ)+1 ≠ 0 := by positivity
            field_simp [hden]
            <;> nlinarith only [hr]
          _ = _ := by rw [hi]; ring

/-- The ratio required by the three elected statements. -/
theorem density_ratio_eq_prime_product (q : ℕ) (hq : 0 < q) :
    squarefreeDensity q / squarefreeDensity 1 =
      ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ)+1)) := by
  rw [density_eq_prime_product q hq]
  field_simp [density_one_pos.ne']

/-! ## Local covariance: exact finite reduction and resonance -/

/-- The window of denominators B < a ≤ B+H. -/
def localWindow (B H : ℕ) : Finset ℕ := Finset.Ioc B (B+H)

theorem mem_localWindow (a B H : ℕ) :
    a ∈ localWindow B H ↔ B < a ∧ a ≤ B+H := by
  simp [localWindow]

theorem localWindow_card (B H : ℕ) : (localWindow B H).card = H := by
  simp [localWindow]

/-- The window signal centered with respect to the actual sampling period.
No asymptotic or arithmetic covariance formula is built into this signal. -/
noncomputable def localCenteredSignal (B H T m : ℕ) : ℝ :=
  ∑ a ∈ localWindow B H, moebiusReal a * centeredModularFraction m a T

/-- The empirical cross moment of two centered window signals, before
the normalization by the lengths of the two windows. -/
noncomputable def localCrossMoment (B H C K T : ℕ) : ℝ :=
  (∑ m ∈ Finset.range T,
    localCenteredSignal B H T m * localCenteredSignal C K T m) / (T : ℝ)

/-- The finite modular kernel used in the existing variance theorem. -/
noncomputable def localKernel (a b : ℕ) : ℝ :=
  ((Nat.gcd a b : ℝ)^2 - 1) / (12 * (a : ℝ) * (b : ℝ))

/-- The local cross moment has the same exact GCD kernel as the global
variance, for any common complete period of the two windows. -/
theorem localCrossMoment_eq_kernel_sum (B H C K T : ℕ)
    (hT : 0 < T)
    (hA : ∀ a ∈ localWindow B H, a ∣ T)
    (hD : ∀ b ∈ localWindow C K, b ∣ T) :
    localCrossMoment B H C K T =
      ∑ a ∈ localWindow B H, ∑ b ∈ localWindow C K,
        (moebiusReal a * moebiusReal b) * localKernel a b := by
  classical
  unfold localCrossMoment localCenteredSignal
  calc
    _ = (∑ m ∈ Finset.range T, ∑ a ∈ localWindow B H,
        ∑ b ∈ localWindow C K,
          (moebiusReal a * centeredModularFraction m a T) *
          (moebiusReal b * centeredModularFraction m b T)) / (T : ℝ) := by
      congr 1
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_mul_sum]
    _ = (∑ a ∈ localWindow B H, ∑ b ∈ localWindow C K,
        ∑ m ∈ Finset.range T,
          (moebiusReal a * centeredModularFraction m a T) *
          (moebiusReal b * centeredModularFraction m b T)) / (T : ℝ) := by
      apply congrArg (fun z : ℝ => z / (T : ℝ))
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro b hb
      have ha' := (mem_localWindow a B H).mp ha
      have hb' := (mem_localWindow b C K).mp hb
      have hapos : 0 < a := by omega
      have hbpos : 0 < b := by omega
      have hcov := empiricalModularCovariance_gcd_general a b T hapos hbpos
        hT (hA a ha) (hD b hb)
      unfold localKernel
      rw [← hcov]
      rw [empiricalModularCovariance_eq_sum]
      calc
        _ = ((moebiusReal a * moebiusReal b) *
            ∑ m ∈ Finset.range T,
              centeredModularFraction m a T * centeredModularFraction m b T) /
                (T : ℝ) := by
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m _
          ring
        _ = _ := by ring

/-- The resonance product is exactly the already established common
factor identity, specialized to the reduced pair (1,n). -/
theorem resonant_moebius_product (a n : ℕ) :
    moebiusReal a * moebiusReal (n*a) =
      moebiusReal n * coprimeSquarefreeWeight a 1 n := by
  have h := moebius_common_factor_product a 1 n
  have h1 : moebiusReal 1 = 1 := by simp [moebiusReal_eq_int_cast]
  rw [Nat.mul_one, h1, one_mul, Nat.mul_comm a n] at h
  exact h

/-- At an exact resonance the kernel is the constant 1/(12n)
up to the explicit modular correction of size 1/a². -/
theorem localKernel_resonance (a n : ℕ) (ha : 0 < a) (hn : 0 < n) :
    localKernel a (n*a) =
      (1 - 1/(a : ℝ)^2) / (12*(n : ℝ)) := by
  have hd : a ∣ n*a := ⟨n, Nat.mul_comm _ _⟩
  have hg : Nat.gcd a (n*a) = a := Nat.gcd_eq_left hd
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  unfold localKernel
  rw [hg, Nat.cast_mul]
  field_simp
  <;> ring

/-- The nonresonant GCD is bounded by the scaled window length.
The GCD divides a nonzero difference between two integers in the same
scaled window. -/
theorem nonresonant_gcd_le (B H n a b : ℕ) (hn : 0 < n)
    (ha : a ∈ localWindow B H) (hb : b ∈ localWindow (n*B) (n*H))
    (hne : b ≠ n*a) :
    Nat.gcd a b ≤ n*H := by
  have ha' := (mem_localWindow a B H).mp ha
  have hb' := (mem_localWindow b (n*B) (n*H)).mp hb
  have hlow : n*B < n*a := Nat.mul_lt_mul_of_pos_left ha'.1 hn
  have hupp : n*a ≤ n*B + n*H := by
    simpa [Nat.mul_add] using Nat.mul_le_mul_left n ha'.2
  have hda : Nat.gcd a b ∣ n*a := by
    exact (Nat.gcd_dvd_left a b).trans ⟨n, Nat.mul_comm _ _⟩
  have hdb : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
  by_cases hlt : b < n*a
  · have hpos : 0 < n*a-b := by omega
    have hd : Nat.gcd a b ∣ n*a-b := Nat.dvd_sub hda hdb
    exact (Nat.le_of_dvd hpos hd).trans (by omega)
  · have hpos : 0 < b-n*a := by omega
    have hd : Nat.gcd a b ∣ b-n*a := Nat.dvd_sub hdb hda
    exact (Nat.le_of_dvd hpos hd).trans (by omega)

/-- Positive multiples in a local window correspond bijectively to the
quotients in the interval between the two integer endpoint quotients. -/
theorem localWindow_multiples_card (B H d : ℕ) (hd : 0 < d) :
    ((localWindow B H).filter (fun a => d ∣ a)).card =
      (B+H)/d - B/d := by
  classical
  rw [← Nat.card_Ioc]
  refine Finset.card_bij' (fun a _ => a/d) (fun k _ => d*k) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha', had⟩ := Finset.mem_filter.mp ha
    have ha'' := (mem_localWindow a B H).mp ha'
    refine Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right ha''.2⟩
    by_contra h
    have hle : a/d ≤ B/d := by omega
    have hm := (Nat.le_div_iff_mul_le hd).mp hle
    rw [Nat.div_mul_cancel had] at hm
    omega
  · intro k hk
    have hk' := Finset.mem_Ioc.mp hk
    refine Finset.mem_filter.mpr ⟨(mem_localWindow (d*k) B H).mpr ⟨?_, ?_⟩,
      ⟨k, rfl⟩⟩
    · by_contra h
      have hle : d*k ≤ B := by omega
      have hq : k ≤ B/d := (Nat.le_div_iff_mul_le hd).mpr (by
        simpa [Nat.mul_comm] using hle)
      omega
    · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp hk'.2
  · intro a ha
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2
  · intro k _
    exact Nat.mul_div_cancel_left k hd

/-- A window contains at most H/d+1 multiples of d, with no restriction
on its starting point. The real form is convenient for weighted sums. -/
theorem localWindow_multiples_card_le (B H d : ℕ) (hd : 0 < d) :
    (((localWindow B H).filter (fun a => d ∣ a)).card : ℝ) ≤
      (H : ℝ)/(d : ℝ) + 1 := by
  rw [localWindow_multiples_card B H d hd,
    Nat.cast_sub (Nat.div_le_div_right (by omega : B ≤ B+H))]
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlo := (abs_le.mp (integer_quotient_error_le_one B d hd)).1
  have hhi : (((B+H)/d : ℕ) : ℝ) ≤ ((B+H : ℕ) : ℝ)/(d : ℝ) := by
    apply (le_div_iff₀ hdR).2
    exact_mod_cast Nat.div_mul_le_self (B+H) d
  rw [Nat.cast_add, add_div] at hhi
  linarith

/-- Pointwise absolute bound for the signed kernel; no cancellation
assumption is needed for the off-resonant terms. -/
theorem abs_signed_localKernel_le (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    |(moebiusReal a * moebiusReal b) * localKernel a b| ≤
      (Nat.gcd a b : ℝ)^2 / (12*(a : ℝ)*(b : ℝ)) := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hgR : (1 : ℝ) ≤ (Nat.gcd a b : ℝ) := by exact_mod_cast (show 1 ≤ Nat.gcd a b by omega)
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hnum : 0 ≤ (Nat.gcd a b : ℝ)^2 - 1 := by nlinarith
  have hden : 0 < 12*(a : ℝ)*(b : ℝ) := by positivity
  have hw : |moebiusReal a * moebiusReal b| ≤ 1 := by
    rw [abs_mul]
    calc
      _ ≤ 1*1 := mul_le_mul (moebiusReal_abs_le_one a)
        (moebiusReal_abs_le_one b) (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hk : 0 ≤ localKernel a b := by
    unfold localKernel
    exact div_nonneg hnum hden.le
  rw [abs_mul, abs_of_nonneg hk]
  calc
    _ ≤ 1 * localKernel a b := mul_le_mul_of_nonneg_right hw hk
    _ = localKernel a b := one_mul _
    _ ≤ _ := by
      unfold localKernel
      exact div_le_div_of_nonneg_right (by linarith) hden.le

/-! ## Aggregation of the local resonance and nonresonance errors -/

/-- The squarefree window count is the sum of the actual arithmetic weights
on the local interval, not merely an asymptotic approximation. -/
theorem windowCount_eq_weight_sum (B H q : ℕ) :
    windowCount B H q =
      ∑ a ∈ localWindow B H, coprimeSquarefreeWeight a 1 q := by
  classical
  have hsub : squarefreeSet B q ⊆ squarefreeSet (B+H) q := by
    intro a ha
    obtain ⟨hp, hb, hc, hs⟩ := (mem_squarefreeSet a B q).mp ha
    exact (mem_squarefreeSet a (B+H) q).mpr ⟨hp, by omega, hc, hs⟩
  have hset : squarefreeSet (B+H) q \ squarefreeSet B q =
      (localWindow B H).filter (fun a => a.Coprime q ∧ Squarefree a) := by
    ext a
    by_cases hc : a.Coprime q <;> by_cases hs : Squarefree a <;>
      simp [Finset.mem_sdiff, mem_squarefreeSet, mem_localWindow, hc, hs] <;> omega
  unfold windowCount
  rw [count_eq_squarefreeSet_card, count_eq_squarefreeSet_card,
    ← Nat.cast_sub (Finset.card_le_card hsub), ← Finset.card_sdiff_of_subset hsub, hset]
  simp only [coprimeSquarefreeWeight_eq_indicator, Nat.coprime_one_right, true_and]
  rw [← Finset.sum_filter]
  simp

/-- The nonresonant squared-GCD mass, with a zero contribution on the
exact resonance. -/
noncomputable def offResonanceGcdMass (B H n : ℕ) : ℝ :=
  ∑ a ∈ localWindow B H, ∑ b ∈ localWindow (n*B) (n*H),
    if b = n*a then 0 else (Nat.gcd a b : ℝ)^2

/-- A common divisor contributes d² for each pair of its multiples. -/
theorem sum_common_multiple_weight (B H C K d : ℕ) :
    (∑ a ∈ localWindow B H, ∑ b ∈ localWindow C K,
      if d ∣ a ∧ d ∣ b then (d : ℝ)^2 else 0) =
      (((localWindow B H).filter (fun a => d ∣ a)).card : ℝ) *
      (((localWindow C K).filter (fun b => d ∣ b)).card : ℝ) * (d : ℝ)^2 := by
  classical
  calc
    _ = ∑ a ∈ localWindow B H, if d ∣ a then
        (((localWindow C K).filter (fun b => d ∣ b)).card : ℝ) * (d : ℝ)^2
        else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : d ∣ a
      · simp only [ha, true_and, if_true]
        rw [← Finset.sum_filter]
        simp [nsmul_eq_mul]
      · simp [ha]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [nsmul_eq_mul, mul_assoc]

/-- Every nonresonant GCD is among the common divisors up to nH.
Summing their squares is bounded by the corresponding sum over all
pairs of multiples of each such divisor. -/
theorem offResonanceGcdMass_le_divisor_sum (B H n : ℕ) (hn : 0 < n) :
    offResonanceGcdMass B H n ≤
      ∑ d ∈ Finset.Icc 1 (n*H),
        (((localWindow B H).filter (fun a => d ∣ a)).card : ℝ) *
        (((localWindow (n*B) (n*H)).filter (fun b => d ∣ b)).card : ℝ) * (d : ℝ)^2 := by
  classical
  unfold offResonanceGcdMass
  calc
    _ ≤ ∑ a ∈ localWindow B H, ∑ b ∈ localWindow (n*B) (n*H),
        ∑ d ∈ Finset.Icc 1 (n*H), if d ∣ a ∧ d ∣ b then (d : ℝ)^2 else 0 := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      by_cases he : b = n*a
      · rw [if_pos he]
        apply Finset.sum_nonneg
        intro d _
        split <;> positivity
      · rw [if_neg he]
        have hap : 0 < a := by
          have := (mem_localWindow a B H).mp ha
          omega
        have hg := Nat.gcd_pos_of_pos_left b hap
        have hgmem : Nat.gcd a b ∈ Finset.Icc 1 (n*H) :=
          Finset.mem_Icc.mpr ⟨by omega, nonresonant_gcd_le B H n a b hn ha hb he⟩
        have hsingle := Finset.single_le_sum
          (f := fun d : ℕ => if d ∣ a ∧ d ∣ b then (d : ℝ)^2 else 0)
          (fun d _ => by split <;> positivity) hgmem
        simpa only [Nat.gcd_dvd_left, Nat.gcd_dvd_right, and_self, if_true] using hsingle
    _ = ∑ a ∈ localWindow B H, ∑ d ∈ Finset.Icc 1 (n*H),
        ∑ b ∈ localWindow (n*B) (n*H), if d ∣ a ∧ d ∣ b then (d : ℝ)^2 else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ d ∈ Finset.Icc 1 (n*H), ∑ a ∈ localWindow B H,
        ∑ b ∈ localWindow (n*B) (n*H), if d ∣ a ∧ d ∣ b then (d : ℝ)^2 else 0 := by
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      exact sum_common_multiple_weight B H (n*B) (n*H) d

/-- The product of two multiple counts, after multiplication by d²,
is bounded by the product of the two expanded window lengths. -/
theorem common_multiple_weight_le (B H C K d : ℕ) (hd : 0 < d) :
    (((localWindow B H).filter (fun a => d ∣ a)).card : ℝ) *
      (((localWindow C K).filter (fun b => d ∣ b)).card : ℝ) * (d : ℝ)^2 ≤
      ((H : ℝ) + (d : ℝ)) * ((K : ℝ) + (d : ℝ)) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  calc
    _ ≤ ((H : ℝ)/(d : ℝ)+1) * ((K : ℝ)/(d : ℝ)+1) * (d : ℝ)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul (localWindow_multiples_card_le B H d hd)
        (localWindow_multiples_card_le C K d hd) (by positivity) (by positivity)
    _ = _ := by field_simp <;> ring

/-- Uniform cubic bound. No sign cancellation of the Möbius function is
needed away from resonance. -/
theorem offResonanceGcdMass_le (B H n : ℕ) (hn : 0 < n) :
    offResonanceGcdMass B H n ≤
      2 * (n : ℝ)^2 * ((n : ℝ)+1) * (H : ℝ)^3 := by
  have h := offResonanceGcdMass_le_divisor_sum B H n hn
  apply h.trans
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 (n*H),
        (((n : ℝ)+1)*(H : ℝ)) * (2*(n : ℝ)*(H : ℝ)) := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hd1, hd2⟩ := Finset.mem_Icc.mp hd
      have hdpos : 0 < d := by omega
      have hdR : (d : ℝ) ≤ (n : ℝ)*(H : ℝ) := by exact_mod_cast hd2
      apply (common_multiple_weight_le B H (n*B) (n*H) d hdpos).trans
      rw [Nat.cast_mul]
      apply mul_le_mul
      · nlinarith only [hdR]
      · linarith
      · positivity
      · positivity
    _ = _ := by
      simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.cast_mul]
      <;> ring

/-- The actual nonresonant signed contribution of the covariance kernel. -/
noncomputable def offResonanceMoment (B H n : ℕ) : ℝ :=
  ∑ a ∈ localWindow B H, ∑ b ∈ localWindow (n*B) (n*H),
    if b = n*a then 0 else (moebiusReal a * moebiusReal b) * localKernel a b

/-- Transfer the cubic GCD bound to the covariance, with the exact
denominator supplied by the lower endpoints of the two windows. -/
theorem abs_offResonanceMoment_le (B H n : ℕ) (hB : 0 < B) (hn : 0 < n) :
    |offResonanceMoment B H n| ≤
      (2 * (n : ℝ)^2 * ((n : ℝ)+1) * (H : ℝ)^3) /
        (12*(n : ℝ)*(B : ℝ)^2) := by
  let D : ℝ := 12*(n : ℝ)*(B : ℝ)^2
  have hD : 0 < D := by dsimp [D]; positivity
  have hpoint : |offResonanceMoment B H n| ≤ offResonanceGcdMass B H n / D := by
    unfold offResonanceMoment offResonanceGcdMass
    rw [Finset.sum_div]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro a ha
    rw [Finset.sum_div]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro b hb
    by_cases he : b = n*a
    · simp [he]
    · rw [if_neg he, if_neg he]
      have hap := (mem_localWindow a B H).mp ha
      have hbp := (mem_localWindow b (n*B) (n*H)).mp hb
      have ha0 : 0 < a := by omega
      have hb0 : 0 < b := by omega
      have haR : (B : ℝ) ≤ (a : ℝ) := by exact_mod_cast hap.1.le
      have hbR : (n : ℝ)*(B : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbp.1.le
      apply (abs_signed_localKernel_le a b ha0 hb0).trans
      apply div_le_div_of_nonneg_left (sq_nonneg _) hD
      dsimp [D]
      calc
        _ = (12*(B : ℝ))*((n : ℝ)*(B : ℝ)) := by ring
        _ ≤ (12*(a : ℝ))*(b : ℝ) := by
          apply mul_le_mul (by linarith) hbR <;> positivity
  exact hpoint.trans (div_le_div_of_nonneg_right (offResonanceGcdMass_le B H n hn) hD.le)

/-- The exact resonant contribution, indexed only by the first window. -/
noncomputable def resonanceMoment (B H n : ℕ) : ℝ :=
  ∑ a ∈ localWindow B H, (moebiusReal a * moebiusReal (n*a)) * localKernel a (n*a)

/-- The exact splitting of the empirical covariance into resonant and
nonresonant contributions. -/
theorem localCrossMoment_eq_resonance_add_off (B H n T : ℕ)
    (hn : 0 < n) (hT : 0 < T)
    (hA : ∀ a ∈ localWindow B H, a ∣ T)
    (hD : ∀ b ∈ localWindow (n*B) (n*H), b ∣ T) :
    localCrossMoment B H (n*B) (n*H) T =
      resonanceMoment B H n + offResonanceMoment B H n := by
  classical
  rw [localCrossMoment_eq_kernel_sum B H (n*B) (n*H) T hT hA hD]
  unfold resonanceMoment offResonanceMoment
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' := (mem_localWindow a B H).mp ha
  have hm : n*a ∈ localWindow (n*B) (n*H) := by
    apply (mem_localWindow _ _ _).mpr
    exact ⟨Nat.mul_lt_mul_of_pos_left ha'.1 hn,
      by simpa [Nat.mul_add] using Nat.mul_le_mul_left n ha'.2⟩
  let f : ℕ → ℝ := fun b => (moebiusReal a * moebiusReal b) * localKernel a b
  change (∑ b ∈ localWindow (n*B) (n*H), f b) =
    f (n*a) + ∑ b ∈ localWindow (n*B) (n*H), if b = n*a then 0 else f b
  have hs : (∑ b ∈ localWindow (n*B) (n*H),
      if b = n*a then f b else 0) = f (n*a) := by
    rw [Finset.sum_eq_single (n*a)]
    · simp
    · intro b _ hne
      simp [hne]
    · intro h
      exact (h hm).elim
  rw [← hs, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  by_cases he : b = n*a <;> simp [he]

/-- The resonance correction is bounded uniformly by H/(12n B²). -/
theorem resonanceMoment_sub_count_le (B H n : ℕ) (hB : 0 < B) (hn : 0 < n) :
    |resonanceMoment B H n -
      moebiusReal n / (12*(n : ℝ)) * windowCount B H n| ≤
      (H : ℝ)/(12*(n : ℝ)*(B : ℝ)^2) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  unfold resonanceMoment
  rw [windowCount_eq_weight_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ a ∈ localWindow B H, 1/(12*(n : ℝ)*(B : ℝ)^2) := by
      apply Finset.sum_le_sum
      intro a ha
      have ha' := (mem_localWindow a B H).mp ha
      have ha0 : 0 < a := by omega
      have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha0
      have habR : (B : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha'.1.le
      rw [resonant_moebius_product, localKernel_resonance a n ha0 hn]
      have he :
          moebiusReal n * coprimeSquarefreeWeight a 1 n *
              ((1-1/(a : ℝ)^2)/(12*(n : ℝ))) -
            moebiusReal n/(12*(n : ℝ)) * coprimeSquarefreeWeight a 1 n =
          -(moebiusReal n * coprimeSquarefreeWeight a 1 n *
              (1/(12*(n : ℝ)*(a : ℝ)^2))) := by
        field_simp <;> ring
      rw [he, abs_neg, abs_mul, abs_mul]
      have hw : |coprimeSquarefreeWeight a 1 n| ≤ 1 := by
        rw [coprimeSquarefreeWeight_eq_indicator]
        split <;> norm_num
      rw [abs_of_nonneg (by positivity : 0 ≤ 1/(12*(n : ℝ)*(a : ℝ)^2))]
      calc
        _ ≤ (1*1) * (1/(12*(n : ℝ)*(a : ℝ)^2)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul (moebiusReal_abs_le_one n) hw (abs_nonneg _) (by norm_num)
        _ ≤ _ := by
          rw [one_mul, one_mul]
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          gcongr
    _ = _ := by simp [nsmul_eq_mul, localWindow_card, div_eq_mul_inv]

/-- Explicit covariance error against the exact squarefree window count.
This is the finite quantitative estimate underlying the local limit. -/
theorem localCrossMoment_sub_count_le (B H n T : ℕ)
    (hB : 0 < B) (hn : 0 < n) (hT : 0 < T)
    (hA : ∀ a ∈ localWindow B H, a ∣ T)
    (hD : ∀ b ∈ localWindow (n*B) (n*H), b ∣ T) :
    |localCrossMoment B H (n*B) (n*H) T -
        moebiusReal n/(12*(n : ℝ)) * windowCount B H n| ≤
      (H : ℝ)/(12*(n : ℝ)*(B : ℝ)^2) +
      (2*(n : ℝ)^2*((n : ℝ)+1)*(H : ℝ)^3)/(12*(n : ℝ)*(B : ℝ)^2) := by
  rw [localCrossMoment_eq_resonance_add_off B H n T hn hT hA hD]
  calc
    _ = |(resonanceMoment B H n -
        moebiusReal n/(12*(n : ℝ)) * windowCount B H n) +
        offResonanceMoment B H n| := by congr 1 <;> ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add (resonanceMoment_sub_count_le B H n hB hn)
      (abs_offResonanceMoment_le B H n hB hn)

/-! ## Density substitution and normalization of the local covariance -/

/-- The window signal is precisely the difference of the centered cutoff
rounding errors, on any sampling period. -/
theorem localCenteredSignal_eq_cutoff_difference (B H T m : ℕ) :
    localCenteredSignal B H T m =
      (roundingError m (B+H) - empiricalErrorMean (B+H) T) -
      (roundingError m B - empiricalErrorMean B T) := by
  classical
  rw [centered_roundingError_eq_centeredModular_sum,
    centered_roundingError_eq_centeredModular_sum]
  let I := Finset.Icc 1 (B+H)
  let J := Finset.Icc 1 B
  let f := fun a : ℕ => moebiusReal a * centeredModularFraction m a T
  have hsub : J ⊆ I := by
    intro a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
    exact Finset.mem_Icc.mpr ⟨ha1, by omega⟩
  have hset : I \ J = localWindow B H := by
    ext a
    simp only [I, J, Finset.mem_sdiff, Finset.mem_Icc, mem_localWindow]
    omega
  have hsplit : (∑ a ∈ I \ J, f a) + (∑ a ∈ J, f a) = ∑ a ∈ I, f a :=
    Finset.sum_sdiff hsub
  rw [hset] at hsplit
  change (∑ a ∈ localWindow B H, f a) =
    (∑ a ∈ I, f a) - (∑ a ∈ J, f a)
  linarith

/-- On a common complete period the window signal is the increment of
the elected arithmetically centered fractional-part signal. -/
theorem localCenteredSignal_eq_explicit_increment (B H T m : ℕ)
    (hT : 0 < T) (hA : ∀ a ∈ localWindow B H, a ∣ T) :
    localCenteredSignal B H T m =
      ∑ a ∈ localWindow B H, moebiusReal a *
        ((((m % a : ℕ) : ℝ) / (a : ℝ)) -
          (((a-1 : ℕ) : ℝ) / (2*(a : ℝ)))) := by
  unfold localCenteredSignal
  apply Finset.sum_congr rfl
  intro a ha
  have ha0 : 0 < a := by
    have := (mem_localWindow a B H).mp ha
    omega
  rw [centeredModularFraction_common_period m a T ha0 hT (hA a ha)]

/-- Explicit unnormalized covariance error after replacing the exact
squarefree count by the already established density. -/
noncomputable def localDensityError (B H n : ℕ) : ℝ :=
  (H : ℝ)/(12*(n : ℝ)*(B : ℝ)^2) +
  (2*(n : ℝ)^2*((n : ℝ)+1)*(H : ℝ)^3)/(12*(n : ℝ)*(B : ℝ)^2) +
  (4*((Nat.sqrt (B+H) : ℝ)+(Nat.sqrt B : ℝ))*(n.divisors.card : ℝ)) /
    (12*(n : ℝ))

theorem localDensityError_nonneg (B H n : ℕ) :
    0 ≤ localDensityError B H n := by
  unfold localDensityError
  positivity

theorem localCrossMoment_sub_density_le (B H n T : ℕ)
    (hB : 0 < B) (hn : 0 < n) (hT : 0 < T)
    (hA : ∀ a ∈ localWindow B H, a ∣ T)
    (hD : ∀ b ∈ localWindow (n*B) (n*H), b ∣ T) :
    |localCrossMoment B H (n*B) (n*H) T -
      moebiusReal n/(12*(n : ℝ)) * ((H : ℝ)*squarefreeDensity n)| ≤
        localDensityError B H n := by
  have hcount := windowCount_sub_density_le B H n hB hn
  have hlocal := localCrossMoment_sub_count_le B H n T hB hn hT hA hD
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hDpos : 0 < 12*(n : ℝ) := by positivity
  have hw : |moebiusReal n/(12*(n : ℝ))| ≤ 1/(12*(n : ℝ)) := by
    rw [abs_div, abs_of_nonneg hDpos.le]
    exact div_le_div_of_nonneg_right (moebiusReal_abs_le_one n) hDpos.le
  have hterm :
      |(moebiusReal n/(12*(n : ℝ))) *
        (windowCount B H n - (H : ℝ)*squarefreeDensity n)| ≤
      (4*((Nat.sqrt (B+H) : ℝ)+(Nat.sqrt B : ℝ))*(n.divisors.card : ℝ)) /
        (12*(n : ℝ)) := by
    rw [abs_mul]
    calc
      _ ≤ (1/(12*(n : ℝ))) *
          (4*((Nat.sqrt (B+H) : ℝ)+(Nat.sqrt B : ℝ))*(n.divisors.card : ℝ)) :=
        mul_le_mul hw hcount (abs_nonneg _) (by positivity)
      _ = _ := by ring
  unfold localDensityError
  calc
    _ = |(localCrossMoment B H (n*B) (n*H) T -
        moebiusReal n/(12*(n : ℝ))*windowCount B H n) +
        (moebiusReal n/(12*(n : ℝ))) *
          (windowCount B H n - (H : ℝ)*squarefreeDensity n)| := by
      congr 1 <;> ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add hlocal hterm

/-- The covariance of the two centered windows divided by the product of
their square-root lengths. Both window lengths are positive when used. -/
noncomputable def normalizedLocalCovariance (B H n T : ℕ) : ℝ :=
  localCrossMoment B H (n*B) (n*H) T /
    ((H : ℝ)*Real.sqrt (n : ℝ))

/-- The proposed limiting covariance coefficient, before Pearson division. -/
noncomputable def localCovarianceCoefficient (n : ℕ) : ℝ :=
  moebiusReal n * squarefreeDensity n /
    (12*(n : ℝ)*Real.sqrt (n : ℝ))

noncomputable def normalizedLocalError (B H n : ℕ) : ℝ :=
  localDensityError B H n / ((H : ℝ)*Real.sqrt (n : ℝ))

theorem normalizedLocalError_nonneg (B H n : ℕ) :
    0 ≤ normalizedLocalError B H n := by
  unfold normalizedLocalError
  exact div_nonneg (localDensityError_nonneg B H n) (by positivity)

/-- The normalized cross moment is the empirical moment of signals
normalized individually by the square roots of their window lengths. -/
theorem normalizedLocalCovariance_eq_empirical (B H n T : ℕ)
    (hH : 0 < H) (hn : 0 < n) :
    normalizedLocalCovariance B H n T =
      (∑ m ∈ Finset.range T,
        (localCenteredSignal B H T m / Real.sqrt (H : ℝ)) *
        (localCenteredSignal (n*B) (n*H) T m /
          Real.sqrt ((n*H : ℕ) : ℝ))) / (T : ℝ) := by
  have hHR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsH := Real.sqrt_pos.2 hHR
  have hsn := Real.sqrt_pos.2 hnR
  have hsquare := Real.sq_sqrt hHR.le
  have hprod : Real.sqrt (H : ℝ) * Real.sqrt ((n*H : ℕ) : ℝ) =
      (H : ℝ)*Real.sqrt (n : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul hnR.le]
    calc
      _ = (Real.sqrt (H : ℝ))^2 * Real.sqrt (n : ℝ) := by ring
      _ = _ := by rw [hsquare]
  unfold normalizedLocalCovariance localCrossMoment
  rw [← hprod]
  calc
    _ = (∑ m ∈ Finset.range T,
        (localCenteredSignal B H T m *
          localCenteredSignal (n*B) (n*H) T m) /
        (Real.sqrt (H : ℝ)*Real.sqrt ((n*H : ℕ) : ℝ))) / (T : ℝ) := by
      rw [← Finset.sum_div]
      ring
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro m _
      ring

/-- Finite normalized covariance estimate with no limiting or positivity
assumption on the empirical variances. -/
theorem normalizedLocalCovariance_sub_coefficient_le (B H n T : ℕ)
    (hB : 0 < B) (hH : 0 < H) (hn : 0 < n) (hT : 0 < T)
    (hA : ∀ a ∈ localWindow B H, a ∣ T)
    (hD : ∀ b ∈ localWindow (n*B) (n*H), b ∣ T) :
    |normalizedLocalCovariance B H n T - localCovarianceCoefficient n| ≤
      normalizedLocalError B H n := by
  have hHR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnR
  have hden : 0 < (H : ℝ)*Real.sqrt (n : ℝ) := mul_pos hHR hs
  unfold normalizedLocalCovariance localCovarianceCoefficient normalizedLocalError
  calc
    _ = |(localCrossMoment B H (n*B) (n*H) T -
          moebiusReal n/(12*(n : ℝ))*((H : ℝ)*squarefreeDensity n)) /
            ((H : ℝ)*Real.sqrt (n : ℝ))| := by
      congr 1
      field_simp
      <;> ring
    _ = _ / ((H : ℝ)*Real.sqrt (n : ℝ)) := by
      rw [abs_div, abs_of_nonneg hden.le]
    _ ≤ _ := div_le_div_of_nonneg_right
      (localCrossMoment_sub_density_le B H n T hB hn hT hA hD) hden.le

/-- The common limiting variance is positive, as needed for Pearson
normalization. Its absolute zeta evaluation is not required here. -/
theorem localCovarianceCoefficient_one :
    localCovarianceCoefficient 1 = squarefreeDensity 1/12 := by
  have hm : moebiusReal 1 = 1 := by simp [moebiusReal_eq_int_cast]
  norm_num [localCovarianceCoefficient, hm]

theorem localCovarianceCoefficient_one_pos : 0 < localCovarianceCoefficient 1 := by
  rw [localCovarianceCoefficient_one]
  exact div_pos density_one_pos (by norm_num)

/-- A finite Pearson normalization lemma. If both variances lie within
f of the same positive s and f ≤ s/2, their geometric mean is within
f of s and is bounded below by s/2. -/
theorem pearson_error_of_covariance_bounds (c v w t s e f : ℝ)
    (hs : 0 < s) (hf : 0 ≤ f) (hfs : f ≤ s/2)
    (hc : |c-t| ≤ e) (hv : |v-s| ≤ f) (hw : |w-s| ≤ f) :
    0 < v ∧ 0 < w ∧
      |c/(Real.sqrt v*Real.sqrt w) - t/s| ≤
        (2/s)*(e + |t| * f / s) := by
  have hvb := abs_le.mp hv
  have hwb := abs_le.mp hw
  have hl : 0 < s-f := by linarith
  have hu : 0 ≤ s+f := by linarith
  have hv0 : 0 < v := by linarith
  have hw0 : 0 < w := by linarith
  let g := Real.sqrt v*Real.sqrt w
  have hgl : s-f ≤ g := by
    calc
      _ = (Real.sqrt (s-f))^2 := (Real.sq_sqrt hl.le).symm
      _ = Real.sqrt (s-f)*Real.sqrt (s-f) := by ring
      _ ≤ g := mul_le_mul (Real.sqrt_le_sqrt (by linarith))
        (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hgu : g ≤ s+f := by
    calc
      _ ≤ Real.sqrt (s+f)*Real.sqrt (s+f) :=
        mul_le_mul (Real.sqrt_le_sqrt (by linarith))
          (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by rw [← pow_two, Real.sq_sqrt hu]
  have hg0 : 0 < g := hl.trans_le hgl
  have hgsmall : |s-g| ≤ f := abs_le.mpr ⟨by linarith, by linarith⟩
  have hgden : s/2 ≤ g := by linarith
  have he : 0 ≤ e := (abs_nonneg _).trans hc
  have hnum : |(c-t) + t*(s-g)/s| ≤ e + |t| * f / s := by
    apply (abs_add_le _ _).trans
    rw [abs_div, abs_mul, abs_of_nonneg hs.le]
    exact add_le_add hc (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hgsmall (abs_nonneg _)) hs.le)
  refine ⟨hv0, hw0, ?_⟩
  change |c/g-t/s| ≤ _
  calc
    _ = |((c-t)+t*(s-g)/s)/g| := by
      congr 1
      field_simp
      <;> ring
    _ = |(c-t)+t*(s-g)/s| / g := by rw [abs_div, abs_of_nonneg hg0.le]
    _ ≤ (e + |t| * f / s)/g := div_le_div_of_nonneg_right hnum hg0.le
    _ ≤ (e + |t| * f / s)/(s/2) := div_le_div_of_nonneg_left
      (by positivity) (by positivity) hgden
    _ = _ := by ring

/-! ## Finite classical correlation and its arithmetic coefficient -/

/-- The normalized variance of a single local window. -/
noncomputable def localVariance (B H T : ℕ) : ℝ :=
  normalizedLocalCovariance B H 1 T

/-- Pearson correlation of the two centered normalized windows.
The finite estimate below ensures that both variances are positive. -/
noncomputable def localCorrelation (B H n T : ℕ) : ℝ :=
  normalizedLocalCovariance B H n T /
    (Real.sqrt (localVariance B H T) *
      Real.sqrt (localVariance (n*B) (n*H) T))

/-- The arithmetic coefficient of the classical limiting correlation. -/
noncomputable def classicalCorrelationCoefficient (n : ℕ) : ℝ :=
  moebiusReal n /
    (Real.sqrt (n : ℝ) * ∏ p ∈ n.primeFactors, ((p : ℝ)+1))

/-- The Möbius factor removes nonsquarefree moduli; on its remaining
support, the product of the distinct prime divisors is exactly n. -/
theorem localCovarianceCoefficient_ratio (n : ℕ) (hn : 0 < n) :
    localCovarianceCoefficient n / localCovarianceCoefficient 1 =
      classicalCorrelationCoefficient n := by
  rw [localCovarianceCoefficient_one]
  unfold localCovarianceCoefficient classicalCorrelationCoefficient
  by_cases hsf : Squarefree n
  · have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnR
    have hp : (∏ p ∈ n.primeFactors, (p : ℝ)) = (n : ℝ) := by
      calc
        _ = ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) := by
          rw [Nat.cast_prod]
        _ = _ := congrArg (fun k : ℕ => (k : ℝ))
          (Nat.prod_primeFactors_of_squarefree hsf)
    have hden : 0 < ∏ p ∈ n.primeFactors, ((p : ℝ)+1) := by
      apply Finset.prod_pos
      intro p _
      positivity
    have hδ := density_eq_prime_product n hn
    rw [Finset.prod_div_distrib, hp] at hδ
    rw [hδ]
    field_simp [density_one_pos.ne', hnR.ne', hs.ne', hden.ne']
    <;> ring
  · have hm : moebiusReal n = 0 := by
      rw [moebiusReal_eq_int_cast,
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
      norm_num
    simp [hm]

/-- Each variance is the n=1 specialization of the verified covariance
estimate, on its own actual window. -/
theorem localVariance_sub_coefficient_le (B H T : ℕ)
    (hB : 0 < B) (hH : 0 < H) (hT : 0 < T)
    (hA : ∀ a ∈ localWindow B H, a ∣ T) :
    |localVariance B H T - localCovarianceCoefficient 1| ≤
      normalizedLocalError B H 1 := by
  unfold localVariance
  apply normalizedLocalCovariance_sub_coefficient_le B H 1 T
    hB hH (by decide) hT hA
  simpa only [one_mul] using hA

/-- A common error budget for the two normalized variances. -/
noncomputable def localVarianceError (B H n : ℕ) : ℝ :=
  max (normalizedLocalError B H 1) (normalizedLocalError (n*B) (n*H) 1)

theorem localVarianceError_nonneg (B H n : ℕ) :
    0 ≤ localVarianceError B H n :=
  (normalizedLocalError_nonneg B H 1).trans (le_max_left _ _)

/-- Finite classical correlation estimate, with positivity of both
empirical variances as part of the conclusion. -/
theorem localCorrelation_sub_coefficient_le (B H n T : ℕ)
    (hB : 0 < B) (hH : 0 < H) (hn : 0 < n) (hT : 0 < T)
    (hA : ∀ a ∈ localWindow B H, a ∣ T)
    (hD : ∀ b ∈ localWindow (n*B) (n*H), b ∣ T)
    (hsmall : localVarianceError B H n ≤ localCovarianceCoefficient 1/2) :
    0 < localVariance B H T ∧ 0 < localVariance (n*B) (n*H) T ∧
      |localCorrelation B H n T - classicalCorrelationCoefficient n| ≤
        (2/localCovarianceCoefficient 1) *
          (normalizedLocalError B H n +
            |localCovarianceCoefficient n| * localVarianceError B H n /
              localCovarianceCoefficient 1) := by
  have hc := normalizedLocalCovariance_sub_coefficient_le B H n T hB hH hn hT hA hD
  have hv := localVariance_sub_coefficient_le B H T hB hH hT hA
  have hw := localVariance_sub_coefficient_le (n*B) (n*H) T
    (Nat.mul_pos hn hB) (Nat.mul_pos hn hH) hT hD
  have hv' : |localVariance B H T - localCovarianceCoefficient 1| ≤
      localVarianceError B H n := hv.trans (le_max_left _ _)
  have hw' : |localVariance (n*B) (n*H) T - localCovarianceCoefficient 1| ≤
      localVarianceError B H n := hw.trans (le_max_right _ _)
  have h := pearson_error_of_covariance_bounds _ _ _ _ _ _ _
    localCovarianceCoefficient_one_pos (localVarianceError_nonneg B H n)
    hsmall hc hv' hw'
  rw [localCovarianceCoefficient_ratio n hn] at h
  exact h

/-- The natural square root is bounded by the real square root. -/
theorem natSqrt_cast_le_realSqrt (B : ℕ) :
    (Nat.sqrt B : ℝ) ≤ Real.sqrt (B : ℝ) := by
  have h := Nat.sqrt_le' B
  have hR : (Nat.sqrt B : ℝ)^2 ≤ (B : ℝ) := by
    exact_mod_cast (show (Nat.sqrt B)^2 ≤ B by simpa [pow_two] using h)
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ (B : ℝ) by positivity)
  have hn : 0 ≤ (Nat.sqrt B : ℝ) := by positivity
  have hr := Real.sqrt_nonneg (B : ℝ)
  nlinarith only [hR, hs, hn, hr]

/-- A simple rate majorant for the mesoscopic regime. -/
noncomputable def localRate (B H : ℕ) : ℝ :=
  1/(B : ℝ)^2 + (H : ℝ)^2/(B : ℝ)^2 + Real.sqrt (B : ℝ)/(H : ℝ)

theorem localRate_nonneg (B H : ℕ) : 0 ≤ localRate B H := by
  unfold localRate
  positivity

/-- An explicit (nonoptimal) modulus-dependent constant for the
normalized covariance error. The three terms of localRate are
the modular correction, off-resonance mass and density error. -/
theorem normalizedLocalError_le_rate (B H n : ℕ)
    (hB : 0 < B) (hH : 0 < H) (hn : 0 < n) (hHB : H ≤ B) :
    normalizedLocalError B H n ≤
      ((n : ℝ)*((n : ℝ)+1) + (n.divisors.card : ℝ) + 1) * localRate B H := by
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hHR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnr : (0 : ℝ) < (n : ℝ) := by linarith
  have hs : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt hnR
  have hspos : 0 < Real.sqrt (n : ℝ) := by linarith
  have hBHR : ((B+H : ℕ) : ℝ) ≤ 4*(B : ℝ) := by
    have hh : (H : ℝ) ≤ (B : ℝ) := by exact_mod_cast hHB
    push_cast
    linarith
  have hsq : (Nat.sqrt (B+H) : ℝ) ≤ 2*Real.sqrt (B : ℝ) := by
    apply (natSqrt_cast_le_realSqrt (B+H)).trans
    calc
      _ ≤ Real.sqrt (4*(B : ℝ)) := Real.sqrt_le_sqrt hBHR
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
                  norm_num
  have hsqsum : (Nat.sqrt (B+H) : ℝ)+(Nat.sqrt B : ℝ) ≤
      3*Real.sqrt (B : ℝ) := by
    linarith [natSqrt_cast_le_realSqrt B]
  have hden : 1 ≤ 12*(n : ℝ)*Real.sqrt (n : ℝ) := by
    have hh := mul_le_mul hnR hs (by norm_num) (by linarith)
    nlinarith only [hh]
  have hcubic : (2*(n : ℝ)^2*((n : ℝ)+1)) /
      (12*(n : ℝ)*Real.sqrt (n : ℝ)) ≤ (n : ℝ)*((n : ℝ)+1) := by
    apply (div_le_iff₀ (by positivity)).2
    have ht : 0 ≤ (n : ℝ)^2*((n : ℝ)+1) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hs ht
    nlinarith only [hmul, ht]
  have hlinear : 1/(12*(n : ℝ)*Real.sqrt (n : ℝ)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).2
    simpa using hden
  have hdensity : 4*((Nat.sqrt (B+H) : ℝ)+(Nat.sqrt B : ℝ)) /
      (12*(n : ℝ)*Real.sqrt (n : ℝ)) ≤ Real.sqrt (B : ℝ) := by
    apply (div_le_iff₀ (by positivity)).2
    have hh := mul_le_mul hnR hs (by norm_num) (by linarith)
    have hprod := mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg (B : ℝ))
    nlinarith only [hprod, hsqsum]
  unfold normalizedLocalError localDensityError localRate
  calc
    _ = (1/(12*(n : ℝ)*Real.sqrt (n : ℝ))) * (1/(B : ℝ)^2) +
        ((2*(n : ℝ)^2*((n : ℝ)+1))/(12*(n : ℝ)*Real.sqrt (n : ℝ))) *
          ((H : ℝ)^2/(B : ℝ)^2) +
        (4*((Nat.sqrt (B+H) : ℝ)+(Nat.sqrt B : ℝ)) /
          (12*(n : ℝ)*Real.sqrt (n : ℝ))) * ((n.divisors.card : ℝ)/(H : ℝ)) := by
      field_simp
      <;> ring
    _ ≤ 1*(1/(B : ℝ)^2) +
        ((n : ℝ)*((n : ℝ)+1))*((H : ℝ)^2/(B : ℝ)^2) +
        Real.sqrt (B : ℝ)*((n.divisors.card : ℝ)/(H : ℝ)) := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hlinear (by positivity))
        (mul_le_mul_of_nonneg_right hcubic (by positivity)))
        (mul_le_mul_of_nonneg_right hdensity (by positivity))
    _ ≤ _ := by
      have h1 : 0 ≤ 1/(B : ℝ)^2 := by positivity
      have h2 : 0 ≤ (H : ℝ)^2/(B : ℝ)^2 := by positivity
      have h3 : 0 ≤ Real.sqrt (B : ℝ)/(H : ℝ) := by positivity
      have hc : 0 ≤ (n : ℝ)*((n : ℝ)+1) := by positivity
      have ht : 0 ≤ (n.divisors.card : ℝ) := by positivity
      calc
        _ = 1*(1/(B : ℝ)^2) + ((n : ℝ)*((n : ℝ)+1))*((H : ℝ)^2/(B : ℝ)^2) +
            (n.divisors.card : ℝ)*(Real.sqrt (B : ℝ)/(H : ℝ)) := by ring
        _ ≤ ((n : ℝ)*((n : ℝ)+1) + (n.divisors.card : ℝ) + 1) *
              (1/(B : ℝ)^2) +
            ((n : ℝ)*((n : ℝ)+1) + (n.divisors.card : ℝ) + 1) *
              ((H : ℝ)^2/(B : ℝ)^2) +
            ((n : ℝ)*((n : ℝ)+1) + (n.divisors.card : ℝ) + 1) *
              (Real.sqrt (B : ℝ)/(H : ℝ)) := by
          apply add_le_add
          · apply add_le_add
            · exact mul_le_mul_of_nonneg_right (by linarith) h1
            · exact mul_le_mul_of_nonneg_right (by linarith) h2
          · exact mul_le_mul_of_nonneg_right (by linarith) h3
        _ = _ := by ring

/-! ## Mesoscopic classical correlation limit -/

open Filter
open scoped Topology

/-- Scaling both endpoints of the window cannot increase the rate majorant. -/
theorem localRate_scaled_le (B H n : ℕ) (hB : 0 < B) (hH : 0 < H)
    (hn : 0 < n) :
    localRate (n*B) (n*H) ≤ localRate B H := by
  have hb : (0 : ℝ) < B := by exact_mod_cast hB
  have hh : (0 : ℝ) < H := by exact_mod_cast hH
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hs : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    have h := Real.sq_sqrt hn0.le
    have h' := Real.sqrt_nonneg (n : ℝ)
    nlinarith only [h, h', hn1]
  unfold localRate
  push_cast
  have h₁ : 1/((n : ℝ)*(B : ℝ))^2 ≤ 1/(B : ℝ)^2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hn1 hb.le
    rw [one_mul] at hmul
    nlinarith only [hmul, hb, sq_nonneg ((n : ℝ)*(B : ℝ)-(B : ℝ))]
  have h₂ : ((n : ℝ)*(H : ℝ))^2/((n : ℝ)*(B : ℝ))^2 =
      (H : ℝ)^2/(B : ℝ)^2 := by
    field_simp
    <;> ring
  have h₃ : Real.sqrt ((n : ℝ)*(B : ℝ))/((n : ℝ)*(H : ℝ)) ≤
      Real.sqrt (B : ℝ)/(H : ℝ) := by
    rw [Real.sqrt_mul hn0.le]
    calc
      _ ≤ ((n : ℝ)*Real.sqrt (B : ℝ))/((n : ℝ)*(H : ℝ)) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)) (by positivity)
      _ = _ := by field_simp
  rw [h₂]
  exact add_le_add (add_le_add h₁ le_rfl) h₃

/-- Both normalized window variances obey the same rate bound, uniformly
in the fixed positive scale n. -/
theorem localVarianceError_le_rate (B H n : ℕ)
    (hB : 0 < B) (hH : 0 < H) (hn : 0 < n) (hHB : H ≤ B) :
    localVarianceError B H n ≤ 4*localRate B H := by
  have h₁ := normalizedLocalError_le_rate B H 1 hB hH (by decide) hHB
  have h₂ := normalizedLocalError_le_rate (n*B) (n*H) 1
    (Nat.mul_pos hn hB) (Nat.mul_pos hn hH) (by decide)
    (Nat.mul_le_mul_left n hHB)
  have h₁' : normalizedLocalError B H 1 ≤ 4*localRate B H := by
    norm_num at h₁ ⊢
    exact h₁
  have h₂' : normalizedLocalError (n*B) (n*H) 1 ≤
      4*localRate (n*B) (n*H) := by
    norm_num at h₂ ⊢
    exact h₂
  unfold localVarianceError
  exact max_le h₁' (h₂'.trans
    (mul_le_mul_of_nonneg_left (localRate_scaled_le B H n hB hH hn) (by norm_num)))

/-- An explicit finite modulus-dependent Pearson error constant. -/
noncomputable def classicalRateConstant (n : ℕ) : ℝ :=
  (2/localCovarianceCoefficient 1) *
    ((n : ℝ)*((n : ℝ)+1) + (n.divisors.card : ℝ) + 1 +
      4 * |localCovarianceCoefficient n| / localCovarianceCoefficient 1)

theorem classicalRateConstant_nonneg (n : ℕ) : 0 ≤ classicalRateConstant n := by
  have hs := localCovarianceCoefficient_one_pos
  unfold classicalRateConstant
  positivity

/-- Quantitative classical correlation theorem at finite cutoffs.
The small-rate condition guarantees genuine positive variances. -/
theorem localCorrelation_sub_coefficient_le_rate (B H n T : ℕ)
    (hB : 0 < B) (hH : 0 < H) (hn : 0 < n) (hHB : H ≤ B)
    (hT : 0 < T)
    (hA : ∀ a ∈ localWindow B H, a ∣ T)
    (hD : ∀ b ∈ localWindow (n*B) (n*H), b ∣ T)
    (hsmall : 4*localRate B H ≤ localCovarianceCoefficient 1/2) :
    0 < localVariance B H T ∧ 0 < localVariance (n*B) (n*H) T ∧
      |localCorrelation B H n T - classicalCorrelationCoefficient n| ≤
        classicalRateConstant n * localRate B H := by
  have hv := localVarianceError_le_rate B H n hB hH hn hHB
  have hc := normalizedLocalError_le_rate B H n hB hH hn hHB
  have h := localCorrelation_sub_coefficient_le B H n T hB hH hn hT hA hD
    (hv.trans hsmall)
  have hs := localCovarianceCoefficient_one_pos
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  unfold classicalRateConstant
  calc
    _ ≤ (2/localCovarianceCoefficient 1) *
        (((n : ℝ)*((n : ℝ)+1)+(n.divisors.card : ℝ)+1)*localRate B H +
          |localCovarianceCoefficient n| * (4*localRate B H) /
            localCovarianceCoefficient 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add hc
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hv (abs_nonneg _)) hs.le
    _ = _ := by ring

/-- Any positive common period suffices; this factorial provides a
canonical such period for every positive scale. -/
def localCommonPeriod (B H n : ℕ) : ℕ := (n*(B+H)).factorial

theorem localCommonPeriod_pos (B H n : ℕ) : 0 < localCommonPeriod B H n :=
  Nat.factorial_pos _

theorem localCommonPeriod_dvd_left (B H n a : ℕ) (hn : 0 < n)
    (ha : a ∈ localWindow B H) : a ∣ localCommonPeriod B H n := by
  have ha' := (mem_localWindow a B H).mp ha
  have hle : B+H ≤ n*(B+H) := by
    have hh := Nat.mul_le_mul_right (B+H) (show 1 ≤ n by omega)
    simpa using hh
  exact Nat.dvd_factorial (by omega) (ha'.2.trans hle)

theorem localCommonPeriod_dvd_right (B H n b : ℕ)
    (hb : b ∈ localWindow (n*B) (n*H)) : b ∣ localCommonPeriod B H n := by
  have hb' := (mem_localWindow b (n*B) (n*H)).mp hb
  exact Nat.dvd_factorial (by omega) (by simpa [Nat.mul_add] using hb'.2)

/-- Convergence follows from the rate tending to zero. This statement
allows any sequence of window lengths in the mesoscopic regime. -/
theorem localCorrelation_tendsto_of_rate (H : ℕ → ℕ) (n : ℕ)
    (hn : 0 < n)
    (hH : ∀ᶠ B in atTop, 0 < H B ∧ H B ≤ B)
    (hR : Tendsto (fun B : ℕ => localRate B (H B)) atTop (𝓝 0)) :
    Tendsto (fun B : ℕ => localCorrelation B (H B) n
      (localCommonPeriod B (H B) n)) atTop (𝓝 (classicalCorrelationCoefficient n)) := by
  rw [Metric.tendsto_nhds] at hR ⊢
  intro ε hε
  have hs := localCovarianceCoefficient_one_pos
  have hk := classicalRateConstant_nonneg n
  let η : ℝ := min (localCovarianceCoefficient 1/8) (ε/(classicalRateConstant n+1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hB : ∀ᶠ B : ℕ in atTop, 0 < B := eventually_gt_atTop 0
  filter_upwards [hR η hη, hH, hB] with B hrate hwindow hb
  have hr0 := localRate_nonneg B (H B)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hr0] at hrate
  have hsmall : 4*localRate B (H B) ≤ localCovarianceCoefficient 1/2 := by
    have hh := hrate.trans_le (min_le_left (localCovarianceCoefficient 1/8)
      (ε/(classicalRateConstant n+1)))
    linarith
  have h := localCorrelation_sub_coefficient_le_rate B (H B) n
    (localCommonPeriod B (H B) n) hb hwindow.1 hn hwindow.2
    (localCommonPeriod_pos B (H B) n)
    (fun a ha => localCommonPeriod_dvd_left B (H B) n a hn ha)
    (fun b hb' => localCommonPeriod_dvd_right B (H B) n b hb') hsmall
  rw [Real.dist_eq]
  apply h.2.2.trans_lt
  have hh := hrate.trans_le (min_le_right (localCovarianceCoefficient 1/8)
    (ε/(classicalRateConstant n+1)))
  have hh' := (lt_div_iff₀ (by linarith : 0 < classicalRateConstant n+1)).mp hh
  nlinarith only [hh', hr0]

/-- The selected window uses the natural floor of B^(5/6). -/
noncomputable def optimalLocalWindow (B : ℕ) : ℕ :=
  ⌊(B : ℝ) ^ (5/6 : ℝ)⌋₊

/-- The natural floor does not change the rate, even at the smallest
positive cutoff: B^(5/6)/2 ≤ H ≤ B^(5/6). -/
theorem optimalLocalWindow_bounds (B : ℕ) (hB : 0 < B) :
    0 < optimalLocalWindow B ∧ optimalLocalWindow B ≤ B ∧
      (B : ℝ) ^ (5/6 : ℝ) / 2 ≤ (optimalLocalWindow B : ℝ) ∧
      (optimalLocalWindow B : ℝ) ≤ (B : ℝ) ^ (5/6 : ℝ) := by
  let x : ℝ := (B : ℝ) ^ (5/6 : ℝ)
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hb0 : (0 : ℝ) < B := by linarith
  have hx : 1 ≤ x := by
    dsimp [x]
    simpa using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hb
      (by norm_num : (0 : ℝ) ≤ 5/6)
  have hxB : x ≤ (B : ℝ) := by
    dsimp [x]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hb
      (by norm_num : (5/6 : ℝ) ≤ 1)
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hfu : x < (⌊x⌋₊ : ℝ)+1 := Nat.lt_floor_add_one x
  have hfpos : 0 < ⌊x⌋₊ := by
    by_contra h
    have hz : ⌊x⌋₊ = 0 := by omega
    rw [hz, Nat.cast_zero, zero_add] at hfu
    linarith
  have hf1 : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
    exact_mod_cast (show 1 ≤ ⌊x⌋₊ by omega)
  have hfB : ⌊x⌋₊ ≤ B := by exact_mod_cast hfl.trans hxB
  change 0 < ⌊x⌋₊ ∧ ⌊x⌋₊ ≤ B ∧ x/2 ≤ (⌊x⌋₊ : ℝ) ∧ (⌊x⌋₊ : ℝ) ≤ x
  exact ⟨hfpos, hfB, by linarith, hfl⟩

/-- The floor-window rate is bounded by 4 B^(-1/3). -/
theorem optimalLocalWindow_rate (B : ℕ) (hB : 0 < B) :
    localRate B (optimalLocalWindow B) ≤ 4*(B : ℝ)^(-1/3 : ℝ) := by
  obtain ⟨hH, hHB, hlo, hhi⟩ := optimalLocalWindow_bounds B hB
  have hb : (0 : ℝ) < B := by exact_mod_cast hB
  have hb1 : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hh : (0 : ℝ) < optimalLocalWindow B := by exact_mod_cast hH
  have hp : 0 < (B : ℝ)^(5/6 : ℝ) := Real.rpow_pos_of_pos hb _
  have h₁ : 1/(B : ℝ)^2 ≤ (B : ℝ)^(-1/3 : ℝ) := by
    have hr := Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num : (-2 : ℝ) ≤ -1/3)
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hb.le] at hr
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at hr
    simpa only [one_div] using hr
  have h₂ : (optimalLocalWindow B : ℝ)^2/(B : ℝ)^2 ≤
      (B : ℝ)^(-1/3 : ℝ) := by
    calc
      _ ≤ ((B : ℝ)^(5/6 : ℝ))^2/(B : ℝ)^2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        nlinarith only [hhi, hh, hp, sq_nonneg ((B : ℝ)^(5/6 : ℝ) -
          (optimalLocalWindow B : ℝ))]
      _ = (B : ℝ)^((5/6 : ℝ)*2)/(B : ℝ)^(2 : ℝ) := by
        rw [Real.rpow_mul hb.le]
        norm_num [Real.rpow_natCast]
      _ = _ := by rw [← Real.rpow_sub hb]; congr 1 <;> norm_num
  have h₃ : Real.sqrt (B : ℝ)/(optimalLocalWindow B : ℝ) ≤
      2*(B : ℝ)^(-1/3 : ℝ) := by
    calc
      _ ≤ Real.sqrt (B : ℝ)/((B : ℝ)^(5/6 : ℝ)/2) :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hlo
      _ = 2*((B : ℝ)^(1/2 : ℝ)/(B : ℝ)^(5/6 : ℝ)) := by
        rw [Real.sqrt_eq_rpow]
        ring
      _ = _ := by rw [← Real.rpow_sub hb]; congr 1 <;> norm_num
  unfold localRate
  linarith only [h₁, h₂, h₃]

/-- The selected window gives the quantitative B^(-1/3) bound whenever
the explicit rate is small enough for Pearson normalization. -/
theorem optimalLocalCorrelation_error_le (B n : ℕ)
    (hB : 0 < B) (hn : 0 < n)
    (hsmall : 16*(B : ℝ)^(-1/3 : ℝ) ≤ localCovarianceCoefficient 1/2) :
    |localCorrelation B (optimalLocalWindow B) n
        (localCommonPeriod B (optimalLocalWindow B) n) -
      classicalCorrelationCoefficient n| ≤
        4*classicalRateConstant n*(B : ℝ)^(-1/3 : ℝ) := by
  obtain ⟨hH, hHB, _, _⟩ := optimalLocalWindow_bounds B hB
  have hr := optimalLocalWindow_rate B hB
  have hsmall' : 4*localRate B (optimalLocalWindow B) ≤ localCovarianceCoefficient 1/2 := by
    linarith only [hr, hsmall]
  have h := localCorrelation_sub_coefficient_le_rate B (optimalLocalWindow B) n
    (localCommonPeriod B (optimalLocalWindow B) n) hB hH hn hHB
    (localCommonPeriod_pos B _ n)
    (fun a ha => localCommonPeriod_dvd_left B _ n a hn ha)
    (fun b hb => localCommonPeriod_dvd_right B _ n b hb) hsmall'
  calc
    _ ≤ classicalRateConstant n*localRate B (optimalLocalWindow B) := h.2.2
    _ ≤ classicalRateConstant n*(4*(B : ℝ)^(-1/3 : ℝ)) :=
      mul_le_mul_of_nonneg_left hr (classicalRateConstant_nonneg n)
    _ = _ := by ring

/-- The explicit rate majorant for the chosen window tends to zero. -/
theorem optimalLocalRate_tendsto :
    Tendsto (fun B : ℕ => localRate B (optimalLocalWindow B)) atTop (𝓝 0) := by
  have hp' : Tendsto (fun B : ℕ => (B : ℝ)^(-(1/3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/3)).comp
      tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun B : ℕ => (B : ℝ)^(-1/3 : ℝ)) atTop (𝓝 0) := by
    rw [show (-1/3 : ℝ) = -(1/3 : ℝ) by ring]
    exact hp'
  have h4 : Tendsto (fun B : ℕ => 4*(B : ℝ)^(-1/3 : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul hp
  rw [Metric.tendsto_nhds] at h4 ⊢
  intro ε hε
  have hB : ∀ᶠ B : ℕ in atTop, 0 < B := eventually_gt_atTop 0
  filter_upwards [h4 ε hε, hB] with B hεB hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (localRate_nonneg B _)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : 0 ≤ 4*(B : ℝ)^(-1/3 : ℝ))] at hεB
  exact (optimalLocalWindow_rate B hb).trans_lt hεB

/-- The elected classical correlation limit for the explicit floor window. -/
theorem optimalLocalCorrelation_tendsto (n : ℕ) (hn : 0 < n) :
    Tendsto (fun B : ℕ => localCorrelation B (optimalLocalWindow B) n
      (localCommonPeriod B (optimalLocalWindow B) n))
      atTop (𝓝 (classicalCorrelationCoefficient n)) := by
  apply localCorrelation_tendsto_of_rate optimalLocalWindow n hn _ optimalLocalRate_tendsto
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with B hb
  exact ⟨(optimalLocalWindow_bounds B hb).1, (optimalLocalWindow_bounds B hb).2.1⟩

/-! ## Classical corollaries and absolute variance normalization -/

/-- The general mesoscopic hypotheses imply that the explicit rate
tends to zero. No special power-law window is necessary. -/
theorem localRate_tendsto_of_scale_ratios (H : ℕ → ℕ)
    (hsmall : Tendsto (fun B : ℕ => (H B : ℝ)/(B : ℝ)) atTop (𝓝 0))
    (hlarge : Tendsto (fun B : ℕ => Real.sqrt (B : ℝ)/(H B : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun B : ℕ => localRate B (H B)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun B : ℕ => (B : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have h₁ : Tendsto (fun B : ℕ => 1/(B : ℝ)^2) atTop (𝓝 0) := by
    simpa [one_div, inv_pow] using hinv.pow 2
  have h₂ : Tendsto (fun B : ℕ => (H B : ℝ)^2/(B : ℝ)^2) atTop (𝓝 0) := by
    simpa [div_pow] using hsmall.pow 2
  unfold localRate
  simpa using (h₁.add h₂).add hlarge

/-- Full classical mesoscopic limit under the two separate scale ratios. -/
theorem localCorrelation_tendsto_mesoscopic (H : ℕ → ℕ) (n : ℕ)
    (hn : 0 < n)
    (hH : ∀ᶠ B in atTop, 0 < H B)
    (hsmall : Tendsto (fun B : ℕ => (H B : ℝ)/(B : ℝ)) atTop (𝓝 0))
    (hlarge : Tendsto (fun B : ℕ => Real.sqrt (B : ℝ)/(H B : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun B : ℕ => localCorrelation B (H B) n
      (localCommonPeriod B (H B) n)) atTop (𝓝 (classicalCorrelationCoefficient n)) := by
  apply localCorrelation_tendsto_of_rate H n hn _
    (localRate_tendsto_of_scale_ratios H hsmall hlarge)
  have hsmall' := Metric.tendsto_nhds.mp hsmall 1 (by norm_num)
  filter_upwards [hH, hsmall', eventually_gt_atTop (0 : ℕ)] with B hh he hb
  have hbR : (0 : ℝ) < B := by exact_mod_cast hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at he
  have hle := (div_lt_iff₀ hbR).mp he
  have hhB : H B < B := by exact_mod_cast (show (H B : ℝ) < (B : ℝ) by linarith)
  exact ⟨hh, hhB.le⟩

/-- Each normalized variance converges to the same positive coefficient
under the mesoscopic rate, including the scaled window. -/
theorem localVariances_tendsto_of_rate (H : ℕ → ℕ) (n : ℕ)
    (hn : 0 < n)
    (hH : ∀ᶠ B in atTop, 0 < H B ∧ H B ≤ B)
    (hR : Tendsto (fun B : ℕ => localRate B (H B)) atTop (𝓝 0)) :
    Tendsto (fun B : ℕ => localVariance B (H B) (localCommonPeriod B (H B) n))
      atTop (𝓝 (localCovarianceCoefficient 1)) ∧
    Tendsto (fun B : ℕ => localVariance (n*B) (n*H B) (localCommonPeriod B (H B) n))
      atTop (𝓝 (localCovarianceCoefficient 1)) := by
  have h4 : Tendsto (fun B : ℕ => 4*localRate B (H B)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul hR
  have hbound (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ B : ℕ in atTop, localVarianceError B (H B) n < ε := by
    filter_upwards [Metric.tendsto_nhds.mp h4 ε hε, hH,
      eventually_gt_atTop (0 : ℕ)] with B hr hw hb
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (by have := localRate_nonneg B (H B); positivity)] at hr
    exact (localVarianceError_le_rate B (H B) n hb hw.1 hn hw.2).trans_lt hr
  constructor
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hbound ε hε, hH, eventually_gt_atTop (0 : ℕ)] with B he hw hb
    rw [Real.dist_eq]
    have hv := localVariance_sub_coefficient_le B (H B) (localCommonPeriod B (H B) n)
      hb hw.1 (localCommonPeriod_pos B (H B) n)
      (fun a ha => localCommonPeriod_dvd_left B (H B) n a hn ha)
    exact hv.trans_lt ((le_max_left _ _ : normalizedLocalError B (H B) 1 ≤
      localVarianceError B (H B) n).trans_lt he)
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hbound ε hε, hH, eventually_gt_atTop (0 : ℕ)] with B he hw hb
    rw [Real.dist_eq]
    have hv := localVariance_sub_coefficient_le (n*B) (n*H B)
      (localCommonPeriod B (H B) n) (Nat.mul_pos hn hb) (Nat.mul_pos hn hw.1)
      (localCommonPeriod_pos B (H B) n)
      (fun b hb' => localCommonPeriod_dvd_right B (H B) n b hb')
    exact hv.trans_lt ((le_max_right _ _ : normalizedLocalError (n*B) (n*H B) 1 ≤
      localVarianceError B (H B) n).trans_lt he)

/-- Absolute value of the common limiting normalized variance. -/
theorem localCovarianceCoefficient_one_eq_inv_pi :
    localCovarianceCoefficient 1 = 1/(2*Real.pi^2) := by
  rw [localCovarianceCoefficient_one, squarefreeDensity_one_eq_six_div_pi_sq]
  ring

/-- The selected window has an eventual error bound without any
additional finite-cutoff positivity premise. -/
theorem optimalLocalCorrelation_eventually_error_le (n : ℕ) (hn : 0 < n) :
    ∀ᶠ B : ℕ in atTop,
      |localCorrelation B (optimalLocalWindow B) n
          (localCommonPeriod B (optimalLocalWindow B) n) -
        classicalCorrelationCoefficient n| ≤
          4*classicalRateConstant n*(B : ℝ)^(-1/3 : ℝ) := by
  have hp : Tendsto (fun B : ℕ => (B : ℝ)^(-(1/3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/3)).comp
      tendsto_natCast_atTop_atTop
  have h16 : Tendsto (fun B : ℕ => 16*(B : ℝ)^(-1/3 : ℝ)) atTop (𝓝 0) := by
    rw [show (-1/3 : ℝ) = -(1/3 : ℝ) by ring]
    simpa using (tendsto_const_nhds (x := (16 : ℝ))).mul hp
  have hs := localCovarianceCoefficient_one_pos
  filter_upwards [Metric.tendsto_nhds.mp h16 (localCovarianceCoefficient 1/2)
    (by positivity), eventually_gt_atTop (0 : ℕ)] with B he hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at he
  exact optimalLocalCorrelation_error_le B n hb hn he.le

/-- The finite covariance is independent of the chosen complete period,
so the factorial used in the convergence theorem is not a restriction. -/
theorem localCrossMoment_period_independent (B H C K T U : ℕ)
    (hT : 0 < T) (hU : 0 < U)
    (hAT : ∀ a ∈ localWindow B H, a ∣ T)
    (hDT : ∀ b ∈ localWindow C K, b ∣ T)
    (hAU : ∀ a ∈ localWindow B H, a ∣ U)
    (hDU : ∀ b ∈ localWindow C K, b ∣ U) :
    localCrossMoment B H C K T = localCrossMoment B H C K U := by
  rw [localCrossMoment_eq_kernel_sum B H C K T hT hAT hDT,
    localCrossMoment_eq_kernel_sum B H C K U hU hAU hDU]

/-- Pearson correlation likewise is independent of the complete period. -/
theorem localCorrelation_period_independent (B H n T U : ℕ)
    (hT : 0 < T) (hU : 0 < U)
    (hAT : ∀ a ∈ localWindow B H, a ∣ T)
    (hDT : ∀ b ∈ localWindow (n*B) (n*H), b ∣ T)
    (hAU : ∀ a ∈ localWindow B H, a ∣ U)
    (hDU : ∀ b ∈ localWindow (n*B) (n*H), b ∣ U) :
    localCorrelation B H n T = localCorrelation B H n U := by
  unfold localCorrelation localVariance normalizedLocalCovariance
  simp only [one_mul]
  rw [localCrossMoment_period_independent B H (n*B) (n*H) T U hT hU hAT hDT hAU hDU,
    localCrossMoment_period_independent B H B H T U hT hU hAT hAT hAU hAU,
    localCrossMoment_period_independent (n*B) (n*H) (n*B) (n*H) T U
      hT hU hDT hDT hDU hDU]


/-! ## Shared logarithmic totient estimates and denominator majorant -/

/-- Convert the verified harmonic-error estimate into a logarithmic
bound using the pinned Mathlib harmonic-number estimate. -/
theorem restrictedTotientSum_sub_density_log_le (X q : ℕ)
    (hX : 0 < X) (hq : 0 < q) :
    |restrictedTotientSum X q - (X : ℝ)^2 / 2 * squarefreeDensity q| ≤
      (X : ℝ) * (q.divisors.card : ℝ) * (3/2 + Real.log X) := by
  have hh : (∑ d ∈ Finset.Icc 1 X, 1 / (d : ℝ)) ≤ 1 + Real.log X := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
      Rat.cast_natCast, one_div] using harmonic_le_one_add_log X
  refine (restrictedTotientSum_sub_density_le X q hX hq).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Normalize the logarithmic error by the square of the cutoff. -/
theorem restrictedTotientSum_normalized_error (X q : ℕ)
    (hX : 0 < X) (hq : 0 < q) :
    |restrictedTotientSum X q / (X : ℝ)^2 - squarefreeDensity q / 2| ≤
      (q.divisors.card : ℝ) * ((3/2 + Real.log X) / (X : ℝ)) := by
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  calc
    _ = |(restrictedTotientSum X q - (X : ℝ)^2 / 2 * squarefreeDensity q) /
        (X : ℝ)^2| := by
      congr 1 <;> field_simp [hXR.ne'] <;> ring
    _ = |restrictedTotientSum X q - (X : ℝ)^2 / 2 * squarefreeDensity q| /
        (X : ℝ)^2 := by
      rw [abs_div, abs_of_nonneg (sq_nonneg (X : ℝ))]
    _ ≤ ((X : ℝ) * (q.divisors.card : ℝ) * (3/2 + Real.log X)) /
        (X : ℝ)^2 :=
      div_le_div_of_nonneg_right
        (restrictedTotientSum_sub_density_log_le X q hX hq) (sq_nonneg _)
    _ = _ := by field_simp [hXR.ne'] <;> ring

/-- The normalized restricted totient sum has the same density as the
classical squarefree count, with the triangular factor one half. -/
theorem restrictedTotientSum_normalized_tendsto (q : ℕ) (hq : 0 < q) :
    Tendsto (fun X : ℕ => restrictedTotientSum X q / (X : ℝ)^2)
      atTop (𝓝 (squarefreeDensity q / 2)) := by
  have hlog : Tendsto (fun X : ℕ => Real.log X / (X : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun X : ℕ => (3/2 : ℝ) / (X : ℝ)) atTop (𝓝 0) :=
    Tendsto.div_atTop (a := (3/2 : ℝ)) (by simp) tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun X : ℕ => (3/2 + Real.log X) / (X : ℝ)) atTop (𝓝 0) := by
    simpa only [add_div, add_zero] using hc.add hlog
  have hrate : Tendsto (fun X : ℕ =>
      (q.divisors.card : ℝ) * ((3/2 + Real.log X) / (X : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (q.divisors.card : ℝ))).mul hr
  rw [Metric.tendsto_nhds] at hrate ⊢
  intro ε hε
  filter_upwards [hrate ε hε, eventually_gt_atTop (0 : ℕ)] with X he hX
  rw [Real.dist_eq, sub_zero] at he
  rw [Real.dist_eq]
  exact (restrictedTotientSum_normalized_error X q hX hq).trans_lt
    ((le_abs_self _).trans_lt he)

/-- A positive quadratic lower bound on the actual unrestricted totient
sum, valid eventually and independent of all subsystem indices. -/
theorem restrictedTotientSum_one_eventually_lower :
    ∀ᶠ B : ℕ in atTop,
      squarefreeDensity 1 / 4 * (B : ℝ)^2 ≤ restrictedTotientSum B 1 := by
  have ht := restrictedTotientSum_normalized_tendsto 1 (by decide)
  have he : 0 < squarefreeDensity 1 / 4 := by linarith [density_one_pos]
  filter_upwards [Metric.tendsto_nhds.mp ht _ he,
    eventually_gt_atTop (0 : ℕ)] with B hb hB
  rw [Real.dist_eq] at hb
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  apply (le_div_iff₀ (by positivity : 0 < (B : ℝ)^2)).mp
  linarith [(abs_lt.mp hb).1]

/-- Every restricted sum is nonnegative, including at a zero cutoff. -/
theorem restrictedTotientSum_nonneg (X q : ℕ) :
    0 ≤ restrictedTotientSum X q := by
  unfold restrictedTotientSum
  apply Finset.sum_nonneg
  intro m _
  split <;> positivity

/-- A uniform elementary upper bound, not depending on the modulus. -/
theorem restrictedTotientSum_le_sq (X q : ℕ) :
    restrictedTotientSum X q ≤ (X : ℝ)^2 := by
  unfold restrictedTotientSum
  calc
    _ ≤ ∑ m ∈ Finset.Icc 1 X, (X : ℝ) := by
      apply Finset.sum_le_sum
      intro m hm
      split
      · exact_mod_cast (Nat.totient_le m).trans (Finset.mem_Icc.mp hm).2
      · positivity
    _ = _ := by simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, pow_two]

/-- Uniform inverse-square majorant of all restricted totient ratios.
In particular it applies simultaneously to every positive power of a
fixed prime, even powers greater than the cutoff. -/
theorem restrictedTotientSum_ratio_eventually_le :
    ∀ᶠ B : ℕ in atTop, ∀ q a : ℕ, 0 < a →
      0 ≤ restrictedTotientSum (B/a) q / restrictedTotientSum B 1 ∧
      restrictedTotientSum (B/a) q / restrictedTotientSum B 1 ≤
        (4 / squarefreeDensity 1) / (a : ℝ)^2 := by
  filter_upwards [restrictedTotientSum_one_eventually_lower,
    eventually_gt_atTop (0 : ℕ)] with B hden hB
  intro q a ha
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hδ := density_one_pos
  have hd : 0 < squarefreeDensity 1 / 4 * (B : ℝ)^2 := by positivity
  have hD := hd.trans_le hden
  have hdiv : ((B/a : ℕ) : ℝ) ≤ (B : ℝ)/(a : ℝ) := by
    apply (le_div_iff₀ haR).2
    exact_mod_cast Nat.div_mul_le_self B a
  have hsq : ((B/a : ℕ) : ℝ)^2 ≤ ((B : ℝ)/(a : ℝ))^2 :=
    pow_le_pow_left₀ (by positivity) hdiv 2
  refine ⟨div_nonneg (restrictedTotientSum_nonneg _ _) hD.le, ?_⟩
  calc
    _ ≤ ((B : ℝ)/(a : ℝ))^2 / restrictedTotientSum B 1 :=
      div_le_div_of_nonneg_right ((restrictedTotientSum_le_sq _ _).trans hsq) hD.le
    _ ≤ ((B : ℝ)/(a : ℝ))^2 / (squarefreeDensity 1 / 4 * (B : ℝ)^2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hd hden
    _ = _ := by field_simp [hδ.ne', hBR.ne', haR.ne'] <;> ring


/-! ## Quantitative asymptotics at a fixed divisor -/

/-- The integer division in the physical cutoff changes the quadratic
main term by at most twice the corresponding real quotient. -/
theorem quotient_square_error_le (B a : ℕ) (ha : 0 < a) :
    |((B/a : ℕ) : ℝ)^2 - ((B : ℝ)/(a : ℝ))^2| ≤ 2*((B : ℝ)/(a : ℝ)) := by
  let t : ℝ := ((B/a : ℕ) : ℝ)
  let y : ℝ := (B : ℝ)/(a : ℝ)
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htY : t ≤ y := by
    dsimp [t,y]
    apply (le_div_iff₀ haR).2
    exact_mod_cast Nat.div_mul_le_self B a
  have hmod : (B : ℝ) = ((B % a : ℕ) : ℝ) + (a : ℝ)*t := by
    dsimp [t]
    exact_mod_cast (Nat.mod_add_div B a).symm
  have hmodLt : ((B % a : ℕ) : ℝ) < (a : ℝ) := by
    exact_mod_cast Nat.mod_lt B ha
  have hyT : y ≤ t+1 := by
    dsimp [y]
    apply (div_le_iff₀ haR).2
    nlinarith only [hmod, hmodLt]
  change |t^2-y^2| ≤ 2*y
  rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ ht htY 2)), neg_sub]
  calc
    _ = (y-t)*(y+t) := by ring
    _ ≤ 1*(y+t) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ ≤ _ := by linarith

/-- The logarithmic remainder also controls the truncated quotient
appearing in the finite physical expectation, with the floor error
accounted for explicitly rather than discarded. -/
theorem restrictedTotientSum_quotient_sub_density_log_le (B q a : ℕ)
    (hq : 0 < q) (ha : 0 < a) (haB : a ≤ B) :
    |restrictedTotientSum (B/a) q - ((B : ℝ)/(a : ℝ))^2 / 2 * squarefreeDensity q| ≤
      (B : ℝ)*(q.divisors.card : ℝ)*(7/2 + Real.log B) := by
  let X := B/a
  let y : ℝ := (B : ℝ)/(a : ℝ)
  have hB : 0 < B := ha.trans_le haB
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hX : 0 < X := Nat.div_pos haB ha
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  have hXB : (X : ℝ) ≤ B := by
    change ((B/a : ℕ) : ℝ) ≤ (B : ℝ)
    exact_mod_cast Nat.div_le_self B a
  have hyB : y ≤ (B : ℝ) := by
    dsimp [y]
    apply (div_le_iff₀ haR).2
    calc
      _ = (B : ℝ)*1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ha1 hBR.le
  have hlog : Real.log X ≤ Real.log B := Real.log_le_log hXR hXB
  have hhead : |restrictedTotientSum X q - (X : ℝ)^2/2*squarefreeDensity q| ≤
      (B : ℝ)*(q.divisors.card : ℝ)*(3/2+Real.log B) := by
    calc
      _ ≤ (X : ℝ)*(q.divisors.card : ℝ)*(3/2+Real.log X) :=
        restrictedTotientSum_sub_density_log_le X q hX hq
      _ ≤ (B : ℝ)*(q.divisors.card : ℝ)*(3/2+Real.log X) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hXB (by positivity))
          (by linarith [Real.log_natCast_nonneg X])
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have htail : |(X : ℝ)^2/2*squarefreeDensity q-y^2/2*squarefreeDensity q| ≤
      2*(B : ℝ)*(q.divisors.card : ℝ) := by
    calc
      _ = |(X : ℝ)^2-y^2| * (|squarefreeDensity q| / 2) := by
        rw [show (X : ℝ)^2/2*squarefreeDensity q-y^2/2*squarefreeDensity q =
          ((X : ℝ)^2-y^2)*(squarefreeDensity q/2) by ring, abs_mul, abs_div] <;> norm_num
      _ ≤ (2*y)*(|squarefreeDensity q| / 2) :=
        mul_le_mul_of_nonneg_right (quotient_square_error_le B a ha) (by positivity)
      _ ≤ (2*(B : ℝ))*(2*(q.divisors.card : ℝ)/2) :=
        mul_le_mul (by linarith only [hyB])
          (by linarith [squarefreeDensity_abs_le q]) (by positivity) (by positivity)
      _ = _ := by ring
  change |restrictedTotientSum X q-y^2/2*squarefreeDensity q| ≤ _
  calc
    _ = |(restrictedTotientSum X q-(X : ℝ)^2/2*squarefreeDensity q) +
        ((X : ℝ)^2/2*squarefreeDensity q-y^2/2*squarefreeDensity q)| := by
      congr 1 <;> ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ (B : ℝ)*(q.divisors.card : ℝ)*(3/2+Real.log B) +
        2*(B : ℝ)*(q.divisors.card : ℝ) := add_le_add hhead htail
    _ = _ := by ring

/-- The limiting coefficient of a restricted totient ratio.
The modulus q and the cutoff divisor a need not coincide. -/
noncomputable def restrictedTotientRatioLimit (q a : ℕ) : ℝ :=
  (squarefreeDensity q / squarefreeDensity 1) / (a : ℝ)^2

/-- Explicit coefficient of the logarithmic error in the ratio. -/
noncomputable def restrictedTotientRatioErrorConstant (q a : ℕ) : ℝ :=
  (4/squarefreeDensity 1) *
    ((q.divisors.card : ℝ)+|restrictedTotientRatioLimit q a|)

/-- An eventual quantitative ratio estimate for each fixed positive
divisor, using the same denominator as the uniform majorant. -/
theorem restrictedTotientSum_ratio_eventually_error_le (q a : ℕ)
    (hq : 0 < q) (ha : 0 < a) :
    ∀ᶠ B : ℕ in atTop,
      |restrictedTotientSum (B/a) q / restrictedTotientSum B 1 -
        restrictedTotientRatioLimit q a| ≤
      restrictedTotientRatioErrorConstant q a * ((7/2+Real.log B)/(B : ℝ)) := by
  filter_upwards [restrictedTotientSum_one_eventually_lower, eventually_ge_atTop a]
    with B hden haB
  let c := restrictedTotientRatioLimit q a
  let D := restrictedTotientSum B 1
  let M := (B : ℝ)^2/2*squarefreeDensity 1
  have hB : 0 < B := ha.trans_le haB
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hδ := density_one_pos
  have hd : 0 < squarefreeDensity 1/4*(B : ℝ)^2 := by positivity
  have hD : 0 < D := hd.trans_le hden
  have hlogB := Real.log_natCast_nonneg B
  have hM : c*M = ((B : ℝ)/(a : ℝ))^2/2*squarefreeDensity q := by
    dsimp [c,M,restrictedTotientRatioLimit]
    field_simp [hδ.ne', haR.ne'] <;> ring
  have hnum := restrictedTotientSum_quotient_sub_density_log_le B q a hq ha haB
  have hdenErr : |D-M| ≤ (B : ℝ)*(3/2+Real.log B) := by
    simpa [D,M,Nat.divisors_one] using restrictedTotientSum_sub_density_log_le B 1 hB (by decide)
  have ht : |c*(M-D)| ≤ |c| * ((B : ℝ)*(3/2+Real.log B)) := by
    rw [abs_mul, abs_sub_comm M D]
    exact mul_le_mul_of_nonneg_left hdenErr (abs_nonneg c)
  have ht' : |c| * ((B : ℝ)*(3/2+Real.log B)) ≤
      |c| * ((B : ℝ)*(7/2+Real.log B)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith) hBR.le) (abs_nonneg c)
  have hn : |restrictedTotientSum (B/a) q-c*D| ≤
      (B : ℝ)*((q.divisors.card : ℝ)+|c|)*(7/2+Real.log B) := by
    calc
      _ = |(restrictedTotientSum (B/a) q-((B : ℝ)/(a : ℝ))^2/2*squarefreeDensity q) +
            c*(M-D)| := by
        rw [← hM]
        congr 1 <;> ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ (B : ℝ)*(q.divisors.card : ℝ)*(7/2+Real.log B) +
          |c| * ((B : ℝ)*(7/2+Real.log B)) := add_le_add hnum (ht.trans ht')
      _ = _ := by ring
  change |restrictedTotientSum (B/a) q/D-c| ≤ _
  calc
    _ = |(restrictedTotientSum (B/a) q-c*D)/D| := by
      congr 1 <;> field_simp [hD.ne'] <;> ring
    _ = |restrictedTotientSum (B/a) q-c*D| / D := by
      rw [abs_div, abs_of_pos hD]
    _ ≤ ((B : ℝ)*((q.divisors.card : ℝ)+|c|)*(7/2+Real.log B))/D :=
      div_le_div_of_nonneg_right hn hD.le
    _ ≤ ((B : ℝ)*((q.divisors.card : ℝ)+|c|)*(7/2+Real.log B)) /
        (squarefreeDensity 1/4*(B : ℝ)^2) :=
      div_le_div_of_nonneg_left (by positivity) hd hden
    _ = _ := by
      unfold restrictedTotientRatioErrorConstant
      change _ = (4/squarefreeDensity 1)*((q.divisors.card : ℝ)+|c|) *
        ((7/2+Real.log B)/(B : ℝ))
      field_simp [hδ.ne', hBR.ne'] <;> ring

/-- The logarithmic ratio error tends to zero at each fixed modulus
and positive cutoff divisor. -/
theorem restrictedTotientSum_ratio_tendsto (q a : ℕ) (hq : 0 < q) (ha : 0 < a) :
    Tendsto (fun B : ℕ => restrictedTotientSum (B/a) q / restrictedTotientSum B 1)
      atTop (𝓝 (restrictedTotientRatioLimit q a)) := by
  have hlog : Tendsto (fun B : ℕ => Real.log B/(B : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun B : ℕ => (7/2 : ℝ)/(B : ℝ)) atTop (𝓝 0) :=
    Tendsto.div_atTop (a := (7/2 : ℝ)) (by simp) tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun B : ℕ => (7/2+Real.log B)/(B : ℝ)) atTop (𝓝 0) := by
    simpa only [add_div, add_zero] using hc.add hlog
  have hrate : Tendsto (fun B : ℕ =>
      restrictedTotientRatioErrorConstant q a*((7/2+Real.log B)/(B : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := restrictedTotientRatioErrorConstant q a)).mul hr
  rw [Metric.tendsto_nhds] at hrate ⊢
  intro ε hε
  filter_upwards [hrate ε hε, restrictedTotientSum_ratio_eventually_error_le q a hq ha]
    with B he hb
  rw [Real.dist_eq, sub_zero] at he
  rw [Real.dist_eq]
  exact hb.trans_lt ((le_abs_self _).trans_lt he)

/-- Identify the coefficient with the already verified prime-product
density, independently of the physical observables. -/
theorem restrictedTotientRatioLimit_eq_prime_product (q a : ℕ) (hq : 0 < q) :
    restrictedTotientRatioLimit q a =
      (∏ p ∈ q.primeFactors, ((p : ℝ)/((p : ℝ)+1))) / (a : ℝ)^2 := by
  unfold restrictedTotientRatioLimit
  rw [density_ratio_eq_prime_product q hq]


/-! ## Bridge from the independent physical register to arithmetic ratios -/

open TruncatedSieveFlux.QuantumRegister
open scoped Matrix

/-- The arithmetic denominator is exactly the dimension of the retained
physical spectral subspace. -/
theorem cutoffTotientWeight_real (B : ℕ) :
    (cutoffTotientWeight B : ℝ) = restrictedTotientSum B 1 := by
  simp [cutoffTotientWeight_eq_sum, restrictedTotientSum, Nat.cast_sum]

/-- Cast the real restricted sum to the complex scalar field used by
the independently defined physical register. -/
theorem restrictedTotientSum_cast_complex (X q : ℕ) :
    (restrictedTotientSum X q : ℂ) =
      ∑ m ∈ Finset.Icc 1 X, if m.Coprime q then (Nat.totient m : ℂ) else 0 := by
  classical
  unfold restrictedTotientSum
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  push_cast <;> rfl

/-- Real expectations of the original physical correlation and coherence
observables on the independently constructed cutoff state. -/
noncomputable def physicalCorrelationExpectation (B n : ℕ) : ℝ :=
  (ketPair (cutoffDimension B) (cutoffState B)
    (globalCorrelationOperator (cutoffDimension B) (cutoffDimension_pos B) n *ᵥ
      cutoffState B)).re

noncomputable def physicalCoherenceExpectation (B n : ℕ) : ℝ :=
  (ketPair (cutoffDimension B) (cutoffState B)
    (globalCoherenceObservable (cutoffDimension B) (cutoffDimension_pos B) n
      ⟨0, cutoffDimension_pos B⟩ *ᵥ cutoffState B)).re

/-- Identify the actual complex physical expectation with a real
arithmetic ratio; in particular its imaginary part vanishes. -/
theorem cutoffCorrelation_expectation_ratio (B n : ℕ) (hB : 0 < B)
    (hn : 0 < n) (hnB : n ≤ B) :
    ketPair (cutoffDimension B) (cutoffState B)
      (globalCorrelationOperator (cutoffDimension B) (cutoffDimension_pos B) n *ᵥ
        cutoffState B) =
      ((moebiusReal n * (restrictedTotientSum (B/n) n / restrictedTotientSum B 1) : ℝ) : ℂ) := by
  have hμ : (moebiusReal n : ℂ) = (ArithmeticFunction.moebius n : ℂ) := by
    rw [moebiusReal_eq_int_cast]
    push_cast <;> rfl
  have hD : (restrictedTotientSum B 1 : ℂ) = (cutoffTotientWeight B : ℂ) := by
    rw [← cutoffTotientWeight_real B]
    push_cast <;> rfl
  rw [cutoffCorrelation_expectation_exact B n hB hn hnB,
    Complex.ofReal_mul, Complex.ofReal_div, hμ, restrictedTotientSum_cast_complex, hD] <;> ring

theorem physicalCorrelationExpectation_exact (B n : ℕ) (hB : 0 < B)
    (hn : 0 < n) (hnB : n ≤ B) :
    physicalCorrelationExpectation B n =
      moebiusReal n * (restrictedTotientSum (B/n) n / restrictedTotientSum B 1) := by
  unfold physicalCorrelationExpectation
  rw [cutoffCorrelation_expectation_ratio B n hB hn hnB, Complex.ofReal_re]

/-- The finite correlation–coherence identity for the real physical
expectations, inherited from the verified complex identity. -/
theorem physicalCorrelation_eq_scaled_coherence (B n : ℕ) (hB : 0 < B)
    (hn : 0 < n) (hnB : n ≤ B) :
    physicalCorrelationExpectation B n =
      Real.sqrt (Nat.totient n : ℝ) * physicalCoherenceExpectation B n := by
  have h := congrArg Complex.re (cutoffCorrelation_eq_scaled_coherence B n hB hn hnB)
  simpa only [physicalCorrelationExpectation, physicalCoherenceExpectation,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h

/-- The physical ratio in the prime reduced state is the same arithmetic
ratio for which both the uniform bound and the fixed-divisor limit hold. -/
theorem cutoffPrimeTotientRatio_eq_restricted (B p j : ℕ) :
    cutoffPrimeTotientRatio B p j =
      restrictedTotientSum (B/(p^j)) p / restrictedTotientSum B 1 := by
  rw [cutoffPrimeTotientRatio_eq_sum, ← cutoffTotientWeight_real B] <;> rfl

/-- The scaled quantum limiting coefficient equals the classical
coefficient, using the already verified classical covariance ratio. -/
theorem scaledCorrelationRatioLimit_eq_classical (n : ℕ) (hn : 0 < n) :
    Real.sqrt (n : ℝ) * (moebiusReal n * restrictedTotientRatioLimit n n) =
      classicalCorrelationCoefficient n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnR
  have hδ := density_one_pos
  have hdiv : Real.sqrt (n : ℝ) / (n : ℝ)^2 =
      1/((n : ℝ)*Real.sqrt (n : ℝ)) := by
    apply (div_eq_div_iff (pow_ne_zero _ hnR.ne') (mul_ne_zero hnR.ne' hs.ne')).2
    calc
      _ = (n : ℝ)*(Real.sqrt (n : ℝ))^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hnR.le] <;> ring
  calc
    _ = (moebiusReal n * squarefreeDensity n / squarefreeDensity 1) *
        (Real.sqrt (n : ℝ)/(n : ℝ)^2) := by
      unfold restrictedTotientRatioLimit
      ring
    _ = _ := by
      rw [hdiv, ← localCovarianceCoefficient_ratio n hn, localCovarianceCoefficient_one]
      unfold localCovarianceCoefficient
      field_simp [hδ.ne', hnR.ne', hs.ne'] <;> ring

/-- The scaled expectation of the original physical correlation operator
converges to the same coefficient as the normalized classical signal. -/
theorem physicalScaledCorrelation_tendsto (n : ℕ) (hn : 0 < n) :
    Tendsto (fun B : ℕ => Real.sqrt (n : ℝ)*physicalCorrelationExpectation B n)
      atTop (𝓝 (classicalCorrelationCoefficient n)) := by
  have h : Tendsto (fun B : ℕ => Real.sqrt (n : ℝ) *
      (moebiusReal n * (restrictedTotientSum (B/n) n / restrictedTotientSum B 1)))
      atTop (𝓝 (Real.sqrt (n : ℝ) * (moebiusReal n * restrictedTotientRatioLimit n n))) :=
    (tendsto_const_nhds (x := Real.sqrt (n : ℝ))).mul
      ((tendsto_const_nhds (x := moebiusReal n)).mul
        (restrictedTotientSum_ratio_tendsto n n hn hn))
  rw [scaledCorrelationRatioLimit_eq_classical n hn] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop n] with B hBn
  rw [physicalCorrelationExpectation_exact B n (hn.trans_le hBn) hn hBn]

/-- The scaled expectation of the independently defined off-diagonal
coherence observable has the same limit. -/
theorem physicalScaledCoherence_tendsto (n : ℕ) (hn : 0 < n) :
    Tendsto (fun B : ℕ =>
      Real.sqrt ((n : ℝ)*(Nat.totient n : ℝ))*physicalCoherenceExpectation B n)
      atTop (𝓝 (classicalCorrelationCoefficient n)) := by
  apply (physicalScaledCorrelation_tendsto n hn).congr'
  filter_upwards [eventually_ge_atTop n] with B hBn
  rw [physicalCorrelation_eq_scaled_coherence B n (hn.trans_le hBn) hn hBn,
    Real.sqrt_mul (show 0 ≤ (n : ℝ) by positivity)] <;> ring

/-- A nonnegative explicit constant for the scaled quantum expectation's
logarithmic error bound. -/
noncomputable def physicalCorrelationRateConstant (n : ℕ) : ℝ :=
  Real.sqrt (n : ℝ) * |moebiusReal n| * restrictedTotientRatioErrorConstant n n

theorem physicalCorrelationRateConstant_nonneg (n : ℕ) :
    0 ≤ physicalCorrelationRateConstant n := by
  unfold physicalCorrelationRateConstant restrictedTotientRatioErrorConstant
  have hδ := density_one_pos
  positivity

theorem physicalScaledCorrelation_eventually_error_le (n : ℕ) (hn : 0 < n) :
    ∀ᶠ B : ℕ in atTop,
      |Real.sqrt (n : ℝ)*physicalCorrelationExpectation B n -
        classicalCorrelationCoefficient n| ≤
      physicalCorrelationRateConstant n * ((7/2+Real.log B)/(B : ℝ)) := by
  filter_upwards [restrictedTotientSum_ratio_eventually_error_le n n hn hn,
    eventually_ge_atTop n] with B he hBn
  rw [physicalCorrelationExpectation_exact B n (hn.trans_le hBn) hn hBn,
    ← scaledCorrelationRatioLimit_eq_classical n hn]
  calc
    _ = (Real.sqrt (n : ℝ)* |moebiusReal n|) *
        |restrictedTotientSum (B/n) n / restrictedTotientSum B 1 -
          restrictedTotientRatioLimit n n| := by
      rw [show Real.sqrt (n : ℝ) *
          (moebiusReal n * (restrictedTotientSum (B/n) n / restrictedTotientSum B 1)) -
          Real.sqrt (n : ℝ) * (moebiusReal n * restrictedTotientRatioLimit n n) =
          (Real.sqrt (n : ℝ)*moebiusReal n) *
            (restrictedTotientSum (B/n) n / restrictedTotientSum B 1 -
              restrictedTotientRatioLimit n n) by ring,
        abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ (Real.sqrt (n : ℝ)* |moebiusReal n|) *
        (restrictedTotientRatioErrorConstant n n * ((7/2+Real.log B)/(B : ℝ))) :=
      mul_le_mul_of_nonneg_left he (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
    _ = _ := by unfold physicalCorrelationRateConstant; ring

/-- The logarithmic quantum error is dominated by the elected
classical power-law rate. -/
theorem totientLogRate_le_rpow (B : ℕ) (hB : 0 < B) :
    (7/2+Real.log B)/(B : ℝ) ≤ 6*(B : ℝ)^(-1/3 : ℝ) := by
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hs : 0 < Real.sqrt (B : ℝ) := Real.sqrt_pos.2 hBR
  have hs1 : 1 ≤ Real.sqrt (B : ℝ) := by simpa using Real.sqrt_le_sqrt hB1
  have hlogs : Real.log (Real.sqrt (B : ℝ)) ≤ Real.sqrt (B : ℝ)-1 :=
    Real.log_le_sub_one_of_pos hs
  have hlog : Real.log (B : ℝ) ≤ 2*Real.sqrt (B : ℝ) := by
    rw [Real.log_sqrt hBR.le] at hlogs
    linarith
  calc
    _ ≤ 6*Real.sqrt (B : ℝ)/(B : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hBR.le
    _ = 6*((B : ℝ)^(1/2 : ℝ)/(B : ℝ)^(1 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_one] <;> ring
    _ = 6*(B : ℝ)^(-1/2 : ℝ) := by
      rw [← Real.rpow_sub hBR]
      congr 1 <;> norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)) (by norm_num)

/-- Quantitative classical–quantum correlation at the elected mesoscopic
window, on an actual common sampling period. Both expectations are
computed from the independently defined underlying models. -/
theorem optimalClassicalQuantumCorrelation_eventually_error_le (n : ℕ) (hn : 0 < n) :
    ∀ᶠ B : ℕ in atTop,
      |localCorrelation B (optimalLocalWindow B) n
          (localCommonPeriod B (optimalLocalWindow B) n) -
        Real.sqrt (n : ℝ)*physicalCorrelationExpectation B n| ≤
      (4*classicalRateConstant n + 6*physicalCorrelationRateConstant n) *
        (B : ℝ)^(-1/3 : ℝ) := by
  filter_upwards [optimalLocalCorrelation_eventually_error_le n hn,
    physicalScaledCorrelation_eventually_error_le n hn,
    eventually_gt_atTop (0 : ℕ)] with B hc hq hB
  have hq' := hq.trans (mul_le_mul_of_nonneg_left (totientLogRate_le_rpow B hB)
    (physicalCorrelationRateConstant_nonneg n))
  calc
    _ = |(localCorrelation B (optimalLocalWindow B) n
          (localCommonPeriod B (optimalLocalWindow B) n) -
          classicalCorrelationCoefficient n) +
        (-(Real.sqrt (n : ℝ)*physicalCorrelationExpectation B n -
          classicalCorrelationCoefficient n))| := by
      congr 1 <;> ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ 4*classicalRateConstant n*(B : ℝ)^(-1/3 : ℝ) +
        physicalCorrelationRateConstant n*(6*(B : ℝ)^(-1/3 : ℝ)) := by
      rw [abs_neg]
      exact add_le_add hc hq'
    _ = _ := by ring


/-! ## Convergence of physical prime purity by dominated series -/

/-- The geometric factor, written equivalently as the inverse square
of a prime power. -/
theorem primePurity_geometric_eq (p j : ℕ) :
    (1/(p : ℝ)^2)^j = 1/((p : ℝ)^j)^2 := by
  rw [div_pow, one_pow, ← pow_mul, Nat.mul_comm 2 j, pow_mul]

theorem primePurity_geometric_lt_one (p : ℕ) (hp : p.Prime) :
    1/(p : ℝ)^2 < 1 := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hsq := pow_le_pow_left₀ (by norm_num : 0 ≤ (2 : ℝ)) hpR 2
  apply (div_lt_iff₀ (by positivity : 0 < (p : ℝ)^2)).2
  nlinarith only [hsq]

/-- Arithmetic purity summands are the exact physical shell terms, with
zero contribution beyond the available exponent range. -/
noncomputable def physicalPurityShellTerm (B p j : ℕ) : ℝ :=
  primePurityShellWeight p j * cutoffPrimeTotientRatio B p j^2

theorem physicalPurityShellTerm_zero_of_log_lt (B p j : ℕ)
    (hB : 0 < B) (hp : p.Prime) (hj : Nat.log p B < j) :
    physicalPurityShellTerm B p j = 0 := by
  have hlt : B < p^j := by
    by_contra! h
    exact (not_le_of_gt hj) ((Nat.le_log_iff_pow_le hp.one_lt hB.ne').2 h)
  unfold physicalPurityShellTerm
  rw [cutoffPrimeTotientRatio_eq_restricted, Nat.div_eq_of_lt hlt]
  simp [restrictedTotientSum]

/-- View the actual prime-reduced purity as a function of natural cutoffs
and a fixed prime. The value at an absent prime is immaterial to the
limit; for every cutoff B at least p it is the actual physical purity. -/
noncomputable def physicalPrimePurity (B p : ℕ) : ℝ :=
  if h : p ∈ (cutoffDimension B).primeFactors then cutoffPrimePurity B ⟨p,h⟩ else 0

theorem physicalPrimePurity_eq_tsum (B p : ℕ) (hB : 0 < B)
    (hp : p.Prime) (hpB : p ≤ B) :
    physicalPrimePurity B p = ∑' j : ℕ, physicalPurityShellTerm B p j := by
  have hm := (mem_cutoffDimension_primeFactors B p hB).2 ⟨hp,hpB⟩
  unfold physicalPrimePurity
  rw [dif_pos hm, cutoffPrimePurity_shell B hB]
  change (∑ j ∈ Finset.range ((cutoffDimension B).factorization p+1),
    physicalPurityShellTerm B p j) = _
  rw [cutoffDimension_factorization B p hB hp]
  symm
  apply tsum_eq_sum
  intro j hj
  apply physicalPurityShellTerm_zero_of_log_lt B p j hB hp
  have hn : ¬ j < Nat.log p B+1 := fun h => hj (Finset.mem_range.mpr h)
  omega

/-- The uniform inverse-square ratio bound, multiplied by the shell
weight, yields a summable geometric majorant independent of cutoff. -/
theorem physicalPurityShellTerm_eventually_bound (p : ℕ) (hp : p.Prime) :
    ∀ᶠ B : ℕ in atTop, ∀ j : ℕ,
      ‖physicalPurityShellTerm B p j‖ ≤
        (4/squarefreeDensity 1)^2 * (1/(p : ℝ)^2)^j := by
  filter_upwards [restrictedTotientSum_ratio_eventually_le] with B he
  intro j
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpow : 0 < (p : ℝ)^j := pow_pos hpr _
  have hr := he p (p^j) (pow_pos hp.pos _)
  rw [← cutoffPrimeTotientRatio_eq_restricted B p j] at hr
  have hu : cutoffPrimeTotientRatio B p j ≤
      (4/squarefreeDensity 1)/((p : ℝ)^j)^2 := by
    simpa only [Nat.cast_pow] using hr.2
  have hsq := pow_le_pow_left₀ hr.1 hu 2
  have hw := primePurityShellWeight_bounds p j hp.pos
  unfold physicalPurityShellTerm
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw.1 (sq_nonneg _))]
  calc
    _ ≤ ((p : ℝ)^j)^2 * ((4/squarefreeDensity 1)/((p : ℝ)^j)^2)^2 :=
      mul_le_mul hw.2 hsq (sq_nonneg _) (sq_nonneg _)
    _ = (4/squarefreeDensity 1)^2 / ((p : ℝ)^j)^2 := by
      field_simp [hpow.ne', density_one_pos.ne'] <;> ring
    _ = _ := by rw [primePurity_geometric_eq] <;> ring

/-- For each fixed shell index, the arithmetic ratio has the previously
verified fixed-divisor limit. -/
theorem physicalPurityShellTerm_tendsto (p j : ℕ) (hp : p.Prime) :
    Tendsto (fun B : ℕ => physicalPurityShellTerm B p j) atTop
      (𝓝 (primePurityShellWeight p j * restrictedTotientRatioLimit p (p^j)^2)) := by
  simp only [physicalPurityShellTerm, cutoffPrimeTotientRatio_eq_restricted]
  exact (tendsto_const_nhds (x := primePurityShellWeight p j)).mul
    ((restrictedTotientSum_ratio_tendsto p (p^j) hp.pos (pow_pos hp.pos _)).pow 2)

/-- The finite geometric evaluation already proved in the register module
extends to the infinite limiting kernel with its exact total mass. -/
theorem primePurityKernel_hasSum (p : ℕ) (hp : p.Prime) :
    HasSum (fun j : ℕ => primePurityShellWeight p j *
      (1/((p : ℝ)^j)^2)^2) (1+1/(p : ℝ)^2) := by
  have hn : ∀ j : ℕ, 0 ≤ primePurityShellWeight p j * (1/((p : ℝ)^j)^2)^2 :=
    fun j => mul_nonneg (primePurityShellWeight_bounds p j hp.pos).1 (sq_nonneg _)
  apply (hasSum_iff_tendsto_nat_of_nonneg hn _).2
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1/(p : ℝ)^2 by positivity) (primePurity_geometric_lt_one p hp)
  have hlim : Tendsto (fun r : ℕ => 1+1/(p : ℝ)^2-(1/(p : ℝ)^2)^r)
      atTop (𝓝 (1+1/(p : ℝ)^2)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1+1/(p : ℝ)^2))).sub ht
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
  have h := primePurityShellWeight_scaled_sum p (r-1) hp.pos
  rw [show r-1+1 = r by omega] at h
  rw [h, primePurity_geometric_eq]

/-- Multiply the limiting shell kernel by the square of the already
verified prime density ratio and simplify the resulting purity. -/
theorem primePurityLimit_tsum (p : ℕ) (hp : p.Prime) :
    (∑' j : ℕ, primePurityShellWeight p j * restrictedTotientRatioLimit p (p^j)^2) =
      ((p : ℝ)^2+1)/((p : ℝ)+1)^2 := by
  have hδ : squarefreeDensity p / squarefreeDensity 1 = (p : ℝ)/((p : ℝ)+1) := by
    rw [density_ratio_eq_prime_product p hp.pos]
    simp [hp]
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  calc
    _ = ∑' j : ℕ, (squarefreeDensity p / squarefreeDensity 1)^2 *
        (primePurityShellWeight p j * (1/((p : ℝ)^j)^2)^2) := by
      apply tsum_congr
      intro j
      unfold restrictedTotientRatioLimit
      rw [Nat.cast_pow]
      ring
    _ = (squarefreeDensity p / squarefreeDensity 1)^2 * (1+1/(p : ℝ)^2) :=
      ((primePurityKernel_hasSum p hp).mul_left _).tsum_eq
    _ = _ := by
      rw [hδ]
      field_simp [hpR.ne', show (p : ℝ)+1 ≠ 0 by positivity] <;> ring

/-- Tannery's theorem passes through the growing shell sum. The cutoff
purity is the trace of the square of the independently constructed
prime reduced physical density, not an assigned arithmetic purity. -/
theorem physicalPrimePurity_tendsto (p : ℕ) (hp : p.Prime) :
    Tendsto (fun B : ℕ => physicalPrimePurity B p) atTop
      (𝓝 (((p : ℝ)^2+1)/((p : ℝ)+1)^2)) := by
  have hs : Summable (fun j : ℕ =>
      (4/squarefreeDensity 1)^2 * (1/(p : ℝ)^2)^j) :=
    (summable_geometric_of_lt_one (by positivity) (primePurity_geometric_lt_one p hp)).mul_left _
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun B j => physicalPurityShellTerm B p j)
    (g := fun j => primePurityShellWeight p j * restrictedTotientRatioLimit p (p^j)^2)
    hs (fun j => physicalPurityShellTerm_tendsto p j hp)
    (physicalPurityShellTerm_eventually_bound p hp)
  rw [primePurityLimit_tsum p hp] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop p] with B hB
  exact (physicalPrimePurity_eq_tsum B p (hp.pos.trans_le hB) hp hB).symm

/-- The entropy function agrees with the original physical linear entropy
whenever the selected prime occurs in the register. -/
noncomputable def physicalPrimeLinearEntropy (B p : ℕ) : ℝ :=
  1 - physicalPrimePurity B p

theorem physicalPrimeLinearEntropy_eq (B p : ℕ)
    (h : p ∈ (cutoffDimension B).primeFactors) :
    physicalPrimeLinearEntropy B p = cutoffPrimeLinearEntropy B ⟨p,h⟩ := by
  unfold physicalPrimeLinearEntropy physicalPrimePurity
  rw [dif_pos h] <;> rfl

/-- The elected limiting linear entropy law, for every fixed prime. -/
theorem physicalPrimeLinearEntropy_tendsto (p : ℕ) (hp : p.Prime) :
    Tendsto (fun B : ℕ => physicalPrimeLinearEntropy B p) atTop
      (𝓝 (2*(p : ℝ)/((p : ℝ)+1)^2)) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (physicalPrimePurity_tendsto p hp)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have he : 1-((p : ℝ)^2+1)/((p : ℝ)+1)^2 = 2*(p : ℝ)/((p : ℝ)+1)^2 := by
    field_simp [show (p : ℝ)+1 ≠ 0 by positivity] <;> ring
  rw [he] at h
  simpa only [physicalPrimeLinearEntropy] using h


/-! ## Finite nonseparability and the classical entropy identity -/

/-- Every nonzero restricted cutoff contains the positive contribution
of the integer one, for any coprimality modulus. -/
theorem restrictedTotientSum_pos (X q : ℕ) (hX : 0 < X) :
    0 < restrictedTotientSum X q := by
  unfold restrictedTotientSum
  have hm : 1 ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨le_rfl,hX⟩
  let f : ℕ → ℝ := fun m => if m.Coprime q then (Nat.totient m : ℝ) else 0
  have hn : ∀ m ∈ Finset.Icc 1 X, 0 ≤ f m := by
    intro m _
    dsimp [f]
    split <;> positivity
  have h : f 1 ≤ ∑ m ∈ Finset.Icc 1 X, f m :=
    Finset.single_le_sum hn hm
  have h₁ : (1 : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 X, if m.Coprime q then (Nat.totient m : ℝ) else 0 := by
    simpa [f] using h
  linarith

/-- For B≥3, one of B and B−1 is coprime to p, and both are
strictly above the quotient B/p for every prime p. -/
theorem exists_coprime_above_prime_quotient (B p : ℕ)
    (hB : 3 ≤ B) (hp : p.Prime) :
    ∃ m : ℕ, B/p < m ∧ m ≤ B ∧ m.Coprime p := by
  have hmul : 2*(B/p) ≤ B := by
    calc
      _ ≤ p*(B/p) := Nat.mul_le_mul_right _ hp.two_le
      _ ≤ _ := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self B p
  have hlt : B/p < B-1 := by omega
  by_cases hc : B.Coprime p
  · exact ⟨B, by omega, le_rfl,hc⟩
  · have hd : p ∣ B := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd] at hc
      exact not_not.mp hc
    have hc' : (B-1).Coprime p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hd'
      have hone := Nat.dvd_sub hd hd'
      rw [show B-(B-1) = 1 by omega, Nat.dvd_one] at hone
      exact hp.ne_one hone
    exact ⟨B-1,hlt,Nat.sub_le _ _,hc'⟩

/-- Adding the coprime tail above B/p strictly increases the real
restricted totient sum. -/
theorem restrictedTotientSum_prime_quotient_lt (B p : ℕ)
    (hB : 3 ≤ B) (hp : p.Prime) :
    restrictedTotientSum (B/p) p < restrictedTotientSum B p := by
  classical
  obtain ⟨m,hm,hmB,hcp⟩ := exists_coprime_above_prime_quotient B p hB hp
  have hmpos : 0 < m := (Nat.zero_le (B/p)).trans_lt hm
  let I := Finset.Icc 1 B
  let J := Finset.Icc 1 (B/p)
  let f : ℕ → ℝ := fun k => if k.Coprime p then (Nat.totient k : ℝ) else 0
  have hsub : J ⊆ I := by
    intro k hk
    have h := Finset.mem_Icc.mp hk
    exact Finset.mem_Icc.mpr ⟨h.1,h.2.trans (Nat.div_le_self B p)⟩
  have hmem : m ∈ I \ J := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨hmpos,hmB⟩, ?_⟩
    intro h
    exact (not_le_of_gt hm) (Finset.mem_Icc.mp h).2
  have hf : 0 < f m := by
    dsimp [f]
    rw [if_pos hcp]
    exact_mod_cast Nat.totient_pos.mpr hmpos
  have hle : f m ≤ ∑ k ∈ I \ J, f k := by
    apply Finset.single_le_sum _ hmem
    intro k _
    dsimp [f]
    split <;> positivity
  have hs : (∑ k ∈ I \ J, f k) + (∑ k ∈ J, f k) = ∑ k ∈ I, f k :=
    Finset.sum_sdiff hsub
  change (∑ k ∈ J, f k) < ∑ k ∈ I, f k
  linarith only [hf,hle,hs]

/-- At every elected finite cutoff, the first two prime shell ratios
are positive and strictly ordered. -/
theorem cutoffPrimeTotientRatio_zero_one_strict (B p : ℕ)
    (hB : 3 ≤ B) (hp : p.Prime) (hpB : p ≤ B) :
    0 < cutoffPrimeTotientRatio B p 1 ∧
      cutoffPrimeTotientRatio B p 1 < cutoffPrimeTotientRatio B p 0 := by
  have hD := restrictedTotientSum_pos B 1 (by omega)
  rw [cutoffPrimeTotientRatio_eq_restricted B p 1,
    cutoffPrimeTotientRatio_eq_restricted B p 0]
  simp only [pow_one,pow_zero,Nat.div_one]
  exact ⟨div_pos (restrictedTotientSum_pos (B/p) p (Nat.div_pos hpB hp.pos)) hD,
    div_lt_div_of_pos_right (restrictedTotientSum_prime_quotient_lt B p hB hp) hD⟩

/-- The nonzero two-by-two principal minor of the actual physical
reduced density excludes every product factorization across a prime
and its full complementary subsystem, for every B≥3. -/
theorem cutoffPrime_nonseparable (B : ℕ) (hB : 3 ≤ B)
    (p : (cutoffDimension B).primeFactors) :
    ¬ cutoffPrimeSeparable B p := by
  intro hsep
  have hB0 : 0 < B := by omega
  obtain ⟨hp,hpB⟩ := (mem_cutoffDimension_primeFactors B (p : ℕ) hB0).mp p.property
  have hfac : 1 ≤ (cutoffDimension B).factorization p :=
    (hp.dvd_iff_one_le_factorization (cutoffDimension_pos B).ne').mp
      (Nat.dvd_of_mem_primeFactors p.property)
  let i : Fin ((cutoffDimension B).factorization p+1) := ⟨0,by omega⟩
  let l : Fin ((cutoffDimension B).factorization p+1) := ⟨1,by omega⟩
  let r0 := cutoffPrimeTotientRatio B (p : ℕ) 0
  let r1 := cutoffPrimeTotientRatio B (p : ℕ) 1
  have hr : 0 < r1 ∧ r1 < r0 :=
    cutoffPrimeTotientRatio_zero_one_strict B (p : ℕ) hB hp hpB
  have h00 : cutoffPrimeReducedEntry B p i i = (r0 : ℂ) := by
    rw [cutoffPrimeReducedEntry_real B hB0 p i i]
    simp [i,r0]
  have h11 : cutoffPrimeReducedEntry B p l l =
      (((Nat.totient (p : ℕ) : ℝ)*r1 : ℝ) : ℂ) := by
    rw [cutoffPrimeReducedEntry_real B hB0 p l l]
    simp only [l, Fin.val_mk, pow_one, max_self]
    change ((Real.sqrt (Nat.totient (p : ℕ) : ℝ) *
      Real.sqrt (Nat.totient (p : ℕ) : ℝ) * r1 : ℝ) : ℂ) = _
    rw [← pow_two, Real.sq_sqrt (by positivity)]
  have h01 : cutoffPrimeReducedEntry B p i l * cutoffPrimeReducedEntry B p l i =
      (((Nat.totient (p : ℕ) : ℝ)*r1^2 : ℝ) : ℂ) := by
    rw [cutoffPrimeReducedEntry_product B hB0 p i l]
    simp [i,l,r1]
  have he := cutoffPrimeReducedEntry_minor_zero_of_separable B p hsep i l
  rw [h00,h11,h01, ← Complex.ofReal_mul] at he
  have heR := congrArg Complex.re he
  simp only [Complex.ofReal_re] at heR
  have hφ : 0 < (Nat.totient (p : ℕ) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hp.pos
  have hpos : 0 < (Nat.totient (p : ℕ) : ℝ)* (r1*(r0-r1)) :=
    mul_pos hφ (mul_pos hr.1 (sub_pos.mpr hr.2))
  nlinarith only [heR,hpos]

/-- The limiting classical correlation at a prime has the negative
Möbius sign and the single prime denominator. -/
theorem classicalCorrelationCoefficient_prime (p : ℕ) (hp : p.Prime) :
    classicalCorrelationCoefficient p = -1/(Real.sqrt (p : ℝ)*((p : ℝ)+1)) := by
  unfold classicalCorrelationCoefficient
  rw [moebiusReal_eq_int_cast, ArithmeticFunction.moebius_apply_prime hp]
  simp [hp]

/-- Exact arithmetic identity between the limiting physical prime
linear entropy and the square of the limiting classical correlation. -/
theorem primeLinearEntropy_eq_classical (p : ℕ) (hp : p.Prime) :
    2*(p : ℝ)/((p : ℝ)+1)^2 =
      2*(p : ℝ)^2*classicalCorrelationCoefficient p^2 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [classicalCorrelationCoefficient_prime p hp, div_pow, mul_pow, Real.sq_sqrt hpR.le]
  field_simp [hpR.ne', show (p : ℝ)+1 ≠ 0 by positivity] <;> ring

/-- M012.2's entropy comparison with the independently verified
classical limit. -/
theorem physicalPrimeLinearEntropy_tendsto_classical (p : ℕ) (hp : p.Prime) :
    Tendsto (fun B : ℕ => physicalPrimeLinearEntropy B p) atTop
      (𝓝 (2*(p : ℝ)^2*classicalCorrelationCoefficient p^2)) := by
  rw [← primeLinearEntropy_eq_classical p hp]
  exact physicalPrimeLinearEntropy_tendsto p hp

/-! ## Padded entries of the physical prime reduced state -/

/-- Embed the real entries of the actual reduced physical matrix in the
fixed index set of nonnegative exponent pairs, padding with zero when
a prime or exponent is absent. The entries are real by the verified
physical entry theorem. -/
noncomputable def physicalPrimeReducedEntry (B p i l : ℕ) : ℝ :=
  if h : p ∈ (cutoffDimension B).primeFactors then
    if hi : i < (cutoffDimension B).factorization p+1 then
      if hl : l < (cutoffDimension B).factorization p+1 then
        (cutoffPrimeReducedEntry B ⟨p,h⟩ ⟨i,hi⟩ ⟨l,hl⟩).re
      else 0
    else 0
  else 0

/-- The formula for the entries of the actual reduced matrix continues
to hold in its zero-padded extension for every present prime. -/
theorem physicalPrimeReducedEntry_eq (B p i l : ℕ)
    (hB : 0 < B) (hp : p.Prime) (hpB : p ≤ B) :
    physicalPrimeReducedEntry B p i l =
      Real.sqrt (Nat.totient (p^i) : ℝ) * Real.sqrt (Nat.totient (p^l) : ℝ) *
        cutoffPrimeTotientRatio B p (max i l) := by
  have hm := (mem_cutoffDimension_primeFactors B p hB).2 ⟨hp,hpB⟩
  have hz (hj : (cutoffDimension B).factorization p < max i l) :
      cutoffPrimeTotientRatio B p (max i l) = 0 := by
    rw [cutoffDimension_factorization B p hB hp] at hj
    have hlt : B < p^(max i l) := by
      by_contra! h
      exact (not_le_of_gt hj) ((Nat.le_log_iff_pow_le hp.one_lt hB.ne').2 h)
    rw [cutoffPrimeTotientRatio_eq_restricted, Nat.div_eq_of_lt hlt]
    simp [restrictedTotientSum]
  unfold physicalPrimeReducedEntry
  rw [dif_pos hm]
  by_cases hi : i < (cutoffDimension B).factorization p+1
  · rw [dif_pos hi]
    by_cases hl : l < (cutoffDimension B).factorization p+1
    · rw [dif_pos hl, cutoffPrimeReducedEntry_real B hB, Complex.ofReal_re] <;> rfl
    · rw [dif_neg hl, hz (lt_of_lt_of_le (by omega) (le_max_right i l)), mul_zero]
  · rw [dif_neg hi, hz (lt_of_lt_of_le (by omega) (le_max_left i l)), mul_zero]

/-- Entrywise convergence on the fixed exponent index set, at every
fixed pair of indices. The separate dominated shell proof establishes
the stronger trace-of-square limit without assuming it from
entrywise convergence alone. -/
theorem physicalPrimeReducedEntry_tendsto (p i l : ℕ) (hp : p.Prime) :
    Tendsto (fun B : ℕ => physicalPrimeReducedEntry B p i l) atTop
      (𝓝 (((p : ℝ)/((p : ℝ)+1)) *
        (Real.sqrt (Nat.totient (p^i) : ℝ) * Real.sqrt (Nat.totient (p^l) : ℝ)) /
        ((p : ℝ)^(max i l))^2)) := by
  have h := (tendsto_const_nhds (x := Real.sqrt (Nat.totient (p^i) : ℝ) *
    Real.sqrt (Nat.totient (p^l) : ℝ))).mul
    (restrictedTotientSum_ratio_tendsto p (p^(max i l)) hp.pos (pow_pos hp.pos _))
  have he : Real.sqrt (Nat.totient (p^i) : ℝ) *
       Real.sqrt (Nat.totient (p^l) : ℝ) * restrictedTotientRatioLimit p (p^(max i l)) =
      ((p : ℝ)/((p : ℝ)+1)) *
        (Real.sqrt (Nat.totient (p^i) : ℝ) * Real.sqrt (Nat.totient (p^l) : ℝ)) /
        ((p : ℝ)^(max i l))^2 := by
    rw [restrictedTotientRatioLimit_eq_prime_product p _ hp.pos]
    simp [hp, Nat.cast_pow] <;> ring
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop p] with B hB
  rw [physicalPrimeReducedEntry_eq B p i l (hp.pos.trans_le hB) hp hB,
    cutoffPrimeTotientRatio_eq_restricted]

/-! ## The three elected Arithmetic–Quantum Correspondence theorems -/

/-- The limiting coefficient has exactly the squarefree support of
Möbius. On that support its sign is the parity of the prime count. -/
theorem classicalCorrelationCoefficient_ne_zero_iff_squarefree (n : ℕ) (hn : 0 < n) :
    classicalCorrelationCoefficient n ≠ 0 ↔ Squarefree n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < ∏ p ∈ n.primeFactors, ((p : ℝ)+1) := by
    apply Finset.prod_pos
    intro p _
    positivity
  have hd := mul_pos (Real.sqrt_pos.2 hnR) hp
  unfold classicalCorrelationCoefficient
  constructor
  · intro h
    by_contra hs
    exact h (by rw [moebiusReal_eq_int_cast,
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp)
  · intro hs
    have hm : moebiusReal n ≠ 0 := by
      rw [moebiusReal_eq_int_cast]
      exact_mod_cast ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hs
    exact div_ne_zero hm hd.ne'

theorem classicalCorrelationCoefficient_squarefree (n : ℕ) (hs : Squarefree n) :
    classicalCorrelationCoefficient n =
      (-1 : ℝ)^(ArithmeticFunction.cardFactors n) /
        (Real.sqrt (n : ℝ) * ∏ p ∈ n.primeFactors, ((p : ℝ)+1)) := by
  rw [classicalCorrelationCoefficient, moebiusReal_eq_int_cast,
    ArithmeticFunction.moebius_apply_of_squarefree hs]
  push_cast <;> rfl

theorem classicalCorrelationCoefficient_one : classicalCorrelationCoefficient 1 = 1 := by
  simp [classicalCorrelationCoefficient, moebiusReal_eq_int_cast]

/-- At every window sequence for which the explicit classical rate
vanishes, the classical–quantum error is the sum of that rate and
the independently obtained logarithmic totient-ratio error.
Both variances are eventually positive. -/
theorem classicalQuantumCorrelation_eventually_error_le_of_rate
    (H : ℕ → ℕ) (n : ℕ) (hn : 0 < n)
    (hH : ∀ᶠ B in atTop, 0 < H B ∧ H B ≤ B)
    (hR : Tendsto (fun B : ℕ => localRate B (H B)) atTop (𝓝 0)) :
    ∀ᶠ B : ℕ in atTop,
      0 < localVariance B (H B) (localCommonPeriod B (H B) n) ∧
      0 < localVariance (n*B) (n*H B) (localCommonPeriod B (H B) n) ∧
      |localCorrelation B (H B) n (localCommonPeriod B (H B) n) -
        Real.sqrt (n : ℝ)*physicalCorrelationExpectation B n| ≤
        classicalRateConstant n * localRate B (H B) +
          physicalCorrelationRateConstant n * ((7/2+Real.log B)/(B : ℝ)) := by
  have hη : 0 < localCovarianceCoefficient 1/8 := by
    have := localCovarianceCoefficient_one_pos
    positivity
  have hr := Metric.tendsto_nhds.mp hR _ hη
  filter_upwards [hr, hH, eventually_gt_atTop (0 : ℕ),
    physicalScaledCorrelation_eventually_error_le n hn] with B he hw hB hq
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (localRate_nonneg B (H B))] at he
  have hsmall : 4*localRate B (H B) ≤ localCovarianceCoefficient 1/2 := by
    linarith only [he]
  have hc := localCorrelation_sub_coefficient_le_rate B (H B) n
    (localCommonPeriod B (H B) n) hB hw.1 hn hw.2
    (localCommonPeriod_pos B (H B) n)
    (fun a ha => localCommonPeriod_dvd_left B (H B) n a hn ha)
    (fun b hb => localCommonPeriod_dvd_right B (H B) n b hb) hsmall
  refine ⟨hc.1,hc.2.1,?_⟩
  calc
    _ = |(localCorrelation B (H B) n (localCommonPeriod B (H B) n) -
        classicalCorrelationCoefficient n) +
        (-(Real.sqrt (n : ℝ)*physicalCorrelationExpectation B n -
        classicalCorrelationCoefficient n))| := by
      congr 1 <;> ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by rw [abs_neg]; exact add_le_add hc.2.2 hq

/-- The more general elected mesoscopic comparison, without a
prescribed power-law window. -/
theorem mesoscopicClassicalQuantumCorrelation_eventually_error_le
    (H : ℕ → ℕ) (n : ℕ) (hn : 0 < n)
    (hH : ∀ᶠ B in atTop, 0 < H B)
    (hsmall : Tendsto (fun B : ℕ => (H B : ℝ)/(B : ℝ)) atTop (𝓝 0))
    (hlarge : Tendsto (fun B : ℕ => Real.sqrt (B : ℝ)/(H B : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ B : ℕ in atTop,
      0 < localVariance B (H B) (localCommonPeriod B (H B) n) ∧
      0 < localVariance (n*B) (n*H B) (localCommonPeriod B (H B) n) ∧
      |localCorrelation B (H B) n (localCommonPeriod B (H B) n) -
        Real.sqrt (n : ℝ)*physicalCorrelationExpectation B n| ≤
        classicalRateConstant n * localRate B (H B) +
          physicalCorrelationRateConstant n * ((7/2+Real.log B)/(B : ℝ)) := by
  apply classicalQuantumCorrelation_eventually_error_le_of_rate H n hn _
    (localRate_tendsto_of_scale_ratios H hsmall hlarge)
  have he := Metric.tendsto_nhds.mp hsmall 1 (by norm_num)
  filter_upwards [hH, he, eventually_gt_atTop (0 : ℕ)] with B hh he hB
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at he
  have hle := (div_lt_iff₀ hBR).mp he
  have hhB : H B < B := by exact_mod_cast (show (H B : ℝ) < (B : ℝ) by linarith)
  exact ⟨hh,hhB.le⟩

/-- M012.1 — The Classical–Quantum Correlation Theorem.
The independent physical observable is a self-adjoint contraction,
with its exact finite expectation and logarithmic error. The two
actual classical variances are eventually positive; the elected
floor window gives the quantitative correspondence and common limit.
The last two clauses record the squarefree support and parity. -/
theorem classicalQuantumCorrelationTheorem (n : ℕ) (hn : 0 < n) :
    (∀ B : ℕ, n ≤ B →
      ketPair (cutoffDimension B) (cutoffState B) (cutoffState B) = 1 ∧
      (cutoffTotientWeight B : ℝ) = restrictedTotientSum B 1 ∧
      (globalCorrelationOperator (cutoffDimension B) (cutoffDimension_pos B) n).conjTranspose =
        globalCorrelationOperator (cutoffDimension B) (cutoffDimension_pos B) n ∧
      registerContraction (cutoffDimension B)
        (globalCorrelationOperator (cutoffDimension B) (cutoffDimension_pos B) n) ∧
      ketPair (cutoffDimension B) (cutoffState B)
        (globalCorrelationOperator (cutoffDimension B) (cutoffDimension_pos B) n *ᵥ
          cutoffState B) =
        ((moebiusReal n * (restrictedTotientSum (B/n) n / restrictedTotientSum B 1) : ℝ) : ℂ)) ∧
    (∀ᶠ B : ℕ in atTop,
      0 < localVariance B (optimalLocalWindow B)
        (localCommonPeriod B (optimalLocalWindow B) n) ∧
      0 < localVariance (n*B) (n*optimalLocalWindow B)
        (localCommonPeriod B (optimalLocalWindow B) n) ∧
      |localCorrelation B (optimalLocalWindow B) n
          (localCommonPeriod B (optimalLocalWindow B) n) -
        Real.sqrt (n : ℝ)*physicalCorrelationExpectation B n| ≤
        (4*classicalRateConstant n + 6*physicalCorrelationRateConstant n) *
          (B : ℝ)^(-1/3 : ℝ)) ∧
    Tendsto (fun B : ℕ => localCorrelation B (optimalLocalWindow B) n
      (localCommonPeriod B (optimalLocalWindow B) n))
      atTop (𝓝 (classicalCorrelationCoefficient n)) ∧
    Tendsto (fun B : ℕ => Real.sqrt (n : ℝ)*physicalCorrelationExpectation B n)
      atTop (𝓝 (classicalCorrelationCoefficient n)) ∧
    (∀ᶠ B : ℕ in atTop,
      |Real.sqrt (n : ℝ)*physicalCorrelationExpectation B n -
        classicalCorrelationCoefficient n| ≤
        physicalCorrelationRateConstant n * ((7/2+Real.log B)/(B : ℝ))) ∧
    (classicalCorrelationCoefficient n ≠ 0 ↔ Squarefree n) ∧
    (Squarefree n → classicalCorrelationCoefficient n =
      (-1 : ℝ)^(ArithmeticFunction.cardFactors n) /
        (Real.sqrt (n : ℝ) * ∏ p ∈ n.primeFactors, ((p : ℝ)+1))) := by
  refine ⟨?_,?_,optimalLocalCorrelation_tendsto n hn,
    physicalScaledCorrelation_tendsto n hn,
    physicalScaledCorrelation_eventually_error_le n hn,
    classicalCorrelationCoefficient_ne_zero_iff_squarefree n hn,
    classicalCorrelationCoefficient_squarefree n⟩
  · intro B hB
    exact ⟨cutoffState_normalized B (hn.trans_le hB),cutoffTotientWeight_real B,
      globalCorrelationOperator_selfAdjoint _ _ _,
      globalCorrelationOperator_contraction _ _ _,
      cutoffCorrelation_expectation_ratio B n (hn.trans_le hB) hn hB⟩
  · have hH : ∀ᶠ B : ℕ in atTop,
        0 < optimalLocalWindow B ∧ optimalLocalWindow B ≤ B := by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with B hB
      exact ⟨(optimalLocalWindow_bounds B hB).1,(optimalLocalWindow_bounds B hB).2.1⟩
    filter_upwards [classicalQuantumCorrelation_eventually_error_le_of_rate
      optimalLocalWindow n hn hH optimalLocalRate_tendsto,
      optimalClassicalQuantumCorrelation_eventually_error_le n hn] with B hv he
    exact ⟨hv.1,hv.2.1,he⟩

open scoped ComplexOrder MatrixOrder in
/-- M012.2 — The Arithmetic Entanglement Theorem.
The limiting purity and linear entropy of the physical prime partial
trace, its entrywise padded limit and exact finite entries, and
nonseparability of the actual pure state across every nontrivial
prime-register bipartition. -/
theorem arithmeticEntanglementTheorem :
    (∀ p : ℕ, p.Prime →
      Tendsto (fun B : ℕ => physicalPrimePurity B p)
        atTop (𝓝 (((p : ℝ)^2+1)/((p : ℝ)+1)^2)) ∧
      Tendsto (fun B : ℕ => physicalPrimeLinearEntropy B p)
        atTop (𝓝 (2*(p : ℝ)/((p : ℝ)+1)^2)) ∧
      2*(p : ℝ)/((p : ℝ)+1)^2 = 2*(p : ℝ)^2*classicalCorrelationCoefficient p^2 ∧
      (∀ i l : ℕ,
        Tendsto (fun B : ℕ => physicalPrimeReducedEntry B p i l) atTop
          (𝓝 (((p : ℝ)/((p : ℝ)+1)) *
            (Real.sqrt (Nat.totient (p^i) : ℝ) * Real.sqrt (Nat.totient (p^l) : ℝ)) /
              ((p : ℝ)^(max i l))^2)))) ∧
    (∀ B : ℕ, 0 < B → ∀ p : (cutoffDimension B).primeFactors,
      Matrix.trace (cutoffPrimeReducedState B p) = 1 ∧
      (cutoffPrimeReducedState B p).conjTranspose = cutoffPrimeReducedState B p ∧
      (cutoffPrimeReducedState B p).PosSemidef ∧
      cutoffPrimeReducedState B p =
        ∑ i : Fin ((cutoffDimension B).factorization p+1),
          ∑ l : Fin ((cutoffDimension B).factorization p+1),
            (cutoffPrimeReducedEntry B p i l) •
              ketOuter (primeRegisterDim (cutoffDimension B) p)
                (cutoffPrimeSectorVector B p i) (cutoffPrimeSectorVector B p l)) ∧
    (∀ B p i l : ℕ, 0 < B → p.Prime → p ≤ B →
      physicalPrimeReducedEntry B p i l =
        Real.sqrt (Nat.totient (p^i) : ℝ) * Real.sqrt (Nat.totient (p^l) : ℝ) *
          (restrictedTotientSum (B/(p^(max i l))) p / restrictedTotientSum B 1)) ∧
    (∀ B : ℕ, 3 ≤ B → ∀ s : Finset (cutoffDimension B).primeFactors,
      s.Nonempty → (Finset.univ \ s).Nonempty → ¬ cutoffGroupSeparable B s) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    exact ⟨physicalPrimePurity_tendsto p hp, physicalPrimeLinearEntropy_tendsto p hp,
      primeLinearEntropy_eq_classical p hp, fun i l => physicalPrimeReducedEntry_tendsto p i l hp⟩
  · intro B hB p
    exact ⟨cutoffPrimeReducedState_trace B hB p, cutoffPrimeReducedState_selfAdjoint B p,
      cutoffPrimeReducedState_posSemidef B p, cutoffPrimeReducedState_reconstruction B hB p⟩
  · intro B p i l hB hp hpB
    rw [physicalPrimeReducedEntry_eq B p i l hB hp hpB, cutoffPrimeTotientRatio_eq_restricted]
  · exact cutoffGroup_nonseparable

/-- Real form of the exact coherent expectation, from the independently
defined physical observable and the verified finite correspondence. -/
theorem physicalCoherenceExpectation_exact (B n : ℕ) (hB : 0 < B)
    (hn : 0 < n) (hnB : n ≤ B) :
    physicalCoherenceExpectation B n =
      (moebiusReal n * (restrictedTotientSum (B/n) n / restrictedTotientSum B 1)) /
        Real.sqrt (Nat.totient n : ℝ) := by
  have ht : 0 < (Nat.totient n : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have hs := (Real.sqrt_pos.2 ht).ne'
  have he := physicalCorrelation_eq_scaled_coherence B n hB hn hnB
  rw [physicalCorrelationExpectation_exact B n hB hn hnB] at he
  apply (eq_div_iff hs).2
  exact (mul_comm _ _).trans he.symm

/-- M012.3 — The Möbius Quantum Coherence Theorem.
For the independently constructed self-adjoint contraction, the
exact coherent expectation, its squarefree nonvanishing, preservation
of correlation and destruction of coherence by complete physical
product Fourier dephasing, the common scaled limit, and the normalized
separable dephased product mixture. -/
theorem moebiusQuantumCoherenceTheorem (n : ℕ) (hn : 2 ≤ n) :
    (∀ B : ℕ, n ≤ B →
      (globalCoherenceObservable (cutoffDimension B) (cutoffDimension_pos B) n
        ⟨0,cutoffDimension_pos B⟩).conjTranspose =
          globalCoherenceObservable (cutoffDimension B) (cutoffDimension_pos B) n
            ⟨0,cutoffDimension_pos B⟩ ∧
      registerContraction (cutoffDimension B)
        (globalCoherenceObservable (cutoffDimension B) (cutoffDimension_pos B) n
          ⟨0,cutoffDimension_pos B⟩) ∧
      physicalCoherenceExpectation B n =
        (moebiusReal n * (restrictedTotientSum (B/n) n / restrictedTotientSum B 1)) /
          Real.sqrt (Nat.totient n : ℝ) ∧
      physicalCorrelationExpectation B n =
        Real.sqrt (Nat.totient n : ℝ)*physicalCoherenceExpectation B n ∧
      (ketPair (cutoffDimension B) (cutoffState B)
        (globalCoherenceObservable (cutoffDimension B) (cutoffDimension_pos B) n
          ⟨0,cutoffDimension_pos B⟩ *ᵥ cutoffState B) ≠ 0 ↔ Squarefree n) ∧
      Matrix.trace (globalCoherenceObservable (cutoffDimension B) (cutoffDimension_pos B) n
        ⟨0,cutoffDimension_pos B⟩ *
        canonicalProductFourierDephase (cutoffDimension B) (cutoffDimension_pos B)
          (cutoffState B)) = 0 ∧
      Matrix.trace (globalCorrelationOperator (cutoffDimension B) (cutoffDimension_pos B) n *
        canonicalProductFourierDephase (cutoffDimension B) (cutoffDimension_pos B)
          (cutoffState B)) =
        ketPair (cutoffDimension B) (cutoffState B)
          (globalCorrelationOperator (cutoffDimension B) (cutoffDimension_pos B) n *ᵥ
            cutoffState B)) ∧
    Tendsto (fun B : ℕ =>
      Real.sqrt ((n : ℝ)*(Nat.totient n : ℝ))*physicalCoherenceExpectation B n)
      atTop (𝓝 (classicalCorrelationCoefficient n)) ∧
    (∀ B : ℕ, 0 < B →
      ∃ w : ((p : (cutoffDimension B).primeFactors) →
        Fin (primeRegisterDim (cutoffDimension B) p)) → ℝ,
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
        canonicalProductFourierDephase (cutoffDimension B) (cutoffDimension_pos B)
          (cutoffState B) = ∑ i, (w i : ℂ) • ketOuter (cutoffDimension B)
            (productFourierKet (cutoffDimension B) (cutoffDimension_pos B)
              (fun p => localFourierKet (primeRegisterDim (cutoffDimension B) p)) i)
            (productFourierKet (cutoffDimension B) (cutoffDimension_pos B)
              (fun p => localFourierKet (primeRegisterDim (cutoffDimension B) p)) i)) := by
  have hn0 : 0 < n := by omega
  have hn1 : 1 < n := by omega
  refine ⟨?_,physicalScaledCoherence_tendsto n hn0,cutoffFourierDephase_convex⟩
  intro B hnB
  have hB := hn0.trans_le hnB
  have hd := dvd_cutoffDimension B n hn0 hnB
  exact ⟨globalCoherenceObservable_selfAdjoint _ _ _ _,
    globalCoherenceObservable_contraction _ _ n hn0 hd _,
    physicalCoherenceExpectation_exact B n hB hn0 hnB,
    physicalCorrelation_eq_scaled_coherence B n hB hn0 hnB,
    cutoffCoherence_expectation_ne_zero_iff_squarefree B n hB hn0 hnB,
    canonicalProductFourierDephase_coherence_zero _ _ n hn1 hd _ _,
    canonicalProductFourierDephase_correlation_preserved _ _ n _⟩

end ArithmeticQuantum
end TruncatedSieveFlux
