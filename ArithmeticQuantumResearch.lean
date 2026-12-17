module

public import VarianceResearch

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

end ArithmeticQuantum
end TruncatedSieveFlux
