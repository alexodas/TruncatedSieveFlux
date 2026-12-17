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

end ArithmeticQuantum
end TruncatedSieveFlux
