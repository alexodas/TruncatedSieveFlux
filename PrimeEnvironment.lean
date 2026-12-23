module

public import PrimeMarginalCRT

/-!
# Environment vectors for the prime-register channel

The input period is free to vary. All environment vectors use the same
residual coordinates at a fixed cutoff. Only occupied periods are normalized.
-/

@[expose] public section

namespace SieveThreshold.CRT.Protection

noncomputable section

/-- Zero extension of the positive residual amplitude to all natural indices.
The finite environment uses only coordinates in `residues B Q`. -/
def amplitude (B Q m u : ℕ) : ℝ :=
  if u ∈ residues (B / m) Q then
    Real.sqrt (u.totient : ℝ) / Real.sqrt (mass Q (B / m))
  else 0

/-- Real Gram entry of the environment vectors. -/
def overlap (B Q m n : ℕ) : ℝ :=
  ∑ u ∈ residues B Q, amplitude B Q m u * amplitude B Q n u

private theorem nested (Q : ℕ) {a b : ℕ} (h : a ≤ b) :
    residues a Q ⊆ residues b Q := by
  intro u hu
  obtain ⟨hi, hc⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨Finset.Icc_subset_Icc le_rfl h hi, hc⟩

theorem overlap_symm (B Q m n : ℕ) :
    overlap B Q m n = overlap B Q n m := by
  unfold overlap
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- In an ordered pair only the smaller residual support contributes. -/
theorem overlap_ordered (B Q m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hnB : n ≤ B) :
    overlap B Q m n = Real.sqrt (mass Q (B / n) / mass Q (B / m)) := by
  have ha := residual_mass_pos (B := B) Q hm (hmn.trans hnB)
  have hb := residual_mass_pos (B := B) Q (hm.trans_le hmn) hnB
  have hdiv : B / n ≤ B / m := (Nat.le_div_iff_mul_le hm).mpr
    ((Nat.mul_le_mul_left (B / n) hmn).trans (Nat.div_mul_le_self B n))
  have hsum : (∑ u ∈ residues (B / n) Q, (u.totient : ℝ)) = mass Q (B / n) := by
    simp only [residues, Finset.sum_filter, mass]
  calc
    overlap B Q m n =
        ∑ u ∈ residues (B / n) Q, amplitude B Q m u * amplitude B Q n u := by
      unfold overlap
      symm
      apply Finset.sum_subset (nested Q (Nat.div_le_self B n))
      intro u _ hu
      simp only [amplitude, if_neg hu, mul_zero]
    _ = ∑ u ∈ residues (B / n) Q, (u.totient : ℝ) /
          (Real.sqrt (mass Q (B / m)) * Real.sqrt (mass Q (B / n))) := by
      refine Finset.sum_congr rfl ?_
      intro u hu
      have hu' := nested Q hdiv hu
      rw [amplitude, if_pos hu', amplitude, if_pos hu, div_mul_div_comm,
        Real.mul_self_sqrt (Nat.cast_nonneg _)]
    _ = _ := by
      have ha' := Real.sqrt_pos.mpr ha
      have hb' := Real.sqrt_pos.mpr hb
      rw [← Finset.sum_div, hsum, Real.sqrt_div hb.le]
      apply (div_eq_iff (mul_pos ha' hb').ne').mpr
      rw [← mul_assoc, div_mul_cancel₀ _ ha'.ne', Real.mul_self_sqrt hb.le]

theorem overlap_self (B Q m : ℕ) (hm : 0 < m) (hmB : m ≤ B) :
    overlap B Q m m = 1 := by
  rw [overlap_ordered B Q m m hm le_rfl hmB,
    div_self (residual_mass_pos (B := B) Q hm hmB).ne', Real.sqrt_one]

theorem amplitude_eq_of_support (B Q m n : ℕ)
    (h : residues (B / m) Q = residues (B / n) Q) :
    amplitude B Q m = amplitude B Q n := by
  have hw := (mass_eq_iff_residues_eq Q (B / m) (B / n)).mpr h
  funext u
  unfold amplitude
  rw [h, hw]

variable {B p q : ℕ} {J : Type} [Fintype J] [DecidableEq J] {r : J → ℕ}
variable {s : Observed B}

/-- The environment Gram matrix agrees with the physical coherence matrix
on every occupied pair, in either order. -/
theorem overlap_eq_coherence (C : Chart s p q r) (hB : 0 < B)
    (x y : Labels B J) (hx : period p q r x ≤ B) (hy : period p q r y ≤ B) :
    overlap B (modulus p q r) (period p q r x) (period p q r y) =
      periodCoherence C x y := by
  rcases le_total (period p q r x) (period p q r y) with h | h
  · rw [overlap_ordered _ _ _ _ (period_pos C.distinct x) h hy,
      periodCoherence_eq C hB x y h hy]
  · rw [overlap_symm, periodCoherence_symm C hB x y,
      overlap_ordered _ _ _ _ (period_pos C.distinct y) h hx,
      periodCoherence_eq C hB y x h hx]

/-- Equality of the actual vectors, including their phases in the chosen
positive frame, characterizes a single point of the reconstructed line. -/
theorem coherence_one_iff_amplitude_eq (C : Chart s p q r) (hB : 0 < B)
    (x y : Labels B J) (hx : period p q r x ≤ B) (hy : period p q r y ≤ B) :
    periodCoherence C x y = 1 ↔
      amplitude B (modulus p q r) (period p q r x) =
      amplitude B (modulus p q r) (period p q r y) := by
  constructor
  · intro h
    exact amplitude_eq_of_support _ _ _ _ ((periodCoherence_one_iff C hB x y hx hy).mp h)
  · intro h
    rw [← overlap_eq_coherence C hB x y hx hy]
    have hn := overlap_self B (modulus p q r) _ (period_pos C.distinct y) hy
    unfold overlap at hn ⊢
    rw [h]
    exact hn

#print axioms overlap_self
#print axioms overlap_eq_coherence
#print axioms coherence_one_iff_amplitude_eq

/-! ## The induced channel on arbitrary input matrices

The index type may also contain a reference register. The environment
reads only the period assigned by the function m. -/

section Channel

open Matrix
open scoped Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def kraus (B Q : ℕ) (m : ι → ℕ) (u : ℕ) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i => (amplitude B Q (m i) u : ℂ))

theorem kraus_adjoint (B Q : ℕ) (m : ι → ℕ) (u : ℕ) :
    (kraus B Q m u)ᴴ = kraus B Q m u := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [kraus, Matrix.conjTranspose_apply, Complex.star_def]
  · simp [kraus, Matrix.conjTranspose_apply, Matrix.diagonal_apply, h, Ne.symm h]

def channel (B Q : ℕ) (m : ι → ℕ) (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ u ∈ residues B Q, kraus B Q m u * X * (kraus B Q m u)ᴴ

/-- Each matrix element is multiplied by its environment overlap. -/
theorem channel_apply (B Q : ℕ) (m : ι → ℕ) (X : Matrix ι ι ℂ) (i j : ι) :
    channel B Q m X i j = (overlap B Q (m i) (m j) : ℂ) * X i j := by
  simp only [channel, Matrix.sum_apply, overlap, Complex.ofReal_sum,
    Finset.sum_mul, Complex.ofReal_mul]
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [kraus_adjoint]
  simp only [kraus, Matrix.mul_diagonal, Matrix.diagonal_mul]
  exact mul_right_comm _ _ _

theorem channel_trace (B Q : ℕ) (m : ι → ℕ)
    (hm : ∀ i, 0 < m i ∧ m i ≤ B) (X : Matrix ι ι ℂ) :
    Matrix.trace (channel B Q m X) = Matrix.trace X := by
  unfold Matrix.trace
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [Matrix.diag_apply, channel_apply, overlap_self B Q (m i) (hm i).1 (hm i).2,
    Complex.ofReal_one, one_mul]

theorem kraus_complete (B Q : ℕ) (m : ι → ℕ)
    (hm : ∀ i, 0 < m i ∧ m i ≤ B) :
    (∑ u ∈ residues B Q, (kraus B Q m u)ᴴ * kraus B Q m u) = 1 := by
  have he : channel B Q m 1 = 1 := by
    ext i j
    rw [channel_apply]
    by_cases h : i = j
    · subst j
      rw [overlap_self B Q (m i) (hm i).1 (hm i).2, Complex.ofReal_one, one_mul]
    · simp [Matrix.one_apply, h]
  simpa only [channel, mul_one, kraus_adjoint] using he

/-- A matrix supported on equal-support pairs is fixed, even if its
entries include arbitrary coherences with a finite reference system. -/
theorem channel_fixed (B Q : ℕ) (m : ι → ℕ)
    (hm : ∀ i, 0 < m i ∧ m i ≤ B) (X : Matrix ι ι ℂ)
    (hs : ∀ i j, X i j ≠ 0 → residues (B / m i) Q = residues (B / m j) Q) :
    channel B Q m X = X := by
  ext i j
  rw [channel_apply]
  by_cases h : X i j = 0
  · rw [h, mul_zero]
  · have ha := amplitude_eq_of_support B Q (m i) (m j) (hs i j h)
    have ho : overlap B Q (m i) (m j) = 1 := by
      unfold overlap
      rw [ha]
      exact overlap_self B Q (m j) (hm j).1 (hm j).2
    rw [ho, Complex.ofReal_one, one_mul]

/-- Physical labels can be restricted to the occupied subspace by any
indexing map. The multiplier is read from the measured reduced state. -/
theorem channel_physical (C : Chart s p q r) (hB : 0 < B)
    (x : ι → Labels B J) (hx : ∀ i, period p q r (x i) ≤ B)
    (X : Matrix ι ι ℂ) (i j : ι) :
    channel B (modulus p q r) (fun k => period p q r (x k)) X i j =
      (periodCoherence C (x i) (x j) : ℂ) * X i j := by
  rw [channel_apply, overlap_eq_coherence C hB (x i) (x j) (hx i) (hx j)]

#print axioms channel_physical
#print axioms kraus_complete
#print axioms channel_trace
#print axioms channel_fixed

end Channel

end

end SieveThreshold.CRT.Protection
