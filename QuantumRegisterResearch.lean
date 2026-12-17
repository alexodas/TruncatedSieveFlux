module

public import Mathlib

public section

namespace TruncatedSieveFlux
namespace QuantumRegister

/-!
# Finite cyclic quantum register

The physical space is the complex coordinate Hilbert space on Fin N,
with its standard Euclidean inner product. Matrices below act in the
residue basis. No arithmetic covariance coefficient enters the definitions.
-/

/-- Matrices acting on the N-dimensional residue register. -/
abbrev RegisterMatrix (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

/-- The physical cyclic translation, sending the basis vector at y to
the basis vector at finRotate N y. Mathlib's permutation matrices act
by precomposition, hence the inverse permutation here. -/
noncomputable def cyclicTranslation (N : ℕ) : RegisterMatrix N :=
  ((finRotate N)⁻¹).permMatrix ℂ

theorem cyclicTranslation_conjTranspose_mul (N : ℕ) :
    (cyclicTranslation N).conjTranspose * cyclicTranslation N = 1 := by
  unfold cyclicTranslation
  rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
  simp

theorem cyclicTranslation_mul_conjTranspose (N : ℕ) :
    cyclicTranslation N * (cyclicTranslation N).conjTranspose = 1 := by
  unfold cyclicTranslation
  rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
  simp

/-- Congruence averaging matrix. Its entry is d/N precisely for pairs
of residues with the same reduction modulo d. -/
noncomputable def congruenceProjector (N d : ℕ) : RegisterMatrix N :=
  fun x y => if x.val % d = y.val % d then (d : ℂ)/(N : ℂ) else 0

theorem congruenceProjector_apply (N d : ℕ) (x y : Fin N) :
    congruenceProjector N d x y =
      if x.val % d = y.val % d then (d : ℂ)/(N : ℂ) else 0 := by
  unfold congruenceProjector
  rfl

/-- The averaging matrix is self-adjoint in the physical residue basis. -/
theorem congruenceProjector_selfAdjoint (N d : ℕ) :
    (congruenceProjector N d).conjTranspose = congruenceProjector N d := by
  ext x y
  rw [Matrix.conjTranspose_apply, congruenceProjector_apply,
    congruenceProjector_apply]
  by_cases h : x.val % d = y.val % d
  · rw [if_pos h, if_pos h.symm, star_div₀, star_natCast, star_natCast]
  · have h' : y.val % d ≠ x.val % d := Ne.symm h
    rw [if_neg h, if_neg h', star_zero]

/-- Finite block decomposition for complex-valued functions. -/
private theorem sum_range_mul_blocks (q d : ℕ) (f : ℕ → ℂ) :
    (∑ m ∈ Finset.range (q*d), f m) =
      ∑ k ∈ Finset.range q, ∑ t ∈ Finset.range d, f (k*d+t) := by
  induction q with
  | zero => simp
  | succ q ih =>
    calc
      _ = (∑ m ∈ Finset.range (q*d), f m) +
          ∑ t ∈ Finset.range d, f (q*d+t) := by
        simpa only [Nat.succ_mul] using Finset.sum_range_add f (q*d) d
      _ = _ := by rw [ih, Finset.sum_range_succ]

/-- Every residue class modulo a positive divisor d of N has exactly
N/d representatives in the physical register. Weighted form. -/
theorem residueFiber_sum (N d r : ℕ) (hd : 0 < d) (hdN : d ∣ N)
    (hr : r < d) (c : ℂ) :
    (∑ z : Fin N, if z.val % d = r then c else 0) =
      ((N/d : ℕ) : ℂ)*c := by
  obtain ⟨q, hq⟩ := hdN
  subst N
  rw [Fin.sum_univ_eq_sum_range
    (fun z : ℕ => if z % d = r then c else 0)]
  rw [Nat.mul_comm d q, sum_range_mul_blocks, Nat.mul_div_cancel _ hd]
  have hblock (k : ℕ) :
      (∑ t ∈ Finset.range d, if (k*d+t) % d = r then c else 0) = c := by
    calc
      _ = ∑ t ∈ Finset.range d, if t = r then c else 0 := by
        apply Finset.sum_congr rfl
        intro t ht
        have htd := Finset.mem_range.mp ht
        simp [Nat.add_mod, Nat.mod_eq_of_lt htd]
      _ = _ := by
        rw [Finset.sum_eq_single r]
        · simp
        · intro t _ hne
          simp [hne]
        · intro h
          exact (h (Finset.mem_range.mpr hr)).elim
  simp_rw [hblock]
  simp [nsmul_eq_mul]

/-- Reduction modulo a divisor factors through reduction modulo a
larger divisible modulus. -/
theorem congruence_of_dvd {d e a b : ℕ} (hde : d ∣ e)
    (h : a % e = b % e) : a % d = b % d := by
  calc
    _ = (a % e) % d := (Nat.mod_mod_of_dvd a hde).symm
    _ = (b % e) % d := by rw [h]
    _ = _ := Nat.mod_mod_of_dvd b hde

/-- Nested congruence projectors multiply to the coarser one. The proof
counts the actual intermediate residue indices in the matrix product. -/
theorem congruenceProjector_mul_of_dvd (N d e : ℕ)
    (hN : 0 < N) (hd : 0 < d) (he : 0 < e)
    (hde : d ∣ e) (heN : e ∣ N) :
    congruenceProjector N d * congruenceProjector N e =
      congruenceProjector N d := by
  have hnC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have heC : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have hmul : (((N/e : ℕ) : ℂ))*(e : ℂ) = (N : ℂ) := by
    exact_mod_cast Nat.div_mul_cancel heN
  ext x y
  rw [Matrix.mul_apply, congruenceProjector_apply]
  simp_rw [congruenceProjector_apply]
  by_cases hxy : x.val % d = y.val % d
  · rw [if_pos hxy]
    calc
      _ = ∑ z : Fin N, if z.val % e = y.val % e then
          ((d : ℂ)/(N : ℂ))*((e : ℂ)/(N : ℂ)) else 0 := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases hz : z.val % e = y.val % e
        · have hz' := congruence_of_dvd hde hz
          have hxz := hxy.trans hz'.symm
          simp [hz, hxz]
        · simp [hz]
      _ = _ := by
        rw [residueFiber_sum N e (y.val % e) he heN (Nat.mod_lt _ he)]
        calc
          _ = ((d : ℂ)/(N : ℂ)) *
              ((((N/e : ℕ) : ℂ)*(e : ℂ))/(N : ℂ)) := by ring
          _ = _ := by rw [hmul, div_self hnC, mul_one]
  · rw [if_neg hxy]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz : z.val % e = y.val % e
    · have hz' := congruence_of_dvd hde hz
      have hxz : x.val % d ≠ z.val % d := fun h => hxy (h.trans hz')
      simp [hz, hxz]
    · simp [hz]

/-- The congruence average is an orthogonal projector, since it is both
self-adjoint and idempotent on the actual physical register. -/
theorem congruenceProjector_idempotent (N d : ℕ) (hN : 0 < N)
    (hd : 0 < d) (hdN : d ∣ N) :
    congruenceProjector N d * congruenceProjector N d =
      congruenceProjector N d :=
  congruenceProjector_mul_of_dvd N d d hN hd hd (dvd_refl d) hdN

theorem congruenceProjector_mul_of_dvd_reverse (N d e : ℕ)
    (hN : 0 < N) (hd : 0 < d) (he : 0 < e)
    (hde : d ∣ e) (heN : e ∣ N) :
    congruenceProjector N e * congruenceProjector N d =
      congruenceProjector N d := by
  have h := congrArg (fun A : RegisterMatrix N => A.conjTranspose)
    (congruenceProjector_mul_of_dvd N d e hN hd he hde heN)
  simpa only [Matrix.conjTranspose_mul, congruenceProjector_selfAdjoint] using h

/-- The full residue congruence is the identity operator. -/
theorem congruenceProjector_full (N : ℕ) (hN : 0 < N) :
    congruenceProjector N N = 1 := by
  have hnC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  ext x y
  rw [congruenceProjector_apply, Matrix.one_apply,
    Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt,
    div_self hnC]
  by_cases h : x = y
  · subst y
    simp
  · have hv : x.val ≠ y.val := fun he => h (Fin.ext he)
    simp [h, hv]

/-- Trace of an averaging projector: its diagonal consists of N
identical entries d/N. -/
theorem congruenceProjector_trace (N d : ℕ) (hN : 0 < N) :
    Matrix.trace (congruenceProjector N d) = (d : ℂ) := by
  have hnC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold Matrix.trace
  simp [congruenceProjector_apply, nsmul_eq_mul]
  field_simp [hnC]

/-- Difference of nested orthogonal projectors. For consecutive prime
powers these are the candidate exact-period sectors. -/
noncomputable def congruenceDifference (N d e : ℕ) : RegisterMatrix N :=
  congruenceProjector N e - congruenceProjector N d

theorem congruenceDifference_selfAdjoint (N d e : ℕ) :
    (congruenceDifference N d e).conjTranspose = congruenceDifference N d e := by
  unfold congruenceDifference
  rw [Matrix.conjTranspose_sub, congruenceProjector_selfAdjoint,
    congruenceProjector_selfAdjoint]

theorem congruenceDifference_idempotent (N d e : ℕ)
    (hN : 0 < N) (hd : 0 < d) (he : 0 < e)
    (hde : d ∣ e) (heN : e ∣ N) :
    congruenceDifference N d e * congruenceDifference N d e =
      congruenceDifference N d e := by
  have hdN := hde.trans heN
  unfold congruenceDifference
  rw [sub_mul, mul_sub, mul_sub,
    congruenceProjector_idempotent N e hN he heN,
    congruenceProjector_mul_of_dvd_reverse N d e hN hd he hde heN,
    congruenceProjector_mul_of_dvd N d e hN hd he hde heN,
    congruenceProjector_idempotent N d hN hd hdN]
  simp

theorem congruenceDifference_mul_coarse (N d e : ℕ)
    (hN : 0 < N) (hd : 0 < d) (he : 0 < e)
    (hde : d ∣ e) (heN : e ∣ N) :
    congruenceDifference N d e * congruenceProjector N d = 0 := by
  unfold congruenceDifference
  rw [sub_mul, congruenceProjector_mul_of_dvd_reverse N d e hN hd he hde heN,
    congruenceProjector_idempotent N d hN hd (hde.trans heN), sub_self]

theorem congruenceDifference_trace (N d e : ℕ) (hN : 0 < N) :
    Matrix.trace (congruenceDifference N d e) = (e : ℂ)-(d : ℂ) := by
  unfold congruenceDifference
  rw [Matrix.trace_sub, congruenceProjector_trace N e hN,
    congruenceProjector_trace N d hN]

end QuantumRegister
end TruncatedSieveFlux
