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

/-! ## Prime-power sectors and their translated traces -/

/-- The columns of the physical matrix are shifted by the forward
rotation when multiplying on the right by the physical translation. -/
theorem mul_cyclicTranslation_apply (N : ℕ) (A : RegisterMatrix N)
    (x y : Fin N) :
    (A * cyclicTranslation N) x y = A x (finRotate N y) := by
  unfold cyclicTranslation
  rw [PEquiv.mul_toMatrix_apply]
  simp [Equiv.toPEquiv_symm, Equiv.toPEquiv_apply, Equiv.Perm.inv_def]

theorem cyclicTranslation_mul_apply (N : ℕ) (A : RegisterMatrix N)
    (x y : Fin N) :
    (cyclicTranslation N * A) x y = A ((finRotate N).symm x) y := by
  unfold cyclicTranslation
  rw [PEquiv.toMatrix_mul_apply]
  simp [Equiv.toPEquiv_apply, Equiv.Perm.inv_def]

/-- Rotating a physical residue once is addition of one modulo
every divisor of the register dimension. -/
theorem finRotate_mod_divisor (N d : ℕ) (hdN : d ∣ N) (x : Fin N) :
    (finRotate N x).val % d = (x.val+1) % d := by
  letI : NeZero N := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt x.isLt)⟩
  rw [finRotate_apply, Fin.val_add, Fin.val_one',
    Nat.mod_mod_of_dvd _ hdN]
  rw [Nat.add_mod x.val (1 % N) d, Nat.mod_mod_of_dvd 1 hdN,
    ← Nat.add_mod x.val 1 d]

/-- Congruence is preserved, in both directions, by simultaneous
physical cyclic translation. -/
theorem finRotate_congruence_iff (N d : ℕ) (hdN : d ∣ N) (x y : Fin N) :
    (finRotate N x).val % d = (finRotate N y).val % d ↔
      x.val % d = y.val % d := by
  rw [finRotate_mod_divisor N d hdN, finRotate_mod_divisor N d hdN]
  constructor
  · intro h
    exact Nat.ModEq.add_right_cancel' 1 h
  · intro h
    exact Nat.ModEq.add_right 1 h

theorem congruenceProjector_commutes_translation (N d : ℕ) (hdN : d ∣ N) :
    congruenceProjector N d * cyclicTranslation N =
      cyclicTranslation N * congruenceProjector N d := by
  ext x y
  rw [mul_cyclicTranslation_apply, cyclicTranslation_mul_apply,
    congruenceProjector_apply, congruenceProjector_apply]
  have h := finRotate_congruence_iff N d hdN ((finRotate N).symm x) y
  rw [Equiv.apply_symm_apply] at h
  by_cases hh : ((finRotate N).symm x).val % d = y.val % d
  · rw [if_pos (h.mpr hh), if_pos hh]
  · rw [if_neg (fun h' => hh (h.mp h')), if_neg hh]

/-- The diagonal of the translated projector is constant. A shift by
one preserves the congruence class exactly when the modulus is one. -/
theorem congruenceProjector_translation_diagonal (N d : ℕ) (hdN : d ∣ N)
    (x : Fin N) :
    (congruenceProjector N d * cyclicTranslation N) x x =
      if d = 1 then (d : ℂ)/(N : ℂ) else 0 := by
  rw [mul_cyclicTranslation_apply, congruenceProjector_apply,
    finRotate_mod_divisor N d hdN]
  have h : x.val % d = (x.val+1) % d ↔ d = 1 := by
    change x.val ≡ x.val+1 [MOD d] ↔ d = 1
    rw [Nat.left_modEq_add_iff, Nat.dvd_one]
  by_cases hh : d = 1
  · rw [if_pos (h.mpr hh), if_pos hh]
  · rw [if_neg (fun h' => hh (h.mp h')), if_neg hh]

theorem congruenceProjector_translation_trace (N d : ℕ)
    (hN : 0 < N) (hdN : d ∣ N) :
    Matrix.trace (congruenceProjector N d * cyclicTranslation N) =
      if d = 1 then 1 else 0 := by
  have hnC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold Matrix.trace
  simp only [Matrix.diag_apply, congruenceProjector_translation_diagonal N d hdN]
  by_cases hd : d = 1
  · subst d
    simp [nsmul_eq_mul, hnC]
  · simp [hd]

/-- Exact-period candidate sector on a prime-power register. The
spectral identification will be proved from the physical translation. -/
noncomputable def primeSector (p h : ℕ) : ℕ → RegisterMatrix (p^h)
  | 0 => congruenceProjector (p^h) 1
  | k+1 => congruenceDifference (p^h) (p^k) (p^(k+1))

theorem primeSector_zero (p h : ℕ) :
    primeSector p h 0 = congruenceProjector (p^h) 1 := by
  unfold primeSector
  rfl

theorem primeSector_succ (p h k : ℕ) :
    primeSector p h (k+1) =
      congruenceProjector (p^h) (p^(k+1)) -
        congruenceProjector (p^h) (p^k) := by
  unfold primeSector congruenceDifference
  rfl

theorem primeSector_selfAdjoint (p h k : ℕ) :
    (primeSector p h k).conjTranspose = primeSector p h k := by
  cases k with
  | zero => rw [primeSector_zero, congruenceProjector_selfAdjoint]
  | succ k =>
    rw [primeSector_succ, Matrix.conjTranspose_sub,
      congruenceProjector_selfAdjoint, congruenceProjector_selfAdjoint]

theorem primeSector_idempotent (p h k : ℕ) (hp : 0 < p) (hk : k ≤ h) :
    primeSector p h k * primeSector p h k = primeSector p h k := by
  cases k with
  | zero =>
    rw [primeSector_zero]
    exact congruenceProjector_idempotent _ _ (pow_pos hp _) (by decide) (one_dvd _)
  | succ k =>
    rw [primeSector_succ]
    exact congruenceDifference_idempotent _ _ _ (pow_pos hp _) (pow_pos hp _)
      (pow_pos hp _) (Nat.pow_dvd_pow p (by omega)) (Nat.pow_dvd_pow p hk)

/-- A fine difference annihilates every coarser averaging projector. -/
theorem congruenceDifference_mul_coarser (N a d e : ℕ)
    (hN : 0 < N) (ha : 0 < a) (hd : 0 < d) (he : 0 < e)
    (had : a ∣ d) (hde : d ∣ e) (heN : e ∣ N) :
    congruenceDifference N d e * congruenceProjector N a = 0 := by
  unfold congruenceDifference
  rw [sub_mul, congruenceProjector_mul_of_dvd_reverse N a e hN ha he
      (had.trans hde) heN,
    congruenceProjector_mul_of_dvd_reverse N a d hN ha hd had (hde.trans heN),
    sub_self]

theorem primeSector_mul_coarse (p h k j : ℕ) (hp : 0 < p)
    (hkh : k+1 ≤ h) (hjk : j ≤ k) :
    primeSector p h (k+1) * congruenceProjector (p^h) (p^j) = 0 := by
  rw [primeSector_succ]
  exact congruenceDifference_mul_coarser _ _ _ _ (pow_pos hp _)
    (pow_pos hp _) (pow_pos hp _) (pow_pos hp _)
    (Nat.pow_dvd_pow p hjk) (Nat.pow_dvd_pow p (by omega)) (Nat.pow_dvd_pow p hkh)

theorem primeSector_mul_of_lt (p h j k : ℕ) (hp : 0 < p)
    (hjk : j < k) (hkh : k ≤ h) :
    primeSector p h k * primeSector p h j = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    cases j with
    | zero =>
      rw [primeSector_zero, ← pow_zero p]
      exact primeSector_mul_coarse p h k 0 hp hkh (by omega)
    | succ j =>
      rw [primeSector_succ p h j, mul_sub,
        primeSector_mul_coarse p h k (j+1) hp hkh (by omega),
        primeSector_mul_coarse p h k j hp hkh (by omega), sub_self]

theorem primeSector_mul_of_ne (p h j k : ℕ) (hp : 0 < p)
    (hj : j ≤ h) (hk : k ≤ h) (hne : j ≠ k) :
    primeSector p h j * primeSector p h k = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hh := congrArg (fun A : RegisterMatrix (p^h) => A.conjTranspose)
      (primeSector_mul_of_lt p h j k hp hlt hk)
    simpa only [Matrix.conjTranspose_mul, primeSector_selfAdjoint,
      Matrix.conjTranspose_zero] using hh
  · exact primeSector_mul_of_lt p h k j hp hgt hj

/-- The partial sum of sector differences telescopes to the
congruence projector at the corresponding prime power. -/
theorem primeSector_sum_range (p h k : ℕ) :
    (∑ j ∈ Finset.range (k+1), primeSector p h j) =
      congruenceProjector (p^h) (p^k) := by
  induction k with
  | zero => simp [primeSector_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, primeSector_succ]
    abel

theorem primeSector_resolution (p h : ℕ) (hp : 0 < p) :
    (∑ j ∈ Finset.range (h+1), primeSector p h j) = 1 := by
  rw [primeSector_sum_range, congruenceProjector_full _ (pow_pos hp _)]

/-- The totient dimension comes from a difference of actual
congruence-projection traces, not an assigned multiplicity. -/
theorem primeSector_trace (p h k : ℕ) (hp : p.Prime) :
    Matrix.trace (primeSector p h k) = (Nat.totient (p^k) : ℂ) := by
  cases k with
  | zero => rw [primeSector_zero, congruenceProjector_trace _ _ (pow_pos hp.pos _)]; simp
  | succ k =>
    rw [primeSector_succ, Matrix.trace_sub,
      congruenceProjector_trace _ _ (pow_pos hp.pos _),
      congruenceProjector_trace _ _ (pow_pos hp.pos _),
      Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_sub hp.pos]
    push_cast
    rw [pow_succ]
    ring

theorem primeSector_commutes_translation (p h k : ℕ) (hk : k ≤ h) :
    primeSector p h k * cyclicTranslation (p^h) =
      cyclicTranslation (p^h) * primeSector p h k := by
  cases k with
  | zero =>
    rw [primeSector_zero, congruenceProjector_commutes_translation _ _ (one_dvd _)]
  | succ k =>
    rw [primeSector_succ, sub_mul, mul_sub,
      congruenceProjector_commutes_translation _ _ (Nat.pow_dvd_pow p hk),
      congruenceProjector_commutes_translation _ _ (Nat.pow_dvd_pow p (by omega))]

/-- The primitive translated trace is the Möbius function of the
prime power. Its value is derived from the physical shift matrix. -/
theorem primeSector_translation_trace (p h k : ℕ) (hp : p.Prime) (hk : k ≤ h) :
    Matrix.trace (primeSector p h k * cyclicTranslation (p^h)) =
      (ArithmeticFunction.moebius (p^k) : ℂ) := by
  cases k with
  | zero =>
    rw [primeSector_zero, congruenceProjector_translation_trace _ _ (pow_pos hp.pos _) (one_dvd _)]
    simp [ArithmeticFunction.moebius_apply_one]
  | succ k =>
    rw [primeSector_succ, sub_mul, Matrix.trace_sub,
      congruenceProjector_translation_trace _ _ (pow_pos hp.pos _) (Nat.pow_dvd_pow p hk),
      congruenceProjector_translation_trace _ _ (pow_pos hp.pos _) (Nat.pow_dvd_pow p (by omega))]
    have hne (j : ℕ) : p^(j+1) ≠ 1 := by
      have hh : 1 < p^(j+1) := one_lt_pow₀ hp.one_lt (by omega)
      exact hh.ne'
    rw [if_neg (hne k)]
    cases k with
    | zero => simp [ArithmeticFunction.moebius_apply_prime hp]
    | succ k =>
      rw [if_neg (hne k),
        ArithmeticFunction.moebius_apply_prime_pow hp (by omega : k+1+1 ≠ 0)]
      simp

/-! ## Fixed spaces of translation powers -/

open scoped Matrix

/-- Standard residue index of a natural number in a positive register. -/
def residueIndex (N : ℕ) (hN : 0 < N) (m : ℕ) : Fin N :=
  ⟨m % N, Nat.mod_lt m hN⟩

theorem residueIndex_val (N : ℕ) (hN : 0 < N) (m : ℕ) :
    (residueIndex N hN m).val = m % N := by
  unfold residueIndex
  rfl

theorem residueIndex_self (N : ℕ) (hN : 0 < N) (x : Fin N) :
    residueIndex N hN x.val = x := by
  apply Fin.ext
  rw [residueIndex_val, Nat.mod_eq_of_lt x.isLt]

theorem finRotate_residueIndex (N : ℕ) (hN : 0 < N) (m : ℕ) :
    finRotate N (residueIndex N hN m) = residueIndex N hN (m+1) := by
  apply Fin.ext
  rw [← Nat.mod_eq_of_lt (finRotate N (residueIndex N hN m)).isLt,
    finRotate_mod_divisor N N (dvd_refl N), residueIndex_val, residueIndex_val]
  exact (by simp [Nat.add_mod] : (m % N + 1) % N = (m+1) % N)

/-- Translation acts on coordinate kets by the inverse permutation. -/
theorem cyclicTranslation_mulVec_apply (N : ℕ) (v : Fin N → ℂ) (x : Fin N) :
    (cyclicTranslation N *ᵥ v) x = v ((finRotate N).symm x) := by
  unfold cyclicTranslation
  rw [Matrix.permMatrix_mulVec]
  rfl

/-- A power of the physical shift moves an amplitude forward by k. -/
theorem cyclicTranslation_pow_mulVec_residueIndex (N : ℕ) (hN : 0 < N)
    (k m : ℕ) (v : Fin N → ℂ) :
    ((cyclicTranslation N)^k *ᵥ v) (residueIndex N hN (m+k)) =
      v (residueIndex N hN m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec,
      show m+(k+1) = m+k+1 by omega, ← finRotate_residueIndex N hN (m+k),
      cyclicTranslation_mulVec_apply, Equiv.symm_apply_apply]
    exact ih

theorem residueIndex_mod_divisor (N d : ℕ) (hN : 0 < N)
    (hdN : d ∣ N) (m : ℕ) :
    (residueIndex N hN m).val % d = m % d := by
  rw [residueIndex_val, Nat.mod_mod_of_dvd _ hdN]

/-- Every vector in the range of the congruence projector is constant
on each residue class, a property of the actual coordinate amplitudes. -/
theorem congruenceProjector_mulVec_constant (N d : ℕ) (v : Fin N → ℂ)
    (x y : Fin N) (hxy : x.val % d = y.val % d) :
    (congruenceProjector N d *ᵥ v) x =
      (congruenceProjector N d *ᵥ v) y := by
  simp only [Matrix.mulVec, dotProduct, congruenceProjector_apply, hxy]

/-- The averaging projector fixes any vector constant on its fibers. -/
theorem congruenceProjector_mulVec_eq_self_of_constant (N d : ℕ)
    (hN : 0 < N) (hd : 0 < d) (hdN : d ∣ N)
    (v : Fin N → ℂ)
    (hv : ∀ x y : Fin N, x.val % d = y.val % d → v x = v y) :
    congruenceProjector N d *ᵥ v = v := by
  have hnC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hmul : (((N/d : ℕ) : ℂ))*(d : ℂ) = (N : ℂ) := by
    exact_mod_cast Nat.div_mul_cancel hdN
  funext x
  simp only [Matrix.mulVec, dotProduct, congruenceProjector_apply]
  calc
    _ = ∑ z : Fin N, if z.val % d = x.val % d then (d : ℂ)/(N : ℂ)*v x else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : z.val % d = x.val % d
      · rw [if_pos hz.symm, if_pos hz, hv z x hz]
      · rw [if_neg (Ne.symm hz), if_neg hz, zero_mul]
    _ = _ := by
      rw [residueFiber_sum N d (x.val % d) hd hdN (Nat.mod_lt _ hd)]
      calc
        _ = ((((N/d : ℕ) : ℂ)*(d : ℂ))/(N : ℂ))*v x := by ring
        _ = _ := by rw [hmul, div_self hnC, one_mul]

/-- The congruence projector is precisely the orthogonal projection
onto the fixed space of the d-th power of the physical cyclic shift. -/
theorem congruenceProjector_fixed_iff (N d : ℕ)
    (hN : 0 < N) (hd : 0 < d) (hdN : d ∣ N) (v : Fin N → ℂ) :
    congruenceProjector N d *ᵥ v = v ↔ (cyclicTranslation N)^d *ᵥ v = v := by
  constructor
  · intro hv
    have hc (x y : Fin N) (hxy : x.val % d = y.val % d) : v x = v y := by
      have hh := congruenceProjector_mulVec_constant N d v x y hxy
      rw [hv] at hh
      exact hh
    funext x
    let m := x.val + N - d
    have hdle : d ≤ N := Nat.le_of_dvd hN hdN
    have hm : m+d = x.val+N := by dsimp [m]; omega
    have hx : residueIndex N hN (m+d) = x := by
      apply Fin.ext
      rw [residueIndex_val, hm]
      simp [Nat.add_mod, Nat.mod_eq_of_lt x.isLt]
    have hh := cyclicTranslation_pow_mulVec_residueIndex N hN d m v
    rw [hx] at hh
    rw [hh]
    apply hc
    rw [residueIndex_mod_divisor N d hN hdN]
    have hmod : (m+d) % d = x.val % d := by
      rw [hm, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdN, add_zero, Nat.mod_mod]
    simpa [Nat.add_mod] using hmod
  · intro hv
    have hperiod (m : ℕ) : v (residueIndex N hN (m+d)) = v (residueIndex N hN m) := by
      have hh := cyclicTranslation_pow_mulVec_residueIndex N hN d m v
      rw [hv] at hh
      exact hh
    have hblocks (q r : ℕ) :
        v (residueIndex N hN (q*d+r)) = v (residueIndex N hN r) := by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show (q+1)*d+r = q*d+r+d by ring, hperiod, ih]
    have hreduce (x : Fin N) : v x = v (residueIndex N hN (x.val % d)) := by
      have hh := hblocks (x.val/d) (x.val%d)
      have he : x.val/d*d+x.val%d = x.val := by
        simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div x.val d
      rw [he, residueIndex_self] at hh
      exact hh
    apply congruenceProjector_mulVec_eq_self_of_constant N d hN hd hdN v
    intro x y hxy
    rw [hreduce x, hreduce y, hxy]

/-- Powers of the physical shift act on a translation eigenvector
by the corresponding scalar powers. -/
theorem cyclicTranslation_pow_mulVec_of_eigen (N : ℕ) (k : ℕ)
    (v : Fin N → ℂ) (lam : ℂ)
    (hv : cyclicTranslation N *ᵥ v = lam • v) :
    (cyclicTranslation N)^k *ᵥ v = lam^k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv,
      smul_smul, pow_succ]

/-- On any translation eigenvector the congruence projector is exactly
the spectral indicator of the equation lam^d = 1. -/
theorem congruenceProjector_mulVec_of_eigen (N d : ℕ)
    (hN : 0 < N) (hd : 0 < d) (hdN : d ∣ N)
    (v : Fin N → ℂ) (lam : ℂ)
    (hv : cyclicTranslation N *ᵥ v = lam • v) :
    congruenceProjector N d *ᵥ v = if lam^d = 1 then v else 0 := by
  classical
  by_cases hl : lam^d = 1
  · rw [if_pos hl]
    apply (congruenceProjector_fixed_iff N d hN hd hdN v).2
    rw [cyclicTranslation_pow_mulVec_of_eigen N d v lam hv, hl, one_smul]
  · rw [if_neg hl]
    let w := congruenceProjector N d *ᵥ v
    have hw : cyclicTranslation N *ᵥ w = lam • w := by
      dsimp [w]
      rw [Matrix.mulVec_mulVec, ← congruenceProjector_commutes_translation N d hdN,
        ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
    have hfix : congruenceProjector N d *ᵥ w = w := by
      dsimp [w]
      rw [Matrix.mulVec_mulVec, congruenceProjector_idempotent N d hN hd hdN]
    have h := (congruenceProjector_fixed_iff N d hN hd hdN w).1 hfix
    rw [cyclicTranslation_pow_mulVec_of_eigen N d w lam hw] at h
    change w = 0
    funext x
    have hx : lam^d * w x = w x := congrFun h x
    have hh : (lam^d-1)*w x = 0 := by rw [sub_mul, one_mul, hx, sub_self]
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hl)

/-- Sector differences are spectral indicators on every physical
translation eigenvector, including the trivial period-one sector. -/
theorem primeSector_mulVec_of_eigen (p h k : ℕ)
    (hp : 0 < p) (hk : k ≤ h) (v : Fin (p^h) → ℂ) (lam : ℂ)
    (hv : cyclicTranslation (p^h) *ᵥ v = lam • v) :
    primeSector p h k *ᵥ v =
      if lam^(p^k) = 1 ∧ (k = 0 ∨ lam^(p^(k-1)) ≠ 1) then v else 0 := by
  classical
  cases k with
  | zero =>
    rw [primeSector_zero,
      congruenceProjector_mulVec_of_eigen _ _ (pow_pos hp _) (by decide)
        (one_dvd _) v lam hv]
    simp
  | succ k =>
    rw [primeSector_succ, Matrix.sub_mulVec,
      congruenceProjector_mulVec_of_eigen _ _ (pow_pos hp _) (pow_pos hp _)
        (Nat.pow_dvd_pow p hk) v lam hv,
      congruenceProjector_mulVec_of_eigen _ _ (pow_pos hp _) (pow_pos hp _)
        (Nat.pow_dvd_pow p (by omega)) v lam hv]
    have himp (hh : lam^(p^k) = 1) : lam^(p^(k+1)) = 1 := by
      rw [pow_succ p k, pow_mul, hh, one_pow]
    by_cases h1 : lam^(p^k) = 1
    · simp [h1, himp h1]
    · by_cases h2 : lam^(p^(k+1)) = 1 <;> simp [h1, h2]

/-! ## Physical matrix elements of projected residue kets -/

/-- The Hermitian pairing of actual projected coordinate basis vectors
is a sandwich matrix element, without assuming sector invariance. -/
theorem projectedBasis_matrixElement (N : ℕ) (P A Q : RegisterMatrix N)
    (x y : Fin N) :
    (∑ i : Fin N, star ((P *ᵥ Pi.single x 1) i) *
      ((A *ᵥ (Q *ᵥ Pi.single y 1)) i)) =
      (P.conjTranspose * (A * Q)) x y := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.mulVec_single_one,
    Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.conjTranspose_apply]
  rfl

/-- A self-adjoint idempotent's projected basis ket has squared norm
equal to its diagonal entry. -/
theorem projectedBasis_normSq (N : ℕ) (P : RegisterMatrix N) (x : Fin N)
    (hP : P.conjTranspose = P) (hPP : P*P = P) :
    (∑ i : Fin N, star ((P *ᵥ Pi.single x 1) i) *
      ((P *ᵥ Pi.single x 1) i)) = P x x := by
  have h := projectedBasis_matrixElement N P 1 P x x
  rw [Matrix.one_mulVec, one_mul, hP, hPP] at h
  exact h

theorem primeSector_diagonal_constant (p h k : ℕ) (x y : Fin (p^h)) :
    primeSector p h k x x = primeSector p h k y y := by
  cases k with
  | zero => simp [primeSector_zero, congruenceProjector_apply]
  | succ k => simp [primeSector_succ, Matrix.sub_apply, congruenceProjector_apply]

theorem primeSector_diagonal (p h k : ℕ) (hp : p.Prime) (x : Fin (p^h)) :
    primeSector p h k x x = (Nat.totient (p^k) : ℂ)/(p^h : ℕ) := by
  have hn : ((p^h : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hp.pos h).ne'
  have hh := primeSector_trace p h k hp
  unfold Matrix.trace at hh
  simp only [Matrix.diag_apply] at hh
  have he : (∑ i : Fin (p^h), primeSector p h k i i) =
      ((p^h : ℕ) : ℂ)*primeSector p h k x x := by
    calc
      _ = ∑ _i : Fin (p^h), primeSector p h k x x := by
        apply Finset.sum_congr rfl
        intro i _
        exact primeSector_diagonal_constant p h k i x
      _ = _ := by simp [nsmul_eq_mul]
  rw [he] at hh
  apply (eq_div_iff hn).2
  rw [mul_comm]
  exact hh

theorem primeSector_projectedBasis_normSq (p h k : ℕ) (hp : p.Prime)
    (hk : k ≤ h) (x : Fin (p^h)) :
    (∑ i : Fin (p^h), star ((primeSector p h k *ᵥ Pi.single x 1) i) *
      ((primeSector p h k *ᵥ Pi.single x 1) i)) =
      (Nat.totient (p^k) : ℂ)/(p^h : ℕ) := by
  rw [projectedBasis_normSq _ _ _ (primeSector_selfAdjoint p h k)
    (primeSector_idempotent p h k hp.pos hk), primeSector_diagonal p h k hp]

theorem primeSector_translation_diagonal_constant (p h k : ℕ)
    (hk : k ≤ h) (x y : Fin (p^h)) :
    (primeSector p h k * cyclicTranslation (p^h)) x x =
      (primeSector p h k * cyclicTranslation (p^h)) y y := by
  cases k with
  | zero =>
    rw [primeSector_zero,
      congruenceProjector_translation_diagonal _ _ (one_dvd _),
      congruenceProjector_translation_diagonal _ _ (one_dvd _)]
  | succ k =>
    rw [primeSector_succ, sub_mul]
    simp only [Matrix.sub_apply,
      congruenceProjector_translation_diagonal _ _ (Nat.pow_dvd_pow p hk),
      congruenceProjector_translation_diagonal _ _ (Nat.pow_dvd_pow p (by omega : k ≤ h))]

theorem primeSector_translation_diagonal (p h k : ℕ) (hp : p.Prime)
    (hk : k ≤ h) (x : Fin (p^h)) :
    (primeSector p h k * cyclicTranslation (p^h)) x x =
      (ArithmeticFunction.moebius (p^k) : ℂ)/(p^h : ℕ) := by
  have hn : ((p^h : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hp.pos h).ne'
  have hh := primeSector_translation_trace p h k hp hk
  unfold Matrix.trace at hh
  simp only [Matrix.diag_apply] at hh
  have he : (∑ i : Fin (p^h), (primeSector p h k * cyclicTranslation (p^h)) i i) =
      ((p^h : ℕ) : ℂ)*(primeSector p h k * cyclicTranslation (p^h)) x x := by
    calc
      _ = ∑ _i : Fin (p^h), (primeSector p h k * cyclicTranslation (p^h)) x x := by
        apply Finset.sum_congr rfl
        intro i _
        exact primeSector_translation_diagonal_constant p h k hk i x
      _ = _ := by simp [nsmul_eq_mul]
  rw [he] at hh
  apply (eq_div_iff hn).2
  rw [mul_comm]
  exact hh

/-- The actual projected ket has the primitive translated matrix
element mu(p^k)/N before normalization. -/
theorem primeSector_projectedBasis_translation (p h k : ℕ) (hp : p.Prime)
    (hk : k ≤ h) (x : Fin (p^h)) :
    (∑ i : Fin (p^h), star ((primeSector p h k *ᵥ Pi.single x 1) i) *
      ((cyclicTranslation (p^h) *ᵥ (primeSector p h k *ᵥ Pi.single x 1)) i)) =
      (ArithmeticFunction.moebius (p^k) : ℂ)/(p^h : ℕ) := by
  rw [projectedBasis_matrixElement, primeSector_selfAdjoint,
    ← primeSector_commutes_translation p h k hk, ← mul_assoc,
    primeSector_idempotent p h k hp.pos hk, primeSector_translation_diagonal p h k hp hk]

/-- The normalized translation expectation, expressed as the quotient
of the matrix element by the squared norm of the actual projected ket. -/
theorem primeSector_projectedBasis_expectation (p h k : ℕ) (hp : p.Prime)
    (hk : k ≤ h) (x : Fin (p^h)) :
    (∑ i : Fin (p^h), star ((primeSector p h k *ᵥ Pi.single x 1) i) *
      ((cyclicTranslation (p^h) *ᵥ (primeSector p h k *ᵥ Pi.single x 1)) i)) /
    (∑ i : Fin (p^h), star ((primeSector p h k *ᵥ Pi.single x 1) i) *
      ((primeSector p h k *ᵥ Pi.single x 1) i)) =
      (ArithmeticFunction.moebius (p^k) : ℂ)/(Nat.totient (p^k) : ℂ) := by
  rw [primeSector_projectedBasis_translation p h k hp hk,
    primeSector_projectedBasis_normSq p h k hp hk]
  have hn : ((p^h : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hp.pos h).ne'
  have ht : (Nat.totient (p^k) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (pow_pos hp.pos k)).ne'
  field_simp [hn, ht]

/-! ## Exact orders and explicit unit sector kets -/

/-- The prime-power spectral indicator is precisely an order test. -/
theorem primeSector_mulVec_of_order (p h k : ℕ)
    (hp : p.Prime) (hk : k ≤ h) (v : Fin (p^h) → ℂ) (lam : ℂ)
    (hv : cyclicTranslation (p^h) *ᵥ v = lam • v) :
    primeSector p h k *ᵥ v =
      if orderOf lam = p^k then v else 0 := by
  classical
  rw [primeSector_mulVec_of_eigen p h k hp.pos hk v lam hv]
  have he : (lam^(p^k) = 1 ∧ (k = 0 ∨ lam^(p^(k-1)) ≠ 1)) ↔
      orderOf lam = p^k := by
    cases k with
    | zero => simp [orderOf_eq_one_iff]
    | succ k =>
      simp only [Nat.succ_ne_zero, false_or, Nat.add_sub_cancel]
      constructor
      · intro hh
        letI : Fact p.Prime := ⟨hp⟩
        exact orderOf_eq_prime_pow hh.2 hh.1
      · intro hh
        constructor
        · exact orderOf_dvd_iff_pow_eq_one.mp (hh ▸ dvd_refl (p^(k+1)))
        · intro hz
          have hd := orderOf_dvd_iff_pow_eq_one.mpr hz
          rw [hh] at hd
          have hle := Nat.le_of_dvd (pow_pos hp.pos k) hd
          have hlt : p^k < p^(k+1) := by
            rw [pow_succ]
            simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt (pow_pos hp.pos k)
          omega
  by_cases hh : orderOf lam = p^k
  · rw [if_pos (he.mpr hh), if_pos hh]
  · rw [if_neg (fun ht => hh (he.mp ht)), if_neg hh]

/-- Hermitian inner product in the actual finite coordinate register. -/
def ketPair (N : ℕ) (u v : Fin N → ℂ) : ℂ :=
  ∑ i : Fin N, star (u i) * v i

theorem ketPair_apply (N : ℕ) (u v : Fin N → ℂ) :
    ketPair N u v = ∑ i : Fin N, star (u i) * v i := by
  unfold ketPair
  rfl

theorem ketPair_real_smul (N : ℕ) (a b : ℝ) (u v : Fin N → ℂ) :
    ketPair N ((a : ℂ) • u) ((b : ℂ) • v) =
      ((a : ℂ)*(b : ℂ))*ketPair N u v := by
  rw [ketPair_apply, ketPair_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul, star_mul]
  have ha : star (a : ℂ) = (a : ℂ) := by simp
  rw [ha]
  ring

/-- Positive amplitude of the projection of a localized coordinate
ket onto a prime-power sector. -/
noncomputable def primeKetWeight (p h k : ℕ) : ℝ :=
  Real.sqrt ((Nat.totient (p^k) : ℝ)/(p^h : ℕ))

theorem primeKetWeight_pos (p h k : ℕ) (hp : p.Prime) :
    0 < primeKetWeight p h k := by
  unfold primeKetWeight
  apply Real.sqrt_pos.2
  have ht : 0 < Nat.totient (p^k) := Nat.totient_pos.mpr (pow_pos hp.pos k)
  exact div_pos (by exact_mod_cast ht) (by exact_mod_cast (pow_pos hp.pos h))

theorem primeKetWeight_sq (p h k : ℕ) :
    primeKetWeight p h k ^ 2 = (Nat.totient (p^k) : ℝ)/(p^h : ℕ) := by
  unfold primeKetWeight
  exact Real.sq_sqrt (by positivity)

theorem primeKetWeight_sq_complex (p h k : ℕ) :
    ((primeKetWeight p h k : ℝ) : ℂ)^2 =
      (Nat.totient (p^k) : ℂ)/(p^h : ℕ) := by
  rw [← Complex.ofReal_pow, primeKetWeight_sq, Complex.ofReal_div]
  simp

/-- The actual projected ket divided by its positive norm. The
localized coordinate x is an input, not a sector coefficient. -/
noncomputable def primeUnitKet (p h k : ℕ) (x : Fin (p^h)) : Fin (p^h) → ℂ :=
  ((primeKetWeight p h k)⁻¹ : ℝ) • (primeSector p h k *ᵥ Pi.single x 1)

theorem primeUnitKet_eq (p h k : ℕ) (x : Fin (p^h)) :
    primeUnitKet p h k x =
      (((primeKetWeight p h k)⁻¹ : ℝ) : ℂ) •
        (primeSector p h k *ᵥ Pi.single x 1) := by
  unfold primeUnitKet
  rfl

theorem primeUnitKet_normalized (p h k : ℕ) (hp : p.Prime)
    (hk : k ≤ h) (x : Fin (p^h)) :
    ketPair (p^h) (primeUnitKet p h k x) (primeUnitKet p h k x) = 1 := by
  have hn : ((primeKetWeight p h k : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (primeKetWeight_pos p h k hp).ne'
  rw [primeUnitKet_eq, ketPair_real_smul, ketPair_apply,
    primeSector_projectedBasis_normSq p h k hp hk,
    ← primeKetWeight_sq_complex, Complex.ofReal_inv]
  field_simp [hn]

theorem primeUnitKet_orthogonal (p h j k : ℕ) (hp : p.Prime)
    (hj : j ≤ h) (hk : k ≤ h) (hne : j ≠ k) (x y : Fin (p^h)) :
    ketPair (p^h) (primeUnitKet p h j x) (primeUnitKet p h k y) = 0 := by
  rw [primeUnitKet_eq, primeUnitKet_eq, ketPair_real_smul, ketPair_apply]
  have hh := projectedBasis_matrixElement (p^h) (primeSector p h j) 1
    (primeSector p h k) x y
  rw [Matrix.one_mulVec, one_mul, primeSector_selfAdjoint,
    primeSector_mul_of_ne p h j k hp.pos hj hk hne] at hh
  rw [hh]
  simp

/-- The physical sector projector fixes its normalized projected ket. -/
theorem primeUnitKet_in_sector (p h k : ℕ) (hp : p.Prime)
    (hk : k ≤ h) (x : Fin (p^h)) :
    primeSector p h k *ᵥ primeUnitKet p h k x = primeUnitKet p h k x := by
  rw [primeUnitKet_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    primeSector_idempotent p h k hp.pos hk]

theorem primeUnitKet_translation (p h k : ℕ) (hp : p.Prime)
    (hk : k ≤ h) (x : Fin (p^h)) :
    ketPair (p^h) (primeUnitKet p h k x)
      (cyclicTranslation (p^h) *ᵥ primeUnitKet p h k x) =
      (ArithmeticFunction.moebius (p^k) : ℂ)/(Nat.totient (p^k) : ℂ) := by
  have hn : ((p^h : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hp.pos h).ne'
  have ht : (Nat.totient (p^k) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (pow_pos hp.pos k)).ne'
  have hw : ((primeKetWeight p h k : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (primeKetWeight_pos p h k hp).ne'
  rw [primeUnitKet_eq, Matrix.mulVec_smul, ketPair_real_smul, ketPair_apply,
    primeSector_projectedBasis_translation p h k hp hk, Complex.ofReal_inv]
  have hsq := primeKetWeight_sq_complex p h k
  calc
    _ = (((primeKetWeight p h k : ℝ) : ℂ)^2)⁻¹ *
        ((ArithmeticFunction.moebius (p^k) : ℂ)/(p^h : ℕ)) := by
          field_simp [hw]
    _ = _ := by rw [hsq]; field_simp [hn, ht]

/-! ## Binary Chinese remainder coordinates -/

/-- The CRT coordinate map on the actual finite residue basis. -/
def crtCoordinates (N M : ℕ) (hN : 0 < N) (hM : 0 < M)
    (x : Fin (N*M)) : Fin N × Fin M :=
  (residueIndex N hN x.val, residueIndex M hM x.val)

theorem crtCoordinates_apply (N M : ℕ) (hN : 0 < N) (hM : 0 < M)
    (x : Fin (N*M)) :
    crtCoordinates N M hN hM x =
      (residueIndex N hN x.val, residueIndex M hM x.val) := by
  unfold crtCoordinates
  rfl

theorem crtCoordinates_bijective (N M : ℕ) (hN : 0 < N) (hM : 0 < M)
    (hc : N.Coprime M) :
    Function.Bijective (crtCoordinates N M hN hM) := by
  constructor
  · intro x y he
    rw [crtCoordinates_apply, crtCoordinates_apply] at he
    have ha := congrArg (fun z : Fin N × Fin M => z.1.val) he
    have hb := congrArg (fun z : Fin N × Fin M => z.2.val) he
    simp only [residueIndex_val] at ha hb
    have h := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨ha,hb⟩
    change x.val % (N*M) = y.val % (N*M) at h
    rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at h
    exact Fin.ext h
  · rintro ⟨a,b⟩
    let m := Nat.chineseRemainder hc a.val b.val
    let x : Fin (N*M) := ⟨m.val,
      Nat.chineseRemainder_lt_mul hc a.val b.val hN.ne' hM.ne'⟩
    refine ⟨x, ?_⟩
    rw [crtCoordinates_apply]
    apply Prod.ext
    · apply Fin.ext
      rw [residueIndex_val]
      change m.val % N = a.val
      have hh := m.property.1
      change m.val % N = a.val % N at hh
      simpa only [Nat.mod_eq_of_lt a.isLt] using hh
    · apply Fin.ext
      rw [residueIndex_val]
      change m.val % M = b.val
      have hh := m.property.2
      change m.val % M = b.val % M at hh
      simpa only [Nat.mod_eq_of_lt b.isLt] using hh

/-- Actual basis permutation for the binary CRT identification. -/
noncomputable def crtEquiv (N M : ℕ) (hN : 0 < N) (hM : 0 < M)
    (hc : N.Coprime M) : Fin (N*M) ≃ Fin N × Fin M :=
  Equiv.ofBijective _ (crtCoordinates_bijective N M hN hM hc)

theorem crtEquiv_apply (N M : ℕ) (hN : 0 < N) (hM : 0 < M)
    (hc : N.Coprime M) (x : Fin (N*M)) :
    crtEquiv N M hN hM hc x = crtCoordinates N M hN hM x := by
  unfold crtEquiv
  rfl

/-- The CRT basis permutation intertwines the actual cyclic rotation
with simultaneous local cyclic rotations. -/
theorem crtCoordinates_rotate (N M : ℕ) (hN : 0 < N) (hM : 0 < M)
    (x : Fin (N*M)) :
    crtCoordinates N M hN hM (finRotate (N*M) x) =
      (finRotate N (crtCoordinates N M hN hM x).1,
       finRotate M (crtCoordinates N M hN hM x).2) := by
  simp only [crtCoordinates_apply, finRotate_residueIndex]
  apply Prod.ext
  · apply Fin.ext
    simp only [residueIndex_val]
    exact finRotate_mod_divisor (N*M) N (dvd_mul_right N M) x
  · apply Fin.ext
    simp only [residueIndex_val]
    exact finRotate_mod_divisor (N*M) M (dvd_mul_left M N) x

/-- Entrywise factorization of the physical congruence projector under
the CRT basis permutation. This is the binary tensor identity. -/
theorem congruenceProjector_crt (N M a b : ℕ)
    (hN : 0 < N) (hM : 0 < M)
    (ha : a ∣ N) (hb : b ∣ M) (hc : a.Coprime b)
    (x y : Fin (N*M)) :
    congruenceProjector (N*M) (a*b) x y =
      congruenceProjector N a (crtCoordinates N M hN hM x).1
        (crtCoordinates N M hN hM y).1 *
      congruenceProjector M b (crtCoordinates N M hN hM x).2
        (crtCoordinates N M hN hM y).2 := by
  simp only [congruenceProjector_apply, crtCoordinates_apply,
    residueIndex_mod_divisor N a hN ha, residueIndex_mod_divisor M b hM hb]
  have he : x.val % a = y.val % a ∧ x.val % b = y.val % b ↔
      x.val % (a*b) = y.val % (a*b) :=
    Nat.modEq_and_modEq_iff_modEq_mul hc
  by_cases h1 : x.val % a = y.val % a
  · by_cases h2 : x.val % b = y.val % b
    · rw [if_pos (he.mp ⟨h1,h2⟩), if_pos h1, if_pos h2, Nat.cast_mul, Nat.cast_mul]
      ring
    · rw [if_neg (fun h => h2 (he.mpr h).2), if_pos h1, if_neg h2, mul_zero]
  · rw [if_neg (fun h => h1 (he.mpr h).1), if_neg h1, zero_mul]

/-! ## Spectral completeness of the physical cyclic shift -/

/-- The N-th power of the physical cyclic shift fixes every coordinate ket. -/
theorem cyclicTranslation_pow_dimension_mulVec (N : ℕ) (hN : 0 < N)
    (v : Fin N → ℂ) : (cyclicTranslation N)^N *ᵥ v = v := by
  funext x
  have hh := cyclicTranslation_pow_mulVec_residueIndex N hN N x.val v
  have hx : residueIndex N hN (x.val+N) = x := by
    apply Fin.ext
    rw [residueIndex_val]
    simp [Nat.add_mod, Nat.mod_eq_of_lt x.isLt]
  rw [hx, residueIndex_self] at hh
  exact hh

theorem cyclicTranslation_pow_dimension (N : ℕ) (hN : 0 < N) :
    (cyclicTranslation N)^N = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [cyclicTranslation_pow_dimension_mulVec N hN, Matrix.one_mulVec]

/-- The linear endomorphism of the physical coordinate register. -/
noncomputable def cyclicEnd (N : ℕ) : Module.End ℂ (Fin N → ℂ) :=
  (cyclicTranslation N).toLin'

theorem cyclicEnd_apply (N : ℕ) (v : Fin N → ℂ) :
    cyclicEnd N v = cyclicTranslation N *ᵥ v := by
  unfold cyclicEnd
  rw [Matrix.toLin'_apply]

theorem cyclicEnd_pow_dimension (N : ℕ) (hN : 0 < N) :
    (cyclicEnd N)^N = 1 := by
  unfold cyclicEnd
  rw [← Matrix.toLin'_pow, cyclicTranslation_pow_dimension N hN, Matrix.toLin'_one]
  rfl

/-- The physical cyclic shift is semisimple: it is annihilated by the
squarefree polynomial X^N-1 in characteristic zero. -/
theorem cyclicEnd_isSemisimple (N : ℕ) (hN : 0 < N) :
    (cyclicEnd N).IsSemisimple := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := (Polynomial.X^N-1 : Polynomial ℂ))
    (Polynomial.X_pow_sub_one_separable_iff.mpr hn).squarefree
  simp [cyclicEnd_pow_dimension N hN]

/-- All translation eigenspaces span the actual physical register.
Together with the order-indicator theorem this proves the spectral
identification of the prime-power sectors, not just their action on
a possibly incomplete family of eigenvectors. -/
theorem cyclicEnd_eigenspaces_span (N : ℕ) (hN : 0 < N) :
    (⨆ lam : ℂ, (cyclicEnd N).eigenspace lam) = ⊤ :=
  (cyclicEnd_isSemisimple N hN).iSup_eigenspace_eq_top

/-- Every nonzero eigenvector of the physical shift has an eigenvalue
whose multiplicative order divides the register dimension. -/
theorem cyclicTranslation_eigen_order_dvd (N : ℕ) (hN : 0 < N)
    (v : Fin N → ℂ) (lam : ℂ) (hv0 : v ≠ 0)
    (hv : cyclicTranslation N *ᵥ v = lam • v) : orderOf lam ∣ N := by
  have hh := cyclicTranslation_pow_mulVec_of_eigen N N v lam hv
  rw [cyclicTranslation_pow_dimension_mulVec N hN] at hh
  apply orderOf_dvd_iff_pow_eq_one.mpr
  by_contra hn
  apply hv0
  funext x
  have hx : v x = lam^N * v x := congrFun hh x
  have hz : (lam^N-1)*v x = 0 := by rw [sub_mul, one_mul, ← hx, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn)

/-! ## Binary CRT factorization of the physical translation -/

/-- The physical translation has a single nonzero entry per column,
at the forward cyclic rotation of the input basis index. -/
theorem cyclicTranslation_entry (N : ℕ) (x y : Fin N) :
    cyclicTranslation N x y = if x = finRotate N y then 1 else 0 := by
  have hh := mul_cyclicTranslation_apply N (1 : RegisterMatrix N) x y
  rw [one_mul, Matrix.one_apply] at hh
  exact hh

/-- Under CRT, the physical shift is the simultaneous local shift,
entry by entry in the actual residue basis. -/
theorem cyclicTranslation_crt (N M : ℕ) (hN : 0 < N) (hM : 0 < M)
    (hc : N.Coprime M) (x y : Fin (N*M)) :
    cyclicTranslation (N*M) x y =
      cyclicTranslation N (crtCoordinates N M hN hM x).1
        (crtCoordinates N M hN hM y).1 *
      cyclicTranslation M (crtCoordinates N M hN hM x).2
        (crtCoordinates N M hN hM y).2 := by
  simp only [cyclicTranslation_entry]
  have he : x = finRotate (N*M) y ↔
      (crtCoordinates N M hN hM x).1 = finRotate N (crtCoordinates N M hN hM y).1 ∧
      (crtCoordinates N M hN hM x).2 = finRotate M (crtCoordinates N M hN hM y).2 := by
    constructor
    · intro hh
      subst x
      rw [crtCoordinates_rotate N M hN hM]
      exact ⟨rfl,rfl⟩
    · intro hh
      apply (crtCoordinates_bijective N M hN hM hc).1
      rw [crtCoordinates_rotate N M hN hM]
      exact Prod.ext hh.1 hh.2
  by_cases ha : (crtCoordinates N M hN hM x).1 =
      finRotate N (crtCoordinates N M hN hM y).1
  · by_cases hb : (crtCoordinates N M hN hM x).2 =
        finRotate M (crtCoordinates N M hN hM y).2
    · rw [if_pos (he.mpr ⟨ha,hb⟩), if_pos ha, if_pos hb, mul_one]
    · rw [if_neg (fun h => hb (he.mp h).2), if_pos ha, if_neg hb, mul_zero]
  · rw [if_neg (fun h => ha (he.mp h).1), if_neg ha, zero_mul]

/-- The CRT basis permutation is an isometry for the physical
coordinate Hermitian inner product. -/
theorem ketPair_crt (N M : ℕ) (hN : 0 < N) (hM : 0 < M)
    (hc : N.Coprime M) (u v : Fin N × Fin M → ℂ) :
    ketPair (N*M) (u ∘ crtEquiv N M hN hM hc) (v ∘ crtEquiv N M hN hM hc) =
      ∑ i : Fin N × Fin M, star (u i) * v i := by
  rw [ketPair_apply]
  exact Fintype.sum_equiv (crtEquiv N M hN hM hc) _ _ (fun i => rfl)

open scoped Kronecker

/-- The physical CRT basis reindexing realizes the tensor product of
local translations as an equality of matrices, not merely of traces. -/
theorem cyclicTranslation_crt_kronecker (N M : ℕ) (hN : 0 < N) (hM : 0 < M)
    (hc : N.Coprime M) :
    cyclicTranslation (N*M) =
      (cyclicTranslation N ⊗ₖ cyclicTranslation M).submatrix
        (crtEquiv N M hN hM hc) (crtEquiv N M hN hM hc) := by
  ext x y
  change _ = (cyclicTranslation N ⊗ₖ cyclicTranslation M)
    (crtEquiv N M hN hM hc x) (crtEquiv N M hN hM hc y)
  rw [crtEquiv_apply, crtEquiv_apply]
  exact cyclicTranslation_crt N M hN hM hc x y

theorem congruenceProjector_crt_kronecker (N M a b : ℕ)
    (hN : 0 < N) (hM : 0 < M) (hc : N.Coprime M)
    (ha : a ∣ N) (hb : b ∣ M) (hab : a.Coprime b) :
    congruenceProjector (N*M) (a*b) =
      (congruenceProjector N a ⊗ₖ congruenceProjector M b).submatrix
        (crtEquiv N M hN hM hc) (crtEquiv N M hN hM hc) := by
  ext x y
  change _ = (congruenceProjector N a ⊗ₖ congruenceProjector M b)
    (crtEquiv N M hN hM hc x) (crtEquiv N M hN hM hc y)
  rw [crtEquiv_apply, crtEquiv_apply]
  exact congruenceProjector_crt N M a b hN hM ha hb hab x y

/-! ## Off-diagonal translation matrix elements of local unit kets -/

/-- Distinct local sector vectors have zero translation matrix element.
This follows from commutation and orthogonality of the full projections,
not invariance of the individual one-dimensional ket lines. -/
theorem primeUnitKet_translation_offDiagonal (p h j k : ℕ)
    (hp : p.Prime) (hj : j ≤ h) (hk : k ≤ h) (hne : j ≠ k)
    (x y : Fin (p^h)) :
    ketPair (p^h) (primeUnitKet p h j x)
      (cyclicTranslation (p^h) *ᵥ primeUnitKet p h k y) = 0 := by
  rw [primeUnitKet_eq, primeUnitKet_eq, Matrix.mulVec_smul,
    ketPair_real_smul, ketPair_apply, projectedBasis_matrixElement,
    primeSector_selfAdjoint, ← primeSector_commutes_translation p h k hk,
    ← mul_assoc, primeSector_mul_of_ne p h j k hp.pos hj hk hne]
  simp

/-- Projected components reconstruct the localized coordinate ket.
This is the local precursor of the global cutoff-state expansion. -/
theorem primeSector_projectedBasis_sum (p h : ℕ) (hp : p.Prime)
    (x : Fin (p^h)) :
    (∑ k ∈ Finset.range (h+1), primeSector p h k *ᵥ Pi.single x 1) =
      Pi.single x 1 := by
  have hh := primeSector_resolution p h hp.pos
  funext i
  have he := congrArg (fun A : RegisterMatrix (p^h) => A i x) hh
  simpa only [Finset.sum_apply, Matrix.sum_apply, Matrix.mulVec_single_one,
    Matrix.col_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using he

/-! ## CRT for an arbitrary finite family of physical registers -/

section FiniteCRT

variable {ι : Type*}

/-- Congruence modulo a product of pairwise coprime moduli is exactly
simultaneous congruence modulo all its factors. -/
theorem modEq_finset_prod (s : Finset ι) (n : ι → ℕ)
    (hc : Pairwise (fun i j => (n i).Coprime (n j))) (a b : ℕ) :
    a ≡ b [MOD ∏ i ∈ s, n i] ↔ ∀ i ∈ s, a ≡ b [MOD n i] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | @insert i s hi ih =>
    have hcop : (n i).Coprime (∏ j ∈ s, n j) :=
      Nat.coprime_prod_right_iff.mpr (fun j hj => hc (fun he => hi (he ▸ hj)))
    rw [Finset.prod_insert hi, ← Nat.modEq_and_modEq_iff_modEq_mul hcop, ih]
    simp

variable [Fintype ι]

theorem finiteRegisterDimension_pos (n : ι → ℕ) (hn : ∀ i, 0 < n i) :
    0 < ∏ i, n i :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => (hn i).ne'))

/-- Physical coordinate map on a finite product of cyclic registers. -/
def finiteCRTCoordinates (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (x : Fin (∏ i, n i)) : (i : ι) → Fin (n i) :=
  fun i => residueIndex (n i) (hn i) x.val

theorem finiteCRTCoordinates_apply (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (x : Fin (∏ i, n i)) (i : ι) :
    finiteCRTCoordinates n hn x i = residueIndex (n i) (hn i) x.val := by
  unfold finiteCRTCoordinates
  rfl

theorem finiteCRTCoordinates_bijective (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) (hc : Pairwise (fun i j => (n i).Coprime (n j))) :
    Function.Bijective (finiteCRTCoordinates n hn) := by
  classical
  constructor
  · intro x y he
    have hh (i : ι) : x.val % n i = y.val % n i := by
      have hh := congrArg Fin.val (congrFun he i)
      simpa only [finiteCRTCoordinates_apply, residueIndex_val] using hh
    have hm := (modEq_finset_prod Finset.univ n hc x.val y.val).mpr
      (fun i _ => hh i)
    change x.val % (∏ i, n i) = y.val % (∏ i, n i) at hm
    rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at hm
    exact Fin.ext hm
  · intro v
    have hn' : ∀ i ∈ (Finset.univ : Finset ι), n i ≠ 0 :=
      fun i _ => (hn i).ne'
    have hc' : Set.Pairwise (↑(Finset.univ : Finset ι) : Set ι)
        (fun i j => (n i).Coprime (n j)) :=
      fun _ _ _ _ hij => hc hij
    let m := Nat.chineseRemainderOfFinset (fun i => (v i).val) n Finset.univ hn' hc'
    let x : Fin (∏ i, n i) :=
      ⟨m.val, Nat.chineseRemainderOfFinset_lt_prod _ _ hn' hc'⟩
    refine ⟨x, ?_⟩
    funext i
    apply Fin.ext
    rw [finiteCRTCoordinates_apply, residueIndex_val]
    change m.val % n i = (v i).val
    have hh := m.property i (Finset.mem_univ i)
    change m.val % n i = (v i).val % n i at hh
    simpa only [Nat.mod_eq_of_lt (v i).isLt] using hh

/-- Global CRT basis permutation for any finite coprime family. -/
noncomputable def finiteCRTEquiv (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (hc : Pairwise (fun i j => (n i).Coprime (n j))) :
    Fin (∏ i, n i) ≃ ((i : ι) → Fin (n i)) :=
  Equiv.ofBijective _ (finiteCRTCoordinates_bijective n hn hc)

theorem finiteCRTEquiv_apply (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (hc : Pairwise (fun i j => (n i).Coprime (n j))) (x : Fin (∏ i, n i)) :
    finiteCRTEquiv n hn hc x = finiteCRTCoordinates n hn x := by
  unfold finiteCRTEquiv
  rfl

theorem finiteCRTCoordinates_rotate (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (x : Fin (∏ i, n i)) (i : ι) :
    finiteCRTCoordinates n hn (finRotate (∏ i, n i) x) i =
      finRotate (n i) (finiteCRTCoordinates n hn x i) := by
  rw [finiteCRTCoordinates_apply, finiteCRTCoordinates_apply, finRotate_residueIndex]
  apply Fin.ext
  rw [residueIndex_val, residueIndex_val]
  exact finRotate_mod_divisor _ _ (Finset.dvd_prod_of_mem n (Finset.mem_univ i)) x

/-- The basis permutation preserves the full Hermitian coordinate pairing. -/
theorem ketPair_finiteCRT [DecidableEq ι] (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (hc : Pairwise (fun i j => (n i).Coprime (n j)))
    (u v : ((i : ι) → Fin (n i)) → ℂ) :
    ketPair (∏ i, n i) (u ∘ finiteCRTEquiv n hn hc)
      (v ∘ finiteCRTEquiv n hn hc) =
      ∑ i : ((i : ι) → Fin (n i)), star (u i) * v i := by
  rw [ketPair_apply]
  exact Fintype.sum_equiv (finiteCRTEquiv n hn hc) _ _ (fun i => rfl)

/-- The global cyclic shift factors entrywise into all the local
physical shifts, under the finite CRT basis permutation. -/
theorem cyclicTranslation_finiteCRT (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (hc : Pairwise (fun i j => (n i).Coprime (n j)))
    (x y : Fin (∏ i, n i)) :
    cyclicTranslation (∏ i, n i) x y =
      ∏ i, cyclicTranslation (n i) (finiteCRTCoordinates n hn x i)
        (finiteCRTCoordinates n hn y i) := by
  classical
  simp only [cyclicTranslation_entry, Finset.prod_ite_zero, Finset.prod_const_one,
    Finset.mem_univ, true_implies]
  have he : x = finRotate (∏ i, n i) y ↔
      ∀ i, finiteCRTCoordinates n hn x i =
        finRotate (n i) (finiteCRTCoordinates n hn y i) := by
    constructor
    · intro hh i
      subst x
      exact finiteCRTCoordinates_rotate n hn y i
    · intro hh
      apply (finiteCRTCoordinates_bijective n hn hc).1
      funext i
      rw [finiteCRTCoordinates_rotate]
      exact hh i
  by_cases hh : x = finRotate (∏ i, n i) y
  · rw [if_pos hh, if_pos (he.mp hh)]
  · rw [if_neg hh, if_neg (fun ht => hh (he.mpr ht))]

/-- The full congruence projector factors entrywise into the local
congruence projectors for all coprime factors of its modulus. -/
theorem congruenceProjector_finiteCRT (n d : ι → ℕ)
    (hn : ∀ i, 0 < n i) (hd : ∀ i, d i ∣ n i)
    (hc : Pairwise (fun i j => (d i).Coprime (d j)))
    (x y : Fin (∏ i, n i)) :
    congruenceProjector (∏ i, n i) (∏ i, d i) x y =
      ∏ i, congruenceProjector (n i) (d i)
        (finiteCRTCoordinates n hn x i) (finiteCRTCoordinates n hn y i) := by
  classical
  simp only [congruenceProjector_apply, finiteCRTCoordinates_apply,
    residueIndex_mod_divisor _ _ _ (hd _), Finset.prod_ite_zero,
    Finset.mem_univ, true_implies, Nat.cast_prod, Finset.prod_div_distrib]
  have he : x.val % (∏ i, d i) = y.val % (∏ i, d i) ↔
      ∀ i, x.val % d i = y.val % d i := by
    simpa only [Nat.ModEq, Finset.mem_univ, true_implies] using
      modEq_finset_prod Finset.univ d hc x.val y.val
  by_cases hh : x.val % (∏ i, d i) = y.val % (∏ i, d i)
  · rw [if_pos hh, if_pos (he.mp hh)]
  · rw [if_neg hh, if_neg (fun ht => hh (he.mpr ht))]

end FiniteCRT

/-! ## Specialization to the actual prime factors of a register -/

/-- The dimension of the local register indexed by a prime factor of N. -/
abbrev primeRegisterDim (N : ℕ) (p : N.primeFactors) : ℕ :=
  (p : ℕ)^N.factorization p

theorem primeRegisterDim_eq (N : ℕ) (p : N.primeFactors) :
    primeRegisterDim N p = (p : ℕ)^N.factorization p := rfl

theorem primeRegisterDim_pos (N : ℕ) (p : N.primeFactors) :
    0 < primeRegisterDim N p := by
  rw [primeRegisterDim_eq]
  exact pow_pos (Nat.prime_of_mem_primeFactors p.property).pos _

theorem primeRegisterDim_product (N : ℕ) (hN : 0 < N) :
    N = ∏ p : N.primeFactors, primeRegisterDim N p := by
  simpa only [primeRegisterDim_eq] using Nat.prod_primeFactors_coe_pow_factorization hN.ne'

theorem primeRegisterDim_pairwise (N : ℕ) :
    Pairwise (fun i j : N.primeFactors =>
      (primeRegisterDim N i).Coprime (primeRegisterDim N j)) := by
  simpa only [primeRegisterDim_eq, Function.onFun] using
    (Nat.pairwise_coprime_pow_primeFactors_factorization (n := N))

/-- The actual prime-factor register decomposition of a positive
cyclic register, including the empty tensor product when N=1. -/
noncomputable def primeCRTEquiv (N : ℕ) (hN : 0 < N) :
    Fin N ≃ ((p : N.primeFactors) → Fin (primeRegisterDim N p)) :=
  (finCongr (primeRegisterDim_product N hN)).trans
    (finiteCRTEquiv (primeRegisterDim N) (primeRegisterDim_pos N)
      (primeRegisterDim_pairwise N))

theorem primeCRTEquiv_apply (N : ℕ) (hN : 0 < N) (x : Fin N)
    (p : N.primeFactors) :
    primeCRTEquiv N hN x p =
      residueIndex (primeRegisterDim N p) (primeRegisterDim_pos N p) x.val := by
  unfold primeCRTEquiv
  rw [Equiv.trans_apply, finiteCRTEquiv_apply, finiteCRTCoordinates_apply]
  rfl

/-! ## Tensor products in finite physical coordinates -/

section TensorAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix of a finite tensor product in its actual product coordinate basis. -/
noncomputable def tensorMatrix (n : ι → ℕ) (A : (i : ι) → RegisterMatrix (n i)) :
    Matrix ((i : ι) → Fin (n i)) ((i : ι) → Fin (n i)) ℂ :=
  fun x y => ∏ i, A i (x i) (y i)

theorem tensorMatrix_apply (n : ι → ℕ) (A : (i : ι) → RegisterMatrix (n i))
    (x y : (i : ι) → Fin (n i)) :
    tensorMatrix n A x y = ∏ i, A i (x i) (y i) := by
  unfold tensorMatrix
  rfl

theorem tensorMatrix_mul (n : ι → ℕ)
    (A B : (i : ι) → RegisterMatrix (n i)) :
    tensorMatrix n A * tensorMatrix n B = tensorMatrix n (fun i => A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply, tensorMatrix_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => A i (x i) j * B i j (y i))).symm

theorem tensorMatrix_conjTranspose (n : ι → ℕ)
    (A : (i : ι) → RegisterMatrix (n i)) :
    (tensorMatrix n A).conjTranspose = tensorMatrix n (fun i => (A i).conjTranspose) := by
  ext x y
  simp [Matrix.conjTranspose_apply, tensorMatrix_apply, star_prod]

theorem tensorMatrix_one (n : ι → ℕ) :
    tensorMatrix n (fun i => (1 : RegisterMatrix (n i))) = 1 := by
  classical
  ext x y
  simp only [tensorMatrix_apply, Matrix.one_apply, Finset.prod_ite_zero,
    Finset.prod_const_one, Finset.mem_univ, true_implies]
  by_cases h : x = y
  · subst y
    simp
  · have hh : ¬ ∀ i, x i = y i := fun h' => h (funext h')
    rw [if_neg hh, if_neg h]

theorem tensorMatrix_eq_zero_of_factor (n : ι → ℕ)
    (A : (i : ι) → RegisterMatrix (n i)) (j : ι) (hj : A j = 0) :
    tensorMatrix n A = 0 := by
  ext x y
  rw [tensorMatrix_apply, Matrix.zero_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [hj, Matrix.zero_apply]

theorem tensorMatrix_trace (n : ι → ℕ) (A : (i : ι) → RegisterMatrix (n i)) :
    Matrix.trace (tensorMatrix n A) = ∏ i, Matrix.trace (A i) := by
  simp only [Matrix.trace, Matrix.diag_apply, tensorMatrix_apply]
  exact (Fintype.prod_sum (fun i j => A i j j)).symm

/-- Product kets and their physical inner products are genuine finite
coordinate tensors. -/
theorem tensorKet_pair (n : ι → ℕ)
    (u v : (i : ι) → Fin (n i) → ℂ) :
    (∑ x : ((i : ι) → Fin (n i)), star (∏ i, u i (x i)) * ∏ i, v i (x i)) =
      ∏ i, ketPair (n i) (u i) (v i) := by
  simp only [star_prod, ← Finset.prod_mul_distrib, ketPair_apply]
  exact (Fintype.prod_sum (fun i j => star (u i j) * v i j)).symm

theorem tensorMatrix_mulVec_product (n : ι → ℕ)
    (A : (i : ι) → RegisterMatrix (n i)) (v : (i : ι) → Fin (n i) → ℂ)
    (x : (i : ι) → Fin (n i)) :
    (tensorMatrix n A *ᵥ (fun y => ∏ i, v i (y i))) x =
      ∏ i, (A i *ᵥ v i) (x i) := by
  simp only [Matrix.mulVec, dotProduct, tensorMatrix_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => A i (x i) j * v i j)).symm

end TensorAlgebra

/-! ## Global period sectors in the physical residue register -/

/-- Bounded local period exponents in the actual prime-factor registers. -/
abbrev SectorLabels (N : ℕ) :=
  (p : N.primeFactors) → Fin (N.factorization p+1)

/-- The arithmetic period corresponding to a tuple of sector labels. -/
def sectorPeriod (N : ℕ) (k : SectorLabels N) : ℕ :=
  ∏ p : N.primeFactors, (p : ℕ)^(k p).val

theorem sectorPeriod_eq (N : ℕ) (k : SectorLabels N) :
    sectorPeriod N k = ∏ p : N.primeFactors, (p : ℕ)^(k p).val := by
  unfold sectorPeriod
  rfl

theorem sectorPeriod_pos (N : ℕ) (k : SectorLabels N) : 0 < sectorPeriod N k := by
  rw [sectorPeriod_eq]
  exact finiteRegisterDimension_pos _ (fun p =>
    pow_pos (Nat.prime_of_mem_primeFactors p.property).pos _)

theorem sectorPeriod_dvd (N : ℕ) (hN : 0 < N) (k : SectorLabels N) :
    sectorPeriod N k ∣ N := by
  calc
    sectorPeriod N k ∣ ∏ p : N.primeFactors, primeRegisterDim N p := by
      rw [sectorPeriod_eq]
      apply Finset.prod_dvd_prod_of_dvd
      intro p _
      exact Nat.pow_dvd_pow _ (by have := (k p).isLt; omega)
    _ ∣ N := dvd_of_eq (primeRegisterDim_product N hN).symm

/-- Tensor of all exact local sectors, transported into the original
physical residue register by the actual CRT permutation. -/
noncomputable def globalSector (N : ℕ) (hN : 0 < N) (k : SectorLabels N) :
    RegisterMatrix N :=
  (tensorMatrix (primeRegisterDim N)
    (fun p => primeSector (p : ℕ) (N.factorization p) (k p).val)).submatrix
      (primeCRTEquiv N hN) (primeCRTEquiv N hN)

theorem globalSector_apply (N : ℕ) (hN : 0 < N) (k : SectorLabels N)
    (x y : Fin N) :
    globalSector N hN k x y =
      ∏ p : N.primeFactors, primeSector (p : ℕ) (N.factorization p) (k p).val
        (primeCRTEquiv N hN x p) (primeCRTEquiv N hN y p) := by
  unfold globalSector
  rw [Matrix.submatrix_apply, tensorMatrix_apply]

theorem globalSector_selfAdjoint (N : ℕ) (hN : 0 < N) (k : SectorLabels N) :
    (globalSector N hN k).conjTranspose = globalSector N hN k := by
  ext x y
  rw [Matrix.conjTranspose_apply, globalSector_apply, globalSector_apply, star_prod]
  apply Finset.prod_congr rfl
  intro p _
  have hh := congrArg (fun A : RegisterMatrix (primeRegisterDim N p) =>
    A (primeCRTEquiv N hN x p) (primeCRTEquiv N hN y p))
    (primeSector_selfAdjoint (p : ℕ) (N.factorization p) (k p).val)
  simpa only [Matrix.conjTranspose_apply] using hh

theorem globalSector_idempotent (N : ℕ) (hN : 0 < N) (k : SectorLabels N) :
    globalSector N hN k * globalSector N hN k = globalSector N hN k := by
  unfold globalSector
  rw [Matrix.submatrix_mul_equiv, tensorMatrix_mul (primeRegisterDim N)]
  have he : (fun p : N.primeFactors =>
      primeSector (p : ℕ) (N.factorization p) (k p).val *
        primeSector (p : ℕ) (N.factorization p) (k p).val) =
      (fun p : N.primeFactors => primeSector (p : ℕ) (N.factorization p) (k p).val) := by
    funext p
    exact primeSector_idempotent _ _ _ (Nat.prime_of_mem_primeFactors p.property).pos
      (by have := (k p).isLt; omega)
  rw [he]

theorem globalSector_mul_of_ne (N : ℕ) (hN : 0 < N)
    (j k : SectorLabels N) (hne : j ≠ k) :
    globalSector N hN j * globalSector N hN k = 0 := by
  classical
  have he : ∃ p, j p ≠ k p := by
    by_contra! hh
    exact hne (funext hh)
  obtain ⟨p,hp⟩ := he
  have hv : (j p).val ≠ (k p).val := fun h => hp (Fin.ext h)
  have hz : primeSector (p : ℕ) (N.factorization p) (j p).val *
      primeSector (p : ℕ) (N.factorization p) (k p).val = 0 :=
    primeSector_mul_of_ne _ _ _ _ (Nat.prime_of_mem_primeFactors p.property).pos
      (by have := (j p).isLt; omega) (by have := (k p).isLt; omega) hv
  unfold globalSector
  rw [Matrix.submatrix_mul_equiv, tensorMatrix_mul (primeRegisterDim N)]
  rw [tensorMatrix_eq_zero_of_factor (primeRegisterDim N) _ p hz] <;> rfl

theorem primeSector_sum_fin (p h : ℕ) (hp : 0 < p) :
    (∑ k : Fin (h+1), primeSector p h k.val) = 1 := by
  rw [Fin.sum_univ_eq_sum_range]
  exact primeSector_resolution p h hp

/-- The mutually orthogonal global period sectors resolve the physical
identity. This uses all bounded exponent tuples, not just the cutoff. -/
theorem globalSector_resolution (N : ℕ) (hN : 0 < N) :
    (∑ k : SectorLabels N, globalSector N hN k) = 1 := by
  classical
  ext x y
  simp only [Matrix.sum_apply, globalSector_apply]
  have hh (p : N.primeFactors) :
      (∑ k : Fin (N.factorization p+1), primeSector (p : ℕ) (N.factorization p) k.val
        (primeCRTEquiv N hN x p) (primeCRTEquiv N hN y p)) =
        (1 : RegisterMatrix (primeRegisterDim N p))
          (primeCRTEquiv N hN x p) (primeCRTEquiv N hN y p) := by
    have hh := congrArg (fun A : RegisterMatrix (primeRegisterDim N p) =>
      A (primeCRTEquiv N hN x p) (primeCRTEquiv N hN y p))
      (primeSector_sum_fin (p : ℕ) (N.factorization p)
        (Nat.prime_of_mem_primeFactors p.property).pos)
    simpa only [Matrix.sum_apply] using hh
  calc
    _ = ∏ p : N.primeFactors, ∑ k : Fin (N.factorization p+1),
        primeSector (p : ℕ) (N.factorization p) k.val
          (primeCRTEquiv N hN x p) (primeCRTEquiv N hN y p) := by
      exact (Fintype.prod_sum (fun (p : N.primeFactors)
        (k : Fin (N.factorization p+1)) =>
          primeSector (p : ℕ) (N.factorization p) k.val
            (primeCRTEquiv N hN x p) (primeCRTEquiv N hN y p))).symm
    _ = ∏ p : N.primeFactors, (1 : RegisterMatrix (primeRegisterDim N p))
        (primeCRTEquiv N hN x p) (primeCRTEquiv N hN y p) := by
      apply Finset.prod_congr rfl
      intro p _
      exact hh p
    _ = (1 : Matrix ((p : N.primeFactors) → Fin (primeRegisterDim N p))
        ((p : N.primeFactors) → Fin (primeRegisterDim N p)) ℂ)
        (primeCRTEquiv N hN x) (primeCRTEquiv N hN y) := by
      have h := congrArg (fun A : Matrix
        ((p : N.primeFactors) → Fin (primeRegisterDim N p))
        ((p : N.primeFactors) → Fin (primeRegisterDim N p)) ℂ =>
          A (primeCRTEquiv N hN x) (primeCRTEquiv N hN y))
        (tensorMatrix_one (primeRegisterDim N))
      simpa only [tensorMatrix_apply] using h
    _ = (1 : RegisterMatrix N) x y := by
      simp only [Matrix.one_apply]
      by_cases he : x = y
      · simp [he]
      · have he' : primeCRTEquiv N hN x ≠ primeCRTEquiv N hN y :=
          fun h => he ((primeCRTEquiv N hN).injective h)
        simp [he, he']

theorem globalSector_trace (N : ℕ) (hN : 0 < N) (k : SectorLabels N) :
    Matrix.trace (globalSector N hN k) =
      ∏ p : N.primeFactors, (Nat.totient ((p : ℕ)^(k p).val) : ℂ) := by
  classical
  unfold Matrix.trace
  simp only [Matrix.diag_apply, globalSector_apply]
  calc
    _ = ∑ z : ((p : N.primeFactors) → Fin (primeRegisterDim N p)),
          ∏ p : N.primeFactors, primeSector (p : ℕ) (N.factorization p) (k p).val
            (z p) (z p) := by
      exact Fintype.sum_equiv (primeCRTEquiv N hN) _ _ (fun _ => rfl)
    _ = ∏ p : N.primeFactors, ∑ z : Fin (primeRegisterDim N p),
          primeSector (p : ℕ) (N.factorization p) (k p).val z z := by
      exact (Fintype.prod_sum (fun (p : N.primeFactors)
        (z : Fin (primeRegisterDim N p)) =>
          primeSector (p : ℕ) (N.factorization p) (k p).val z z)).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p _
      simpa only [Matrix.trace, Matrix.diag_apply] using
        (primeSector_trace (p : ℕ) (N.factorization p) (k p).val
          (Nat.prime_of_mem_primeFactors p.property))

theorem globalSector_diagonal (N : ℕ) (hN : 0 < N)
    (k : SectorLabels N) (x : Fin N) :
    globalSector N hN k x x =
      (∏ p : N.primeFactors, (Nat.totient ((p : ℕ)^(k p).val) : ℂ))/(N : ℂ) := by
  rw [globalSector_apply]
  simp_rw [primeSector_diagonal _ _ _ (Nat.prime_of_mem_primeFactors (Subtype.property _))]
  rw [Finset.prod_div_distrib]
  congr 1
  have hh := primeRegisterDim_product N hN
  exact_mod_cast (by simpa only [primeRegisterDim_eq] using hh.symm :
    (∏ p : N.primeFactors, (p : ℕ)^N.factorization p) = N)

theorem globalSector_projectedBasis_normSq (N : ℕ) (hN : 0 < N)
    (k : SectorLabels N) (x : Fin N) :
    ketPair N (globalSector N hN k *ᵥ Pi.single x 1)
      (globalSector N hN k *ᵥ Pi.single x 1) =
      (∏ p : N.primeFactors, (Nat.totient ((p : ℕ)^(k p).val) : ℂ))/(N : ℂ) := by
  rw [ketPair_apply, projectedBasis_normSq _ _ _ (globalSector_selfAdjoint N hN k)
    (globalSector_idempotent N hN k), globalSector_diagonal]

/-! ## Arithmetic identification of the global period labels -/

/-- The exponent at a prime of the physical register is exactly the
corresponding sector label, including exponent zero. -/
theorem sectorPeriod_factorization (N : ℕ) (k : SectorLabels N)
    (p : N.primeFactors) :
    (sectorPeriod N k).factorization p = (k p).val := by
  classical
  rw [sectorPeriod_eq]
  rw [Nat.factorization_prod_apply (fun q _ =>
    (pow_pos (Nat.prime_of_mem_primeFactors q.property).pos _).ne')]
  rw [Finset.sum_eq_single p]
  · exact Nat.factorization_pow_self (Nat.prime_of_mem_primeFactors p.property)
  · intro q _ hqp
    have hne : (q : ℕ) ≠ (p : ℕ) := fun h => hqp (Subtype.ext h)
    rw [(Nat.prime_of_mem_primeFactors q.property).factorization_pow]
    simp [Finsupp.single_apply, hne]
  · simp

theorem sectorPeriod_injective (N : ℕ) : Function.Injective (sectorPeriod N) := by
  intro j k h
  funext p
  apply Fin.ext
  calc
    (j p).val = (sectorPeriod N j).factorization p :=
      (sectorPeriod_factorization N j p).symm
    _ = (sectorPeriod N k).factorization p := congrArg (fun d : ℕ => d.factorization p) h
    _ = (k p).val := sectorPeriod_factorization N k p

theorem sectorPeriod_exists_of_dvd (N : ℕ) (hN : 0 < N) (d : ℕ)
    (hd : d ∣ N) : ∃ k : SectorLabels N, sectorPeriod N k = d := by
  classical
  have hd0 : d ≠ 0 := by
    intro hz
    subst d
    exact hN.ne' (by simpa using hd)
  have hle := (Nat.factorization_le_iff_dvd hd0 hN.ne').mpr hd
  let k : SectorLabels N := fun p => ⟨d.factorization p,
    Nat.lt_succ_of_le (hle p)⟩
  refine ⟨k, Nat.eq_of_factorization_eq (sectorPeriod_pos N k).ne' hd0 ?_⟩
  intro p
  by_cases hp : p ∈ N.primeFactors
  · have hh := sectorPeriod_factorization N k ⟨p, hp⟩
    exact hh
  · have hz : N.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hp)
    have hle' := (Nat.factorization_le_iff_dvd (sectorPeriod_pos N k).ne'
      hN.ne').mpr (sectorPeriod_dvd N hN k)
    have h₁ := hle' p
    have h₂ := hle p
    omega

/-- Bounded local sector labels correspond to exactly the positive
divisors of the physical dimension (also for the empty register family). -/
noncomputable def sectorPeriodEquiv (N : ℕ) (hN : 0 < N) :
    SectorLabels N ≃ N.divisors :=
  Equiv.ofBijective
    (fun k => ⟨sectorPeriod N k, Nat.mem_divisors.mpr
      ⟨sectorPeriod_dvd N hN k, hN.ne'⟩⟩)
    (by
      constructor
      · intro j k h
        exact sectorPeriod_injective N (congrArg Subtype.val h)
      · intro d
        obtain ⟨k, hk⟩ := sectorPeriod_exists_of_dvd N hN d
          (Nat.mem_divisors.mp d.property).1
        exact ⟨k, Subtype.ext hk⟩)

theorem sectorPeriodEquiv_apply (N : ℕ) (hN : 0 < N) (k : SectorLabels N) :
    (sectorPeriodEquiv N hN k : ℕ) = sectorPeriod N k := by
  unfold sectorPeriodEquiv
  rfl

/-- Distinct local period factors are coprime, regardless of the labels. -/
theorem sectorPeriod_factors_pairwise (N : ℕ) (k : SectorLabels N) :
    Pairwise (fun p q : N.primeFactors =>
      ((p : ℕ)^(k p).val).Coprime ((q : ℕ)^(k q).val)) := by
  intro p q hpq
  refine Nat.Coprime.pow _ _ ?_
  exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.property)
    (Nat.prime_of_mem_primeFactors q.property)).mpr (Subtype.coe_ne_coe.mpr hpq)

theorem sectorPeriod_totient (N : ℕ) (k : SectorLabels N) :
    Nat.totient (sectorPeriod N k) =
      ∏ p : N.primeFactors, Nat.totient ((p : ℕ)^(k p).val) := by
  classical
  have hh (s : Finset N.primeFactors) :
      Nat.totient (∏ p ∈ s, (p : ℕ)^(k p).val) =
        ∏ p ∈ s, Nat.totient ((p : ℕ)^(k p).val) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      have hc : ((p : ℕ)^(k p).val).Coprime (∏ q ∈ s, (q : ℕ)^(k q).val) :=
        Nat.coprime_prod_right_iff.mpr (fun q hq =>
          sectorPeriod_factors_pairwise N k (fun h => hp (h ▸ hq)))
      simp only [Finset.prod_insert hp, Nat.totient_mul hc, ih]
  rw [sectorPeriod_eq]
  exact hh Finset.univ

theorem globalSector_trace_period (N : ℕ) (hN : 0 < N) (k : SectorLabels N) :
    Matrix.trace (globalSector N hN k) = (Nat.totient (sectorPeriod N k) : ℂ) := by
  rw [globalSector_trace]
  exact_mod_cast (sectorPeriod_totient N k).symm

theorem globalSector_projectedBasis_normSq_period (N : ℕ) (hN : 0 < N)
    (k : SectorLabels N) (x : Fin N) :
    ketPair N (globalSector N hN k *ᵥ Pi.single x 1)
      (globalSector N hN k *ᵥ Pi.single x 1) =
      (Nat.totient (sectorPeriod N k) : ℂ)/(N : ℂ) := by
  rw [globalSector_projectedBasis_normSq]
  have h : (∏ p : N.primeFactors, (Nat.totient ((p : ℕ)^(k p).val) : ℂ)) =
      (Nat.totient (sectorPeriod N k) : ℂ) := by
    exact_mod_cast (sectorPeriod_totient N k).symm
  rw [h]

/-! ## Exact spectral meaning of the physical global sectors -/

theorem sectorPeriod_dvd_iff_labels (N : ℕ) (j k : SectorLabels N) :
    sectorPeriod N j ∣ sectorPeriod N k ↔ ∀ p, (j p).val ≤ (k p).val := by
  constructor
  · intro h p
    have hh := (Nat.factorization_le_iff_dvd (sectorPeriod_pos N j).ne'
      (sectorPeriod_pos N k).ne').mpr h
    have hp := hh (p : ℕ)
    rw [sectorPeriod_factorization N j p, sectorPeriod_factorization N k p] at hp
    exact hp
  · intro h
    rw [sectorPeriod_eq, sectorPeriod_eq]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => Nat.pow_dvd_pow _ (h p))

/-- The physical averaging projector at the arithmetic period factors
in the actual prime CRT coordinates. -/
theorem congruenceProjector_sectorPeriod_tensor (N : ℕ) (hN : 0 < N)
    (k : SectorLabels N) :
    congruenceProjector N (sectorPeriod N k) =
      (tensorMatrix (primeRegisterDim N)
        (fun p => congruenceProjector (primeRegisterDim N p) ((p : ℕ)^(k p).val))).submatrix
          (primeCRTEquiv N hN) (primeCRTEquiv N hN) := by
  classical
  have hd (p : N.primeFactors) : (p : ℕ)^(k p).val ∣ primeRegisterDim N p :=
    Nat.pow_dvd_pow _ (by have := (k p).isLt; omega)
  have hdim : (∏ p : N.primeFactors, (primeRegisterDim N p : ℂ)) = (N : ℂ) := by
    exact_mod_cast (primeRegisterDim_product N hN).symm
  ext x y
  rw [Matrix.submatrix_apply, tensorMatrix_apply, sectorPeriod_eq]
  simp only [congruenceProjector_apply, primeCRTEquiv_apply,
    residueIndex_mod_divisor _ _ _ (hd _), Finset.prod_ite_zero,
    Finset.mem_univ, true_implies, Nat.cast_prod, Finset.prod_div_distrib]
  rw [hdim]
  have he : x.val % (∏ p : N.primeFactors, (p : ℕ)^(k p).val) =
      y.val % (∏ p : N.primeFactors, (p : ℕ)^(k p).val) ↔
      ∀ p : N.primeFactors, x.val % (p : ℕ)^(k p).val =
        y.val % (p : ℕ)^(k p).val := by
    simpa only [Nat.ModEq, Finset.mem_univ, true_implies] using
      modEq_finset_prod Finset.univ (fun p : N.primeFactors => (p : ℕ)^(k p).val)
        (sectorPeriod_factors_pairwise N k) x.val y.val
  by_cases hh : x.val % (∏ p : N.primeFactors, (p : ℕ)^(k p).val) =
      y.val % (∏ p : N.primeFactors, (p : ℕ)^(k p).val)
  · rw [if_pos hh, if_pos (he.mp hh)]
  · rw [if_neg hh, if_neg (fun ht => hh (he.mpr ht))]

theorem primeSector_mul_congruence_of_le (p h j k : ℕ)
    (hp : 0 < p) (hjk : j ≤ k) (hkh : k ≤ h) :
    primeSector p h j * congruenceProjector (p^h) (p^k) = primeSector p h j := by
  cases j with
  | zero =>
    rw [primeSector_zero]
    exact congruenceProjector_mul_of_dvd _ _ _ (pow_pos hp _) (by decide)
      (pow_pos hp _) (one_dvd _) (Nat.pow_dvd_pow p hkh)
  | succ j =>
    rw [primeSector_succ, sub_mul,
      congruenceProjector_mul_of_dvd _ _ _ (pow_pos hp _) (pow_pos hp _)
        (pow_pos hp _) (Nat.pow_dvd_pow p hjk) (Nat.pow_dvd_pow p hkh),
      congruenceProjector_mul_of_dvd _ _ _ (pow_pos hp _) (pow_pos hp _)
        (pow_pos hp _) (Nat.pow_dvd_pow p (by omega)) (Nat.pow_dvd_pow p hkh)]

theorem primeSector_mul_congruence_of_lt (p h j k : ℕ)
    (hp : 0 < p) (hkj : k < j) (hjh : j ≤ h) :
    primeSector p h j * congruenceProjector (p^h) (p^k) = 0 := by
  cases j with
  | zero => omega
  | succ j => exact primeSector_mul_coarse p h j k hp hjh (by omega)

/-- A global sector is contained in the averaging projector exactly
when its arithmetic period divides the averaging modulus. -/
theorem globalSector_mul_congruence_of_dvd (N : ℕ) (hN : 0 < N)
    (j k : SectorLabels N) (h : sectorPeriod N j ∣ sectorPeriod N k) :
    globalSector N hN j * congruenceProjector N (sectorPeriod N k) =
      globalSector N hN j := by
  have hh := (sectorPeriod_dvd_iff_labels N j k).mp h
  rw [congruenceProjector_sectorPeriod_tensor N hN k]
  unfold globalSector
  rw [Matrix.submatrix_mul_equiv, tensorMatrix_mul (primeRegisterDim N)]
  have he : (fun p : N.primeFactors =>
      primeSector (p : ℕ) (N.factorization p) (j p).val *
        congruenceProjector (primeRegisterDim N p) ((p : ℕ)^(k p).val)) =
      (fun p : N.primeFactors => primeSector (p : ℕ) (N.factorization p) (j p).val) := by
    funext p
    exact primeSector_mul_congruence_of_le _ _ _ _
      (Nat.prime_of_mem_primeFactors p.property).pos (hh p)
      (by have := (k p).isLt; omega)
  rw [he]

theorem globalSector_mul_congruence_of_not_dvd (N : ℕ) (hN : 0 < N)
    (j k : SectorLabels N) (h : ¬ sectorPeriod N j ∣ sectorPeriod N k) :
    globalSector N hN j * congruenceProjector N (sectorPeriod N k) = 0 := by
  classical
  have hn : ¬ ∀ p, (j p).val ≤ (k p).val :=
    fun hh => h ((sectorPeriod_dvd_iff_labels N j k).mpr hh)
  push_neg at hn
  obtain ⟨p, hp⟩ := hn
  have hz : primeSector (p : ℕ) (N.factorization p) (j p).val *
      congruenceProjector (primeRegisterDim N p) ((p : ℕ)^(k p).val) = 0 :=
    primeSector_mul_congruence_of_lt _ _ _ _
      (Nat.prime_of_mem_primeFactors p.property).pos hp
      (by have := (j p).isLt; omega)
  rw [congruenceProjector_sectorPeriod_tensor N hN k]
  unfold globalSector
  rw [Matrix.submatrix_mul_equiv, tensorMatrix_mul (primeRegisterDim N)]
  rw [tensorMatrix_eq_zero_of_factor (primeRegisterDim N) _ p hz] <;> rfl

/-- All global sector components of an eigenvector vanish except the
one whose arithmetic period is the exact multiplicative eigenvalue order. -/
theorem globalSector_mulVec_of_order (N : ℕ) (hN : 0 < N)
    (k : SectorLabels N) (v : Fin N → ℂ) (lam : ℂ)
    (hv : cyclicTranslation N *ᵥ v = lam • v) :
    globalSector N hN k *ᵥ v =
      if orderOf lam = sectorPeriod N k then v else 0 := by
  classical
  by_cases hv0 : v = 0
  · subst v
    simp
  obtain ⟨l, hl⟩ := sectorPeriod_exists_of_dvd N hN (orderOf lam)
    (cyclicTranslation_eigen_order_dvd N hN v lam hv0 hv)
  have hfix : congruenceProjector N (sectorPeriod N l) *ᵥ v = v := by
    rw [congruenceProjector_mulVec_of_eigen N _ hN (sectorPeriod_pos N l)
      (sectorPeriod_dvd N hN l) v lam hv]
    have hh : lam^(sectorPeriod N l) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (by rw [hl])
    rw [if_pos hh]
  have hzero (j : SectorLabels N) (hj : j ≠ l) :
      globalSector N hN j *ᵥ v = 0 := by
    by_cases hd : sectorPeriod N j ∣ sectorPeriod N l
    · have hnd : ¬ orderOf lam ∣ sectorPeriod N j := by
        intro he
        rw [← hl] at he
        apply hj
        apply sectorPeriod_injective N
        exact le_antisymm (Nat.le_of_dvd (sectorPeriod_pos N l) hd)
          (Nat.le_of_dvd (sectorPeriod_pos N j) he)
      have hz : congruenceProjector N (sectorPeriod N j) *ᵥ v = 0 := by
        rw [congruenceProjector_mulVec_of_eigen N _ hN (sectorPeriod_pos N j)
          (sectorPeriod_dvd N hN j) v lam hv,
          if_neg (fun hh => hnd (orderOf_dvd_iff_pow_eq_one.mpr hh))]
      calc
        _ = (globalSector N hN j * congruenceProjector N (sectorPeriod N j)) *ᵥ v := by
          rw [globalSector_mul_congruence_of_dvd N hN j j (dvd_refl _)]
        _ = 0 := by rw [← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
    · calc
        _ = globalSector N hN j *ᵥ
            (congruenceProjector N (sectorPeriod N l) *ᵥ v) := by rw [hfix]
        _ = 0 := by
          rw [Matrix.mulVec_mulVec, globalSector_mul_congruence_of_not_dvd N hN j l hd,
            Matrix.zero_mulVec]
  by_cases hk : k = l
  · subst k
    rw [if_pos hl.symm]
    have hsum : (∑ j : SectorLabels N, globalSector N hN j *ᵥ v) = v := by
      calc
        _ = (∑ j : SectorLabels N, globalSector N hN j) *ᵥ v := by
          funext x
          simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply,
            Finset.sum_mul]
          exact Finset.sum_comm
        _ = v := by rw [globalSector_resolution, Matrix.one_mulVec]
    have hs : (∑ j : SectorLabels N, globalSector N hN j *ᵥ v) =
        globalSector N hN l *ᵥ v := by
      apply Finset.sum_eq_single l
      · intro j _ hj
        exact hzero j hj
      · simp
    exact hs.symm.trans hsum
  · rw [if_neg (fun he => hk (sectorPeriod_injective N (he.symm.trans hl.symm)))]
    exact hzero k hk

/-- The projection indexed by a divisor of N is the genuine exact-order
spectral projection, as certified by its action and spectral spanning. -/
noncomputable def exactPeriodProjector (N : ℕ) (hN : 0 < N) (d : N.divisors) :
    RegisterMatrix N :=
  globalSector N hN ((sectorPeriodEquiv N hN).symm d)

theorem exactPeriodProjector_mulVec_of_order (N : ℕ) (hN : 0 < N)
    (d : N.divisors) (v : Fin N → ℂ) (lam : ℂ)
    (hv : cyclicTranslation N *ᵥ v = lam • v) :
    exactPeriodProjector N hN d *ᵥ v =
      if orderOf lam = (d : ℕ) then v else 0 := by
  unfold exactPeriodProjector
  rw [globalSector_mulVec_of_order N hN _ v lam hv]
  have hh := sectorPeriodEquiv_apply N hN ((sectorPeriodEquiv N hN).symm d)
  rw [Equiv.apply_symm_apply] at hh
  rw [← hh]

/-! ## The minimal physical cutoff register -/

/-- The least common multiple of the positive denominators through B.
In particular the empty cutoff has dimension one. -/
def cutoffDimension (B : ℕ) : ℕ :=
  (Finset.Icc 1 B).lcm id

theorem cutoffDimension_pos (B : ℕ) : 0 < cutoffDimension B := by
  apply Nat.pos_of_ne_zero
  unfold cutoffDimension
  apply Finset.lcm_ne_zero_iff.mpr
  intro d hd
  change d ≠ 0
  have h := (Finset.mem_Icc.mp hd).1
  omega

theorem dvd_cutoffDimension (B d : ℕ) (hd : 0 < d) (hdB : d ≤ B) :
    d ∣ cutoffDimension B := by
  unfold cutoffDimension
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hd, hdB⟩)

theorem cutoffDimension_dvd_iff (B M : ℕ) :
    cutoffDimension B ∣ M ↔ ∀ d ∈ Finset.Icc 1 B, d ∣ M := by
  unfold cutoffDimension
  exact Finset.lcm_dvd_iff

/-- A finite lcm of positive numbers cannot increase any prime exponent
beyond a common bound for all its factors. -/
theorem finiteLCM_factorization_le (s : Finset ℕ) (p e : ℕ)
    (hs : ∀ a ∈ s, a ≠ 0) (he : ∀ a ∈ s, a.factorization p ≤ e) :
    (s.lcm id).factorization p ≤ e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 := hs a (Finset.mem_insert_self _ _)
    have hs0 : ∀ b ∈ s, b ≠ 0 := fun b hb => hs b (Finset.mem_insert_of_mem hb)
    have hL0 : s.lcm id ≠ 0 := Finset.lcm_ne_zero_iff.mpr hs0
    have h₁ := he a (Finset.mem_insert_self _ _)
    have h₂ := ih hs0 (fun b hb => he b (Finset.mem_insert_of_mem hb))
    rw [Finset.lcm_insert]
    change (Nat.lcm a (s.lcm id)).factorization p ≤ e
    rw [Nat.factorization_lcm ha0 hL0]
    change max (a.factorization p) ((s.lcm id).factorization p) ≤ e
    exact max_le h₁ h₂

/-- The actual prime-register exponent is the integer floor logarithm
of the cutoff, not an independently assigned dimension. -/
theorem cutoffDimension_factorization (B p : ℕ) (hB : 0 < B) (hp : p.Prime) :
    (cutoffDimension B).factorization p = Nat.log p B := by
  apply le_antisymm
  · unfold cutoffDimension
    apply finiteLCM_factorization_le
    · intro a ha
      have h := (Finset.mem_Icc.mp ha).1
      omega
    · intro a ha
      have ha0 : a ≠ 0 := by
        have h := (Finset.mem_Icc.mp ha).1
        omega
      apply (Nat.le_log_iff_pow_le hp.one_lt hB.ne').mpr
      exact (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0)
        ((hp.pow_dvd_iff_le_factorization ha0).mpr le_rfl)).trans
          (Finset.mem_Icc.mp ha).2
  · apply (hp.pow_dvd_iff_le_factorization (cutoffDimension_pos B).ne').mp
    exact dvd_cutoffDimension B _ (pow_pos hp.pos _)
      (Nat.pow_log_le_self p hB.ne')

theorem mem_cutoffDimension_primeFactors (B p : ℕ) (hB : 0 < B) :
    p ∈ (cutoffDimension B).primeFactors ↔ p.Prime ∧ p ≤ B := by
  constructor
  · intro hm
    have hp := Nat.prime_of_mem_primeFactors hm
    have hd := Nat.dvd_of_mem_primeFactors hm
    have he := (hp.dvd_iff_one_le_factorization (cutoffDimension_pos B).ne').mp hd
    rw [cutoffDimension_factorization B p hB hp] at he
    have hh := (Nat.le_log_iff_pow_le hp.one_lt hB.ne').mp he
    exact ⟨hp, by simpa using hh⟩
  · rintro ⟨hp, hpB⟩
    exact hp.mem_primeFactors (dvd_cutoffDimension B p hp.pos hpB)
      (cutoffDimension_pos B).ne'

/-- The physical local dimension at a prime of the cutoff register. -/
theorem cutoffPrimeRegisterDim (B : ℕ) (hB : 0 < B)
    (p : (cutoffDimension B).primeFactors) :
    primeRegisterDim (cutoffDimension B) p = (p : ℕ)^Nat.log p B := by
  rw [primeRegisterDim_eq, cutoffDimension_factorization B p hB
    (Nat.prime_of_mem_primeFactors p.property)]

/-- Precisely those physical sector labels with period at most B are
retained by the spectral cutoff. -/
noncomputable def cutoffSectorLabels (B : ℕ) :
    Finset (SectorLabels (cutoffDimension B)) := by
  classical
  exact Finset.univ.filter (fun k => sectorPeriod (cutoffDimension B) k ≤ B)

theorem mem_cutoffSectorLabels (B : ℕ) (k : SectorLabels (cutoffDimension B)) :
    k ∈ cutoffSectorLabels B ↔ sectorPeriod (cutoffDimension B) k ≤ B := by
  classical
  unfold cutoffSectorLabels
  simp

/-- The selected physical labels enumerate exactly the positive
integers up to B, not all divisors of the much larger register. -/
noncomputable def cutoffSectorEquiv (B : ℕ) :
    cutoffSectorLabels B ≃ Finset.Icc 1 B :=
  Equiv.ofBijective
    (fun k : cutoffSectorLabels B => ⟨sectorPeriod (cutoffDimension B) k.val,
      Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (sectorPeriod_pos (cutoffDimension B) k.val),
        (mem_cutoffSectorLabels B k.val).mp k.property⟩⟩)
    (by
      constructor
      · intro j k h
        apply Subtype.ext
        exact sectorPeriod_injective _ (congrArg Subtype.val h)
      · intro d
        have hd := Finset.mem_Icc.mp d.property
        obtain ⟨k, hk⟩ := sectorPeriod_exists_of_dvd (cutoffDimension B)
          (cutoffDimension_pos B) d (dvd_cutoffDimension B d hd.1 hd.2)
        refine ⟨⟨k, (mem_cutoffSectorLabels B k).mpr (hk.trans_le hd.2)⟩, ?_⟩
        exact Subtype.ext hk)

theorem cutoffSectorEquiv_apply (B : ℕ) (k : cutoffSectorLabels B) :
    (cutoffSectorEquiv B k : ℕ) = sectorPeriod (cutoffDimension B) k := by
  unfold cutoffSectorEquiv
  rfl

theorem cutoffSector_sum_totient (B : ℕ) :
    (∑ k ∈ cutoffSectorLabels B, Nat.totient (sectorPeriod (cutoffDimension B) k)) =
      ∑ d ∈ Finset.Icc 1 B, Nat.totient d := by
  classical
  calc
    _ = ∑ k : cutoffSectorLabels B, Nat.totient (sectorPeriod (cutoffDimension B) k) :=
      (Finset.sum_coe_sort (cutoffSectorLabels B)
        (fun k => Nat.totient (sectorPeriod (cutoffDimension B) k))).symm
    _ = ∑ d : Finset.Icc 1 B, Nat.totient (d : ℕ) := by
      exact Fintype.sum_equiv (cutoffSectorEquiv B) _ _
        (fun k => congrArg Nat.totient (cutoffSectorEquiv_apply B k).symm)
    _ = _ := Finset.sum_coe_sort (Finset.Icc 1 B) Nat.totient

/-! ## Physical spectral cutoff and normalized global state -/

/-- The total arithmetic multiplicity retained by the cutoff. -/
@[expose] def cutoffTotientWeight (B : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc 1 B, Nat.totient d

/-- Export the finite arithmetic expression of the retained spectral weight
without requiring clients to unfold the register module's definition. -/
theorem cutoffTotientWeight_eq_sum (B : ℕ) :
    cutoffTotientWeight B = ∑ d ∈ Finset.Icc 1 B, Nat.totient d := rfl

theorem cutoffTotientWeight_pos (B : ℕ) (hB : 0 < B) :
    0 < cutoffTotientWeight B := by
  have hm : 1 ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr ⟨le_rfl, hB⟩
  have hh : Nat.totient 1 ≤ ∑ d ∈ Finset.Icc 1 B, Nat.totient d :=
    Finset.single_le_sum (fun d _ => Nat.zero_le (Nat.totient d)) hm
  have h₁ : 1 ≤ cutoffTotientWeight B := by simpa [cutoffTotientWeight] using hh
  omega

/-- The actual spectral projector, retaining only eigenvalues whose
multiplicative order is at most B. No state amplitudes are prescribed. -/
noncomputable def cutoffProjector (B : ℕ) : RegisterMatrix (cutoffDimension B) :=
  ∑ k ∈ cutoffSectorLabels B, globalSector (cutoffDimension B) (cutoffDimension_pos B) k

theorem cutoffProjector_selfAdjoint (B : ℕ) :
    (cutoffProjector B).conjTranspose = cutoffProjector B := by
  classical
  unfold cutoffProjector
  ext x y
  simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, star_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hh := congrArg (fun A : RegisterMatrix (cutoffDimension B) => A x y)
    (globalSector_selfAdjoint (cutoffDimension B) (cutoffDimension_pos B) k)
  simpa only [Matrix.conjTranspose_apply] using hh

theorem cutoffProjector_idempotent (B : ℕ) :
    cutoffProjector B * cutoffProjector B = cutoffProjector B := by
  classical
  unfold cutoffProjector
  rw [Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Matrix.mul_sum]
  calc
    _ = globalSector (cutoffDimension B) (cutoffDimension_pos B) j *
        globalSector (cutoffDimension B) (cutoffDimension_pos B) j := by
      apply Finset.sum_eq_single_of_mem j hj
      intro k _ hkj
      exact globalSector_mul_of_ne _ _ _ _ (Ne.symm hkj)
    _ = _ := globalSector_idempotent _ _ _

/-- The cutoff acts as the actual order indicator on every eigenvector
of the physical cyclic translation. -/
theorem cutoffProjector_mulVec_of_order (B : ℕ) (v : Fin (cutoffDimension B) → ℂ)
    (lam : ℂ) (hv : cyclicTranslation (cutoffDimension B) *ᵥ v = lam • v) :
    cutoffProjector B *ᵥ v = if orderOf lam ≤ B then v else 0 := by
  classical
  by_cases hv0 : v = 0
  · subst v
    simp
  unfold cutoffProjector
  rw [Matrix.sum_mulVec]
  by_cases h : orderOf lam ≤ B
  · rw [if_pos h]
    obtain ⟨l, hl⟩ := sectorPeriod_exists_of_dvd (cutoffDimension B)
      (cutoffDimension_pos B) (orderOf lam)
      (cyclicTranslation_eigen_order_dvd _ (cutoffDimension_pos B) v lam hv0 hv)
    have hm : l ∈ cutoffSectorLabels B :=
      (mem_cutoffSectorLabels B l).mpr (hl.trans_le h)
    calc
      _ = globalSector (cutoffDimension B) (cutoffDimension_pos B) l *ᵥ v := by
        apply Finset.sum_eq_single_of_mem l hm
        intro j _ hj
        rw [globalSector_mulVec_of_order _ _ _ _ _ hv]
        apply if_neg
        intro he
        exact hj (sectorPeriod_injective _ (he.symm.trans hl.symm))
      _ = v := by rw [globalSector_mulVec_of_order _ _ _ _ _ hv, if_pos hl.symm]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro k hk
    rw [globalSector_mulVec_of_order _ _ _ _ _ hv]
    apply if_neg
    intro he
    exact h (he.trans_le ((mem_cutoffSectorLabels B k).mp hk))

theorem cutoffProjector_trace (B : ℕ) :
    Matrix.trace (cutoffProjector B) = (cutoffTotientWeight B : ℂ) := by
  classical
  unfold cutoffProjector
  rw [Matrix.trace_sum]
  simp only [globalSector_trace_period]
  exact_mod_cast (show (∑ k ∈ cutoffSectorLabels B,
    Nat.totient (sectorPeriod (cutoffDimension B) k)) = cutoffTotientWeight B from
      cutoffSector_sum_totient B)

theorem globalSector_diagonal_period (N : ℕ) (hN : 0 < N)
    (k : SectorLabels N) (x : Fin N) :
    globalSector N hN k x x = (Nat.totient (sectorPeriod N k) : ℂ)/(N : ℂ) := by
  rw [globalSector_diagonal]
  have h : (∏ p : N.primeFactors, (Nat.totient ((p : ℕ)^(k p).val) : ℂ)) =
      (Nat.totient (sectorPeriod N k) : ℂ) := by
    exact_mod_cast (sectorPeriod_totient N k).symm
  rw [h]

theorem cutoffProjector_diagonal (B : ℕ) (x : Fin (cutoffDimension B)) :
    cutoffProjector B x x = (cutoffTotientWeight B : ℂ)/(cutoffDimension B : ℂ) := by
  classical
  unfold cutoffProjector
  simp only [Matrix.sum_apply, globalSector_diagonal_period]
  rw [← Finset.sum_div]
  have hh : (∑ k ∈ cutoffSectorLabels B,
      (Nat.totient (sectorPeriod (cutoffDimension B) k) : ℂ)) =
        (cutoffTotientWeight B : ℂ) := by
    exact_mod_cast (show (∑ k ∈ cutoffSectorLabels B,
      Nat.totient (sectorPeriod (cutoffDimension B) k)) = cutoffTotientWeight B from
        cutoffSector_sum_totient B)
  rw [hh]

/-- Success probability of projecting a physical localized coordinate
ket, derived from the genuine spectral cutoff. -/
theorem cutoffProjector_projectedBasis_normSq (B : ℕ) (x : Fin (cutoffDimension B)) :
    ketPair (cutoffDimension B) (cutoffProjector B *ᵥ Pi.single x 1)
      (cutoffProjector B *ᵥ Pi.single x 1) =
        (cutoffTotientWeight B : ℂ)/(cutoffDimension B : ℂ) := by
  rw [ketPair_apply, projectedBasis_normSq _ _ _ (cutoffProjector_selfAdjoint B)
    (cutoffProjector_idempotent B), cutoffProjector_diagonal]

noncomputable def cutoffKetWeight (B : ℕ) : ℝ :=
  Real.sqrt ((cutoffTotientWeight B : ℝ)/(cutoffDimension B : ℝ))

theorem cutoffKetWeight_pos (B : ℕ) (hB : 0 < B) : 0 < cutoffKetWeight B := by
  unfold cutoffKetWeight
  exact Real.sqrt_pos.2 (div_pos (by exact_mod_cast cutoffTotientWeight_pos B hB)
    (by exact_mod_cast cutoffDimension_pos B))

theorem cutoffKetWeight_sq_complex (B : ℕ) :
    ((cutoffKetWeight B : ℝ) : ℂ)^2 =
      (cutoffTotientWeight B : ℂ)/(cutoffDimension B : ℂ) := by
  have hh : cutoffKetWeight B ^ 2 =
      (cutoffTotientWeight B : ℝ)/(cutoffDimension B : ℝ) := by
    unfold cutoffKetWeight
    exact Real.sq_sqrt (by positivity)
  rw [← Complex.ofReal_pow, hh, Complex.ofReal_div]
  simp

/-- Normalize the actual projection of the localized origin ket.
The inverse norm is well-defined and positive for every B ≥ 1. -/
noncomputable def cutoffState (B : ℕ) : Fin (cutoffDimension B) → ℂ :=
  (((cutoffKetWeight B)⁻¹ : ℝ) : ℂ) •
    (cutoffProjector B *ᵥ Pi.single (⟨0, cutoffDimension_pos B⟩ : Fin (cutoffDimension B)) 1)

theorem cutoffState_normalized (B : ℕ) (hB : 0 < B) :
    ketPair (cutoffDimension B) (cutoffState B) (cutoffState B) = 1 := by
  have hn : ((cutoffKetWeight B : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (cutoffKetWeight_pos B hB).ne'
  unfold cutoffState
  rw [ketPair_real_smul, cutoffProjector_projectedBasis_normSq,
    ← cutoffKetWeight_sq_complex, Complex.ofReal_inv]
  field_simp [hn]

theorem cutoffState_in_range (B : ℕ) :
    cutoffProjector B *ᵥ cutoffState B = cutoffState B := by
  unfold cutoffState
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, cutoffProjector_idempotent]

/-! ## Tensor expansion of the actual normalized cutoff state -/

/-- The tensor of the normalized local projected coordinate kets,
transported to the original physical register by the prime CRT. -/
noncomputable def globalProductKet (N : ℕ) (hN : 0 < N)
    (k : SectorLabels N) (a : Fin N) : Fin N → ℂ :=
  fun x => ∏ p : N.primeFactors,
    primeUnitKet (p : ℕ) (N.factorization p) (k p).val
      (primeCRTEquiv N hN a p) (primeCRTEquiv N hN x p)

noncomputable def globalKetWeight (N : ℕ) (k : SectorLabels N) : ℝ :=
  ∏ p : N.primeFactors, primeKetWeight (p : ℕ) (N.factorization p) (k p).val

theorem globalKetWeight_pos (N : ℕ) (k : SectorLabels N) :
    0 < globalKetWeight N k := by
  unfold globalKetWeight
  exact Finset.prod_pos (fun p _ =>
    primeKetWeight_pos _ _ _ (Nat.prime_of_mem_primeFactors p.property))

theorem globalKetWeight_sq (N : ℕ) (hN : 0 < N) (k : SectorLabels N) :
    globalKetWeight N k ^ 2 = (Nat.totient (sectorPeriod N k) : ℝ)/(N : ℝ) := by
  classical
  have ht : (∏ p : N.primeFactors, (Nat.totient ((p : ℕ)^(k p).val) : ℝ)) =
      (Nat.totient (sectorPeriod N k) : ℝ) := by
    exact_mod_cast (sectorPeriod_totient N k).symm
  have hn : (∏ p : N.primeFactors, (primeRegisterDim N p : ℝ)) = (N : ℝ) := by
    exact_mod_cast (primeRegisterDim_product N hN).symm
  unfold globalKetWeight
  rw [pow_two, ← Finset.prod_mul_distrib]
  simp_rw [← pow_two, primeKetWeight_sq]
  rw [Finset.prod_div_distrib, ht]
  exact congrArg (fun z : ℝ => (Nat.totient (sectorPeriod N k) : ℝ)/z) hn

theorem globalKetWeight_eq_sqrt (N : ℕ) (hN : 0 < N) (k : SectorLabels N) :
    globalKetWeight N k = Real.sqrt ((Nat.totient (sectorPeriod N k) : ℝ)/(N : ℝ)) := by
  symm
  exact (Real.sqrt_eq_iff_eq_sq (by positivity) (globalKetWeight_pos N k).le).mpr
    (globalKetWeight_sq N hN k).symm

/-- Each physical projected coordinate column is the corresponding
tensor of normalized local columns times its positive weight. -/
theorem globalSector_projectedBasis_tensor (N : ℕ) (hN : 0 < N)
    (k : SectorLabels N) (a : Fin N) :
    globalSector N hN k *ᵥ Pi.single a 1 =
      (globalKetWeight N k : ℂ) • globalProductKet N hN k a := by
  classical
  funext x
  rw [Matrix.mulVec_single_one, Matrix.col_apply, globalSector_apply]
  change _ = (globalKetWeight N k : ℂ) *
    ∏ p : N.primeFactors, primeUnitKet (p : ℕ) (N.factorization p) (k p).val
      (primeCRTEquiv N hN a p) (primeCRTEquiv N hN x p)
  unfold globalKetWeight
  have hc : ((∏ p : N.primeFactors,
      primeKetWeight (p : ℕ) (N.factorization p) (k p).val : ℝ) : ℂ) =
      ∏ p : N.primeFactors, (primeKetWeight (p : ℕ) (N.factorization p) (k p).val : ℂ) := by
    push_cast <;> rfl
  rw [hc, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  rw [primeUnitKet_eq, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one,
    Matrix.col_apply, Complex.ofReal_inv]
  have hw : (primeKetWeight (p : ℕ) (N.factorization p) (k p).val : ℂ) ≠ 0 := by
    exact_mod_cast (primeKetWeight_pos _ _ _
      (Nat.prime_of_mem_primeFactors p.property)).ne'
  field_simp [hw]

/-- The selected normalized local tensors form an orthonormal family
in the physical register; they need not span the full register. -/
theorem globalProductKet_pair (N : ℕ) (hN : 0 < N)
    (j k : SectorLabels N) (a : Fin N) :
    ketPair N (globalProductKet N hN j a) (globalProductKet N hN k a) =
      if j = k then 1 else 0 := by
  classical
  rw [ketPair_apply]
  unfold globalProductKet
  calc
    _ = ∑ z : ((p : N.primeFactors) → Fin (primeRegisterDim N p)),
        star (∏ p : N.primeFactors, primeUnitKet (p : ℕ) (N.factorization p) (j p).val
          (primeCRTEquiv N hN a p) (z p)) *
        ∏ p : N.primeFactors, primeUnitKet (p : ℕ) (N.factorization p) (k p).val
          (primeCRTEquiv N hN a p) (z p) := by
      exact Fintype.sum_equiv (primeCRTEquiv N hN) _ _ (fun _ => rfl)
    _ = ∏ p : N.primeFactors, ketPair (primeRegisterDim N p)
          (primeUnitKet (p : ℕ) (N.factorization p) (j p).val (primeCRTEquiv N hN a p))
          (primeUnitKet (p : ℕ) (N.factorization p) (k p).val (primeCRTEquiv N hN a p)) := by
      exact tensorKet_pair (primeRegisterDim N) _ _
    _ = _ := by
      by_cases he : j = k
      · subst k
        rw [if_pos rfl]
        apply Finset.prod_eq_one
        intro p _
        exact primeUnitKet_normalized _ _ _ (Nat.prime_of_mem_primeFactors p.property)
          (by have := (j p).isLt; omega) _
      · rw [if_neg he]
        have hex : ∃ p, j p ≠ k p := by
          by_contra! hh
          exact he (funext hh)
        obtain ⟨p,hp⟩ := hex
        apply Finset.prod_eq_zero (Finset.mem_univ p)
        exact primeUnitKet_orthogonal _ _ _ _ (Nat.prime_of_mem_primeFactors p.property)
          (by have := (j p).isLt; omega) (by have := (k p).isLt; omega)
          (fun h => hp (Fin.ext h)) _ _

theorem cutoffKetWeight_sq (B : ℕ) :
    cutoffKetWeight B ^ 2 = (cutoffTotientWeight B : ℝ)/(cutoffDimension B : ℝ) := by
  unfold cutoffKetWeight
  exact Real.sq_sqrt (by positivity)

theorem cutoffProductCoefficient (B : ℕ) (hB : 0 < B)
    (k : SectorLabels (cutoffDimension B)) :
    (cutoffKetWeight B)⁻¹ * globalKetWeight (cutoffDimension B) k =
      Real.sqrt ((Nat.totient (sectorPeriod (cutoffDimension B) k) : ℝ)/
        (cutoffTotientWeight B : ℝ)) := by
  have hD : (cutoffTotientWeight B : ℝ) ≠ 0 := by
    exact_mod_cast (cutoffTotientWeight_pos B hB).ne'
  have hL : (cutoffDimension B : ℝ) ≠ 0 := by
    exact_mod_cast (cutoffDimension_pos B).ne'
  symm
  apply (Real.sqrt_eq_iff_eq_sq (by positivity)
    (mul_nonneg (inv_nonneg.mpr (cutoffKetWeight_pos B hB).le)
      (globalKetWeight_pos _ k).le)).mpr
  rw [mul_pow, inv_pow, cutoffKetWeight_sq, globalKetWeight_sq _ (cutoffDimension_pos B)]
  field_simp [hD, hL]

/-- Derived tensor expansion, not a definition of the quantum state. -/
theorem cutoffState_tensor_expansion (B : ℕ) (hB : 0 < B) :
    cutoffState B =
      ∑ k ∈ cutoffSectorLabels B,
        (Real.sqrt ((Nat.totient (sectorPeriod (cutoffDimension B) k) : ℝ)/
          (cutoffTotientWeight B : ℝ)) : ℂ) •
          globalProductKet (cutoffDimension B) (cutoffDimension_pos B) k
            ⟨0, cutoffDimension_pos B⟩ := by
  classical
  unfold cutoffState cutoffProjector
  rw [Matrix.sum_mulVec, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [globalSector_projectedBasis_tensor, smul_smul,
    ← Complex.ofReal_mul, cutoffProductCoefficient B hB k]

/-- The label of a selected period d, expressed using its actual
prime factorization in the cutoff dimension. -/
theorem cutoffSectorEquiv_symm_factorization (B : ℕ) (d : Finset.Icc 1 B)
    (p : (cutoffDimension B).primeFactors) :
    (((cutoffSectorEquiv B).symm d).val p).val = (d : ℕ).factorization p := by
  have hh := cutoffSectorEquiv_apply B ((cutoffSectorEquiv B).symm d)
  rw [Equiv.apply_symm_apply] at hh
  calc
    _ = (sectorPeriod (cutoffDimension B) ((cutoffSectorEquiv B).symm d).val).factorization p :=
      (sectorPeriod_factorization _ _ p).symm
    _ = _ := congrArg (fun n : ℕ => n.factorization p) hh.symm

/-- The same expansion indexed by the integers 1 through B. -/
theorem cutoffState_tensor_expansion_period (B : ℕ) (hB : 0 < B) :
    cutoffState B =
      ∑ d : Finset.Icc 1 B,
        (Real.sqrt ((Nat.totient (d : ℕ) : ℝ)/(cutoffTotientWeight B : ℝ)) : ℂ) •
          globalProductKet (cutoffDimension B) (cutoffDimension_pos B)
            ((cutoffSectorEquiv B).symm d).val ⟨0, cutoffDimension_pos B⟩ := by
  classical
  rw [cutoffState_tensor_expansion B hB]
  rw [← Finset.sum_coe_sort (cutoffSectorLabels B)]
  apply Fintype.sum_equiv (cutoffSectorEquiv B)
  intro k
  rw [Equiv.symm_apply_apply, cutoffSectorEquiv_apply]

/-! ## Physical local correlation and coherence operators -/

theorem ketPair_add_right (N : ℕ) (u v w : Fin N → ℂ) :
    ketPair N u (v + w) = ketPair N u v + ketPair N u w := by
  simp only [ketPair_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem ketPair_smul_right (N : ℕ) (u v : Fin N → ℂ) (c : ℂ) :
    ketPair N u (c • v) = c * ketPair N u v := by
  simp only [ketPair_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem ketPair_adjoint (N : ℕ) (A : RegisterMatrix N) (u v : Fin N → ℂ) :
    ketPair N u (A.conjTranspose *ᵥ v) = star (ketPair N v (A *ᵥ u)) := by
  classical
  simp only [ketPair_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    star_sum, star_mul, star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Hermitian part of the actual cyclic shift. -/
noncomputable def symmetricTranslation (N : ℕ) : RegisterMatrix N :=
  (1 / 2 : ℂ) • (cyclicTranslation N + (cyclicTranslation N).conjTranspose)

theorem symmetricTranslation_selfAdjoint (N : ℕ) :
    (symmetricTranslation N).conjTranspose = symmetricTranslation N := by
  unfold symmetricTranslation
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul, star_mul, star_add, star_star]
  norm_num
  ring

/-- Compression of the real part of translation, on the actual local
normalized sector vectors. No invariant one-dimensional line is assumed. -/
theorem primeUnitKet_symmetricTranslation (p h j k : ℕ)
    (hp : p.Prime) (hj : j ≤ h) (hk : k ≤ h) (x : Fin (p^h)) :
    ketPair (p^h) (primeUnitKet p h j x)
      (symmetricTranslation (p^h) *ᵥ primeUnitKet p h k x) =
      if j = k then (ArithmeticFunction.moebius (p^k) : ℂ) /
        (Nat.totient (p^k) : ℂ) else 0 := by
  unfold symmetricTranslation
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, ketPair_smul_right,
    ketPair_add_right, ketPair_adjoint]
  by_cases he : j = k
  · subst j
    rw [if_pos rfl, primeUnitKet_translation p h k hp hk]
    have hr : star ((ArithmeticFunction.moebius (p^k) : ℂ) /
        (Nat.totient (p^k) : ℂ)) =
        (ArithmeticFunction.moebius (p^k) : ℂ) / (Nat.totient (p^k) : ℂ) := by
      simp
    rw [hr]
    ring
  · rw [if_neg he, primeUnitKet_translation_offDiagonal p h j k hp hj hk he,
      primeUnitKet_translation_offDiagonal p h k j hp hk hj (Ne.symm he)]
    simp

theorem primeSector_mulVec_unitKet (p h j k : ℕ) (hp : p.Prime)
    (hj : j ≤ h) (hk : k ≤ h) (x : Fin (p^h)) :
    primeSector p h j *ᵥ primeUnitKet p h k x =
      if j = k then primeUnitKet p h k x else 0 := by
  by_cases he : j = k
  · subst j
    rw [if_pos rfl, primeUnitKet_in_sector p h k hp hk]
  · rw [if_neg he, primeUnitKet_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      primeSector_mul_of_ne p h j k hp.pos hj hk he, Matrix.zero_mulVec, smul_zero]

/-- Sum of the physical sectors with exponent at least e. -/
noncomputable def primeThreshold (p h e : ℕ) : RegisterMatrix (p^h) :=
  ∑ j ∈ (Finset.range (h+1)).filter (fun j => e ≤ j), primeSector p h j

theorem primeThreshold_mulVec_unitKet (p h e k : ℕ) (hp : p.Prime)
    (hk : k ≤ h) (x : Fin (p^h)) :
    primeThreshold p h e *ᵥ primeUnitKet p h k x =
      if e ≤ k then primeUnitKet p h k x else 0 := by
  classical
  unfold primeThreshold
  rw [Matrix.sum_mulVec]
  by_cases he : e ≤ k
  · rw [if_pos he]
    have hm : k ∈ (Finset.range (h+1)).filter (fun j => e ≤ j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), he⟩
    calc
      _ = primeSector p h k *ᵥ primeUnitKet p h k x := by
        apply Finset.sum_eq_single_of_mem k hm
        intro j hj hjk
        have hjh : j ≤ h := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
          omega
        rw [primeSector_mulVec_unitKet p h j k hp hjh hk, if_neg hjk]
      _ = _ := primeUnitKet_in_sector p h k hp hk x
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    intro j hj
    have hjh : j ≤ h := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      omega
    have hjk : j ≠ k := fun heq => he (heq ▸ (Finset.mem_filter.mp hj).2)
    rw [primeSector_mulVec_unitKet p h j k hp hjh hk, if_neg hjk]

theorem primeThreshold_selfAdjoint (p h e : ℕ) :
    (primeThreshold p h e).conjTranspose = primeThreshold p h e := by
  classical
  unfold primeThreshold
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, star_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hh := congrArg (fun A : RegisterMatrix (p^h) => A i j) (primeSector_selfAdjoint p h k)
  simpa only [Matrix.conjTranspose_apply] using hh

theorem ketPair_move_selfAdjoint (N : ℕ) (A : RegisterMatrix N) (u v : Fin N → ℂ)
    (hA : A.conjTranspose = A) :
    ketPair N u (A *ᵥ v) = ketPair N (A *ᵥ u) v := by
  calc
    _ = star (ketPair N v (A *ᵥ u)) := by
      rw [← ketPair_adjoint, hA]
    _ = _ := by
      simp only [ketPair_apply, star_sum, star_mul, star_star, mul_comm]

/-- The full physical local correlation operator, prior to compression. -/
noncomputable def primeCorrelationOperator (p h e : ℕ) : RegisterMatrix (p^h) :=
  primeThreshold p h e * symmetricTranslation (p^h)

theorem primeCorrelationOperator_compression (p h e j k : ℕ)
    (hp : p.Prime) (hj : j ≤ h) (hk : k ≤ h) (x : Fin (p^h)) :
    ketPair (p^h) (primeUnitKet p h j x)
      (primeCorrelationOperator p h e *ᵥ primeUnitKet p h k x) =
      if j = k ∧ e ≤ k then (ArithmeticFunction.moebius (p^k) : ℂ) /
        (Nat.totient (p^k) : ℂ) else 0 := by
  unfold primeCorrelationOperator
  rw [← Matrix.mulVec_mulVec, ketPair_move_selfAdjoint _ _ _ _
    (primeThreshold_selfAdjoint p h e), primeThreshold_mulVec_unitKet p h e j hp hj]
  by_cases he : e ≤ j
  · rw [if_pos he, primeUnitKet_symmetricTranslation p h j k hp hj hk]
    by_cases hjk : j = k
    · subst j
      simp [he]
    · simp [hjk]
  · rw [if_neg he]
    have hne : ¬ (j = k ∧ e ≤ k) := fun h => he (h.1.symm ▸ h.2)
    rw [if_neg hne]
    simp [ketPair_apply]

/-- Physical rank-one operator |u><v| in the residue basis. -/
def ketOuter (N : ℕ) (u v : Fin N → ℂ) : RegisterMatrix N :=
  Matrix.of (fun i j => u i * star (v j))

theorem ketOuter_mulVec (N : ℕ) (u v w : Fin N → ℂ) :
    ketOuter N u v *ᵥ w = ketPair N v w • u := by
  funext i
  simp only [ketOuter, Matrix.mulVec, dotProduct, Matrix.of_apply,
    ketPair_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Physical local transition from sector e to the period-one ket,
after the Hermitian translation, at the actual localized coordinate x. -/
noncomputable def primeCoherenceOperator (p h e : ℕ) (x : Fin (p^h)) :
    RegisterMatrix (p^h) :=
  ketOuter (p^h) (primeUnitKet p h 0 x) (primeUnitKet p h e x) *
    symmetricTranslation (p^h)

theorem primeUnitKet_pair (p h j k : ℕ) (hp : p.Prime)
    (hj : j ≤ h) (hk : k ≤ h) (x : Fin (p^h)) :
    ketPair (p^h) (primeUnitKet p h j x) (primeUnitKet p h k x) =
      if j = k then 1 else 0 := by
  by_cases he : j = k
  · subst j
    rw [if_pos rfl, primeUnitKet_normalized p h k hp hk]
  · rw [if_neg he, primeUnitKet_orthogonal p h j k hp hj hk he]

theorem primeCoherenceOperator_compression (p h e j k : ℕ)
    (hp : p.Prime) (he : e ≤ h) (hj : j ≤ h) (hk : k ≤ h)
    (x : Fin (p^h)) :
    ketPair (p^h) (primeUnitKet p h j x)
      (primeCoherenceOperator p h e x *ᵥ primeUnitKet p h k x) =
      if j = 0 ∧ e = k then (ArithmeticFunction.moebius (p^k) : ℂ) /
        (Nat.totient (p^k) : ℂ) else 0 := by
  unfold primeCoherenceOperator
  rw [← Matrix.mulVec_mulVec, ketOuter_mulVec, ketPair_smul_right,
    primeUnitKet_symmetricTranslation p h e k hp he hk,
    primeUnitKet_pair p h j 0 hp hj (Nat.zero_le h)]
  by_cases hj0 : j = 0 <;> by_cases hek : e = k <;> simp [hj0, hek]

/-! ## Full-register observable algebra and physical tensor compression -/

theorem primeThreshold_idempotent (p h e : ℕ) (hp : 0 < p) :
    primeThreshold p h e * primeThreshold p h e = primeThreshold p h e := by
  classical
  unfold primeThreshold
  rw [Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Matrix.mul_sum]
  have hjh : j ≤ h := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    omega
  calc
    _ = primeSector p h j * primeSector p h j := by
      apply Finset.sum_eq_single_of_mem j hj
      intro k hk hkj
      have hkh : k ≤ h := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        omega
      exact primeSector_mul_of_ne p h j k hp hjh hkh (Ne.symm hkj)
    _ = _ := primeSector_idempotent p h j hp hjh

theorem primeSector_commutes_translationAdjoint (p h k : ℕ) (hk : k ≤ h) :
    primeSector p h k * (cyclicTranslation (p^h)).conjTranspose =
      (cyclicTranslation (p^h)).conjTranspose * primeSector p h k := by
  have hh := congrArg (fun A : RegisterMatrix (p^h) => A.conjTranspose)
    (primeSector_commutes_translation p h k hk)
  simpa only [Matrix.conjTranspose_mul, primeSector_selfAdjoint] using hh.symm

theorem primeThreshold_commutes_translation (p h e : ℕ) :
    primeThreshold p h e * cyclicTranslation (p^h) =
      cyclicTranslation (p^h) * primeThreshold p h e := by
  classical
  unfold primeThreshold
  rw [Matrix.sum_mul, Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  apply primeSector_commutes_translation
  have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
  omega

theorem primeThreshold_commutes_translationAdjoint (p h e : ℕ) :
    primeThreshold p h e * (cyclicTranslation (p^h)).conjTranspose =
      (cyclicTranslation (p^h)).conjTranspose * primeThreshold p h e := by
  have hh := congrArg (fun A : RegisterMatrix (p^h) => A.conjTranspose)
    (primeThreshold_commutes_translation p h e)
  simpa only [Matrix.conjTranspose_mul, primeThreshold_selfAdjoint] using hh.symm

theorem primeThreshold_commutes_symmetricTranslation (p h e : ℕ) :
    primeThreshold p h e * symmetricTranslation (p^h) =
      symmetricTranslation (p^h) * primeThreshold p h e := by
  unfold symmetricTranslation
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul,
    primeThreshold_commutes_translation, primeThreshold_commutes_translationAdjoint]

theorem primeCorrelationOperator_selfAdjoint (p h e : ℕ) :
    (primeCorrelationOperator p h e).conjTranspose = primeCorrelationOperator p h e := by
  unfold primeCorrelationOperator
  rw [Matrix.conjTranspose_mul, symmetricTranslation_selfAdjoint,
    primeThreshold_selfAdjoint, primeThreshold_commutes_symmetricTranslation]

/-- Pull a family of physical local operators back to the original
cyclic residue register via the actual prime CRT coordinates. -/
noncomputable def physicalTensorOperator (N : ℕ) (hN : 0 < N)
    (A : (p : N.primeFactors) → RegisterMatrix (primeRegisterDim N p)) :
    RegisterMatrix N :=
  (tensorMatrix (primeRegisterDim N) A).submatrix (primeCRTEquiv N hN) (primeCRTEquiv N hN)

theorem physicalTensorOperator_selfAdjoint (N : ℕ) (hN : 0 < N)
    (A : (p : N.primeFactors) → RegisterMatrix (primeRegisterDim N p))
    (hA : ∀ p, (A p).conjTranspose = A p) :
    (physicalTensorOperator N hN A).conjTranspose = physicalTensorOperator N hN A := by
  ext x y
  unfold physicalTensorOperator
  simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, tensorMatrix_apply, star_prod]
  apply Finset.prod_congr rfl
  intro p _
  have hh := congrArg (fun M : RegisterMatrix (primeRegisterDim N p) =>
    M (primeCRTEquiv N hN x p) (primeCRTEquiv N hN y p)) (hA p)
  simpa only [Matrix.conjTranspose_apply] using hh

theorem physicalTensorOperator_one (N : ℕ) (hN : 0 < N) :
    physicalTensorOperator N hN (fun p => (1 : RegisterMatrix (primeRegisterDim N p))) = 1 := by
  unfold physicalTensorOperator
  rw [tensorMatrix_one]
  ext x y
  simp [Matrix.submatrix_apply, Matrix.one_apply, (primeCRTEquiv N hN).injective.eq_iff]

/-- Matrix elements of a physical product operator on the product
sector kets factor into the actual local matrix elements. -/
theorem physicalTensorOperator_compression (N : ℕ) (hN : 0 < N)
    (A : (p : N.primeFactors) → RegisterMatrix (primeRegisterDim N p))
    (j k : SectorLabels N) (a : Fin N) :
    ketPair N (globalProductKet N hN j a)
      (physicalTensorOperator N hN A *ᵥ globalProductKet N hN k a) =
      ∏ p : N.primeFactors, ketPair (primeRegisterDim N p)
        (primeUnitKet (p : ℕ) (N.factorization p) (j p).val (primeCRTEquiv N hN a p))
        (A p *ᵥ primeUnitKet (p : ℕ) (N.factorization p) (k p).val
          (primeCRTEquiv N hN a p)) := by
  classical
  let u : (p : N.primeFactors) → Fin (primeRegisterDim N p) → ℂ :=
    fun p => primeUnitKet (p : ℕ) (N.factorization p) (j p).val (primeCRTEquiv N hN a p)
  let v : (p : N.primeFactors) → Fin (primeRegisterDim N p) → ℂ :=
    fun p => primeUnitKet (p : ℕ) (N.factorization p) (k p).val (primeCRTEquiv N hN a p)
  have he (x : Fin N) :
      (physicalTensorOperator N hN A *ᵥ globalProductKet N hN k a) x =
        ∏ p : N.primeFactors, (A p *ᵥ v p) (primeCRTEquiv N hN x p) := by
    calc
      _ = (tensorMatrix (primeRegisterDim N) A *ᵥ
          (fun y => ∏ p : N.primeFactors, v p (y p))) (primeCRTEquiv N hN x) := by
        simp only [Matrix.mulVec, dotProduct, physicalTensorOperator,
          Matrix.submatrix_apply, globalProductKet]
        exact Fintype.sum_equiv (primeCRTEquiv N hN) _ _ (fun _ => rfl)
      _ = _ := tensorMatrix_mulVec_product (primeRegisterDim N) A v (primeCRTEquiv N hN x)
  rw [ketPair_apply]
  simp_rw [he]
  calc
    _ = ∑ z : ((p : N.primeFactors) → Fin (primeRegisterDim N p)),
        star (∏ p : N.primeFactors, u p (z p)) *
          ∏ p : N.primeFactors, (A p *ᵥ v p) (z p) := by
      exact Fintype.sum_equiv (primeCRTEquiv N hN) _ _ (fun _ => rfl)
    _ = _ := tensorKet_pair (primeRegisterDim N) u (fun p => A p *ᵥ v p)

/-- The selected local factors of the physical correlation observable.
Primes outside n act by the identity. -/
noncomputable def correlationLocalFactor (N n : ℕ) (p : N.primeFactors) :
    RegisterMatrix (primeRegisterDim N p) :=
  if n.factorization p = 0 then 1
  else primeCorrelationOperator (p : ℕ) (N.factorization p) (n.factorization p)

noncomputable def globalCorrelationOperator (N : ℕ) (hN : 0 < N) (n : ℕ) :
    RegisterMatrix N :=
  physicalTensorOperator N hN (correlationLocalFactor N n)

theorem globalCorrelationOperator_selfAdjoint (N : ℕ) (hN : 0 < N) (n : ℕ) :
    (globalCorrelationOperator N hN n).conjTranspose = globalCorrelationOperator N hN n := by
  unfold globalCorrelationOperator
  apply physicalTensorOperator_selfAdjoint
  intro p
  unfold correlationLocalFactor
  split
  · simp
  · exact primeCorrelationOperator_selfAdjoint _ _ _

theorem globalCorrelationOperator_one (N : ℕ) (hN : 0 < N) :
    globalCorrelationOperator N hN 1 = 1 := by
  unfold globalCorrelationOperator
  have hh : correlationLocalFactor N 1 =
      (fun p : N.primeFactors => (1 : RegisterMatrix (primeRegisterDim N p))) := by
    funext p
    simp [correlationLocalFactor]
  rw [hh, physicalTensorOperator_one]

/-- The selected transition factors, at the actual CRT reference
coordinate of the physical localized ket. -/
noncomputable def coherenceLocalFactor (N : ℕ) (hN : 0 < N) (n : ℕ)
    (a : Fin N) (p : N.primeFactors) : RegisterMatrix (primeRegisterDim N p) :=
  if n.factorization p = 0 then 1
  else primeCoherenceOperator (p : ℕ) (N.factorization p) (n.factorization p)
    (primeCRTEquiv N hN a p)

noncomputable def globalCoherenceTransition (N : ℕ) (hN : 0 < N)
    (n : ℕ) (a : Fin N) : RegisterMatrix N :=
  physicalTensorOperator N hN (coherenceLocalFactor N hN n a)

noncomputable def globalCoherenceObservable (N : ℕ) (hN : 0 < N)
    (n : ℕ) (a : Fin N) : RegisterMatrix N :=
  (1 / 2 : ℂ) • (globalCoherenceTransition N hN n a +
    (globalCoherenceTransition N hN n a).conjTranspose)

theorem globalCoherenceObservable_selfAdjoint (N : ℕ) (hN : 0 < N)
    (n : ℕ) (a : Fin N) :
    (globalCoherenceObservable N hN n a).conjTranspose =
      globalCoherenceObservable N hN n a := by
  unfold globalCoherenceObservable
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul, star_mul, star_add, star_star]
  norm_num
  ring

/-! ## Physical Euclidean norm and local contraction bounds -/

/-- The Hilbert-space norm of a physical coordinate vector, not the
supremum norm on the underlying function type. -/
noncomputable def registerNorm (N : ℕ) (v : Fin N → ℂ) : ℝ :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin N))‖

theorem registerNorm_nonneg (N : ℕ) (v : Fin N → ℂ) :
    0 ≤ registerNorm N v := norm_nonneg _

theorem registerNorm_add_le (N : ℕ) (u v : Fin N → ℂ) :
    registerNorm N (u + v) ≤ registerNorm N u + registerNorm N v := by
  unfold registerNorm
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

theorem registerNorm_smul (N : ℕ) (c : ℂ) (v : Fin N → ℂ) :
    registerNorm N (c • v) = ‖c‖ * registerNorm N v := by
  unfold registerNorm
  rw [WithLp.toLp_smul, norm_smul]

theorem ketPair_eq_inner (N : ℕ) (u v : Fin N → ℂ) :
    ketPair N u v = inner ℂ
      (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N)) (WithLp.toLp 2 v) := by
  rw [ketPair_apply, EuclideanSpace.inner_toLp_toLp]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem ketPair_self_norm (N : ℕ) (v : Fin N → ℂ) :
    ketPair N v v = (registerNorm N v : ℂ)^2 := by
  rw [ketPair_eq_inner]
  exact inner_self_eq_norm_sq_to_K _

theorem ketPair_norm_le (N : ℕ) (u v : Fin N → ℂ) :
    ‖ketPair N u v‖ ≤ registerNorm N u * registerNorm N v := by
  rw [ketPair_eq_inner]
  exact norm_inner_le_norm _ _

theorem ketPair_mulVec_left (N : ℕ) (A : RegisterMatrix N)
    (u v : Fin N → ℂ) :
    ketPair N (A *ᵥ u) v = ketPair N u (A.conjTranspose *ᵥ v) := by
  rw [ketPair_adjoint]
  simp only [ketPair_apply, star_sum, star_mul, star_star, mul_comm]

theorem registerNorm_eq_one_of_ketPair (N : ℕ) (v : Fin N → ℂ)
    (hv : ketPair N v v = 1) : registerNorm N v = 1 := by
  have hh : (registerNorm N v : ℂ)^2 = 1 := (ketPair_self_norm N v).symm.trans hv
  have hr : registerNorm N v ^ 2 = 1 := by exact_mod_cast hh
  nlinarith [registerNorm_nonneg N v]

/-- A contraction on all physical vectors in their Euclidean norm. -/
def registerContraction (N : ℕ) (A : RegisterMatrix N) : Prop :=
  ∀ v, registerNorm N (A *ᵥ v) ≤ registerNorm N v

theorem registerContraction_one (N : ℕ) : registerContraction N 1 := by
  intro v
  rw [Matrix.one_mulVec]

theorem registerContraction_mul (N : ℕ) (A B : RegisterMatrix N)
    (hA : registerContraction N A) (hB : registerContraction N B) :
    registerContraction N (A * B) := by
  intro v
  rw [← Matrix.mulVec_mulVec]
  exact (hA (B *ᵥ v)).trans (hB v)

theorem registerContraction_of_unitary (N : ℕ) (A : RegisterMatrix N)
    (hA : A.conjTranspose * A = 1) : registerContraction N A := by
  intro v
  have hh : ketPair N (A *ᵥ v) (A *ᵥ v) = ketPair N v v := by
    rw [ketPair_mulVec_left, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  rw [ketPair_self_norm, ketPair_self_norm] at hh
  have hr : registerNorm N (A *ᵥ v)^2 = registerNorm N v^2 := by exact_mod_cast hh
  nlinarith [registerNorm_nonneg N (A *ᵥ v), registerNorm_nonneg N v]

theorem registerContraction_of_projection (N : ℕ) (P : RegisterMatrix N)
    (hP : P.conjTranspose = P) (hPP : P * P = P) : registerContraction N P := by
  intro v
  have hh : ketPair N (P *ᵥ v) (P *ᵥ v) = ketPair N v (P *ᵥ v) := by
    rw [ketPair_mulVec_left, hP, Matrix.mulVec_mulVec, hPP]
  have hc := ketPair_norm_le N v (P *ᵥ v)
  rw [← hh, ketPair_self_norm, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (registerNorm_nonneg N (P *ᵥ v))] at hc
  by_contra! h
  have hp : 0 < registerNorm N (P *ᵥ v) :=
    (registerNorm_nonneg N v).trans_lt h
  nlinarith [mul_pos hp (sub_pos.mpr h)]

theorem registerContraction_average (N : ℕ) (A B : RegisterMatrix N)
    (hA : registerContraction N A) (hB : registerContraction N B) :
    registerContraction N ((1/2 : ℂ) • (A+B)) := by
  intro v
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, registerNorm_smul]
  have hc : ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by norm_num [norm_div]
  rw [hc]
  linarith [registerNorm_add_le N (A *ᵥ v) (B *ᵥ v), hA v, hB v]

theorem symmetricTranslation_contraction (N : ℕ) :
    registerContraction N (symmetricTranslation N) := by
  unfold symmetricTranslation
  apply registerContraction_average
  · exact registerContraction_of_unitary N _ (cyclicTranslation_conjTranspose_mul N)
  · apply registerContraction_of_unitary
    rw [Matrix.conjTranspose_conjTranspose, cyclicTranslation_mul_conjTranspose]

theorem primeCorrelationOperator_contraction (p h e : ℕ) (hp : 0 < p) :
    registerContraction (p^h) (primeCorrelationOperator p h e) := by
  unfold primeCorrelationOperator
  apply registerContraction_mul
  · exact registerContraction_of_projection _ _ (primeThreshold_selfAdjoint p h e)
      (primeThreshold_idempotent p h e hp)
  · exact symmetricTranslation_contraction _

theorem ketOuter_contraction (N : ℕ) (u v : Fin N → ℂ)
    (hu : ketPair N u u = 1) (hv : ketPair N v v = 1) :
    registerContraction N (ketOuter N u v) := by
  intro w
  rw [ketOuter_mulVec, registerNorm_smul, registerNorm_eq_one_of_ketPair N u hu, mul_one]
  have hh := ketPair_norm_le N v w
  rw [registerNorm_eq_one_of_ketPair N v hv, one_mul] at hh
  exact hh

theorem primeCoherenceOperator_contraction (p h e : ℕ) (hp : p.Prime)
    (he : e ≤ h) (x : Fin (p^h)) :
    registerContraction (p^h) (primeCoherenceOperator p h e x) := by
  unfold primeCoherenceOperator
  apply registerContraction_mul
  · exact ketOuter_contraction _ _ _
      (primeUnitKet_normalized p h 0 hp (Nat.zero_le h) x)
      (primeUnitKet_normalized p h e hp he x)
  · exact symmetricTranslation_contraction _

/-! ## Exact global product-sector matrix elements -/

theorem globalCorrelationOperator_compression (N : ℕ) (hN : 0 < N)
    (n : ℕ) (j k : SectorLabels N) (a : Fin N) :
    ketPair N (globalProductKet N hN j a)
      (globalCorrelationOperator N hN n *ᵥ globalProductKet N hN k a) =
      ∏ p : N.primeFactors,
        if n.factorization p = 0 then (if j p = k p then 1 else 0)
        else (if j p = k p ∧ n.factorization p ≤ (k p).val then
          (ArithmeticFunction.moebius ((p : ℕ)^(k p).val) : ℂ) /
            (Nat.totient ((p : ℕ)^(k p).val) : ℂ) else 0) := by
  classical
  unfold globalCorrelationOperator
  rw [physicalTensorOperator_compression]
  apply Finset.prod_congr rfl
  intro p _
  have hp := Nat.prime_of_mem_primeFactors p.property
  have hj : (j p).val ≤ N.factorization p := by have := (j p).isLt; omega
  have hk : (k p).val ≤ N.factorization p := by have := (k p).isLt; omega
  unfold correlationLocalFactor
  by_cases he : n.factorization p = 0
  · rw [if_pos he, if_pos he, Matrix.one_mulVec, primeUnitKet_pair _ _ _ _ hp hj hk]
    by_cases h : j p = k p
    · simp [h]
    · have hne : (j p).val ≠ (k p).val := fun hh => h (Fin.ext hh)
      simp [h, hne]
  · rw [if_neg he, if_neg he, primeCorrelationOperator_compression _ _ _ _ _ hp hj hk]
    by_cases h : j p = k p
    · simp [h]
    · have hne : (j p).val ≠ (k p).val := fun hh => h (Fin.ext hh)
      simp [h, hne]

theorem globalCoherenceTransition_compression (N : ℕ) (hN : 0 < N)
    (n : ℕ) (hn : 0 < n) (hd : n ∣ N) (j k : SectorLabels N) (a : Fin N) :
    ketPair N (globalProductKet N hN j a)
      (globalCoherenceTransition N hN n a *ᵥ globalProductKet N hN k a) =
      ∏ p : N.primeFactors,
        if n.factorization p = 0 then (if j p = k p then 1 else 0)
        else (if (j p).val = 0 ∧ n.factorization p = (k p).val then
          (ArithmeticFunction.moebius ((p : ℕ)^(k p).val) : ℂ) /
            (Nat.totient ((p : ℕ)^(k p).val) : ℂ) else 0) := by
  classical
  unfold globalCoherenceTransition
  rw [physicalTensorOperator_compression]
  apply Finset.prod_congr rfl
  intro p _
  have hp := Nat.prime_of_mem_primeFactors p.property
  have hj : (j p).val ≤ N.factorization p := by have := (j p).isLt; omega
  have hk : (k p).val ≤ N.factorization p := by have := (k p).isLt; omega
  have he : n.factorization p ≤ N.factorization p :=
    ((Nat.factorization_le_iff_dvd hn.ne' hN.ne').mpr hd) p
  unfold coherenceLocalFactor
  by_cases h0 : n.factorization p = 0
  · rw [if_pos h0, if_pos h0, Matrix.one_mulVec, primeUnitKet_pair _ _ _ _ hp hj hk]
    by_cases h : j p = k p
    · simp [h]
    · have hne : (j p).val ≠ (k p).val := fun hh => h (Fin.ext hh)
      simp [h, hne]
  · rw [if_neg h0, if_neg h0, primeCoherenceOperator_compression _ _ _ _ _ hp he hj hk]

/-! ## Tensor contractions on arbitrary physical register vectors -/

section TensorContractions

open scoped ComplexOrder MatrixOrder

theorem ketPair_sub_right (N : ℕ) (u v w : Fin N → ℂ) :
    ketPair N u (v - w) = ketPair N u v - ketPair N u w := by
  simp only [ketPair_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- The positive defect criterion is equivalent to contraction in the
physical Euclidean norm, on every vector. -/
theorem registerContraction_iff_posSemidef (N : ℕ) (A : RegisterMatrix N) :
    registerContraction N A ↔ (1 - A.conjTranspose * A).PosSemidef := by
  have he (v : Fin N → ℂ) :
      ketPair N v ((1 - A.conjTranspose * A) *ᵥ v) =
        ((registerNorm N v ^ 2 - registerNorm N (A *ᵥ v) ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ketPair_sub_right,
      ← Matrix.mulVec_mulVec, ← ketPair_mulVec_left, ketPair_self_norm, ketPair_self_norm]
    push_cast <;> rfl
  have hh : (1 - A.conjTranspose * A : RegisterMatrix N).IsHermitian := by
    change (1 - A.conjTranspose * A : RegisterMatrix N).conjTranspose =
      1 - A.conjTranspose * A
    simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h
    refine ⟨hh, ?_⟩
    intro v
    change 0 ≤ ketPair N v ((1 - A.conjTranspose * A) *ᵥ v)
    rw [he, Complex.nonneg_iff]
    simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
    have hv := h v
    nlinarith [registerNorm_nonneg N v, registerNorm_nonneg N (A *ᵥ v),
      mul_nonneg (sub_nonneg.mpr hv)
        (add_nonneg (registerNorm_nonneg N v) (registerNorm_nonneg N (A *ᵥ v)))]
  · rintro ⟨_, h⟩ v
    have hv := h v
    change 0 ≤ ketPair N v ((1 - A.conjTranspose * A) *ᵥ v) at hv
    rw [he, Complex.nonneg_iff] at hv
    have hr : 0 ≤ registerNorm N v ^ 2 - registerNorm N (A *ᵥ v) ^ 2 := by
      simpa only [Complex.ofReal_re] using hv.1
    nlinarith [registerNorm_nonneg N v, registerNorm_nonneg N (A *ᵥ v)]

theorem registerContraction_adjoint (N : ℕ) (A : RegisterMatrix N)
    (hA : registerContraction N A) : registerContraction N A.conjTranspose := by
  intro v
  let w := A.conjTranspose *ᵥ v
  have hh : ketPair N w w = ketPair N (A *ᵥ w) v := by
    change ketPair N w (A.conjTranspose *ᵥ v) = ketPair N (A *ᵥ w) v
    exact (ketPair_mulVec_left N A w v).symm
  have hc := ketPair_norm_le N (A *ᵥ w) v
  rw [← hh, ketPair_self_norm, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (registerNorm_nonneg N w)] at hc
  have hd := mul_le_mul_of_nonneg_right (hA w) (registerNorm_nonneg N v)
  have he := hc.trans hd
  change registerNorm N w ≤ registerNorm N v
  by_contra! h
  have hp := (registerNorm_nonneg N v).trans_lt h
  nlinarith [mul_pos hp (sub_pos.mpr h)]

theorem physicalTensorOperator_mul (N : ℕ) (hN : 0 < N)
    (A B : (p : N.primeFactors) → RegisterMatrix (primeRegisterDim N p)) :
    physicalTensorOperator N hN A * physicalTensorOperator N hN B =
      physicalTensorOperator N hN (fun p => A p * B p) := by
  unfold physicalTensorOperator
  rw [Matrix.submatrix_mul_equiv, tensorMatrix_mul (primeRegisterDim N)]

theorem physicalTensorOperator_adjoint (N : ℕ) (hN : 0 < N)
    (A : (p : N.primeFactors) → RegisterMatrix (primeRegisterDim N p)) :
    (physicalTensorOperator N hN A).conjTranspose =
      physicalTensorOperator N hN (fun p => (A p).conjTranspose) := by
  ext x y
  simp only [physicalTensorOperator, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    tensorMatrix_apply, star_prod]

/-- A tensor of positive semidefinite local matrices is positive
semidefinite on the entire physical register, by Gram factorization. -/
theorem physicalTensorOperator_posSemidef (N : ℕ) (hN : 0 < N)
    (A : (p : N.primeFactors) → RegisterMatrix (primeRegisterDim N p))
    (hA : ∀ p, (A p).PosSemidef) :
    (physicalTensorOperator N hN A).PosSemidef := by
  classical
  have hex (p : N.primeFactors) :
      ∃ C : RegisterMatrix (primeRegisterDim N p), A p = C.conjTranspose * C := by
    obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA p).nonneg
    exact ⟨C, hC⟩
  choose C hC using hex
  have hh : (physicalTensorOperator N hN C).conjTranspose *
      physicalTensorOperator N hN C = physicalTensorOperator N hN A := by
    rw [physicalTensorOperator_adjoint, physicalTensorOperator_mul]
    congr 1
    funext p
    exact (hC p).symm
  rw [← hh]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Difference of two product operators that differ at one local
factor. The other physical factors are unchanged. -/
theorem physicalTensorOperator_sub_single (N : ℕ) (hN : 0 < N)
    (A B : (p : N.primeFactors) → RegisterMatrix (primeRegisterDim N p))
    (q : N.primeFactors) (he : ∀ p, p ≠ q → A p = B p) :
    physicalTensorOperator N hN A - physicalTensorOperator N hN B =
      physicalTensorOperator N hN (fun p => if p = q then A p - B p else A p) := by
  classical
  ext x y
  simp only [Matrix.sub_apply, physicalTensorOperator, Matrix.submatrix_apply, tensorMatrix_apply]
  let f : N.primeFactors → ℂ := fun p => A p (primeCRTEquiv N hN x p) (primeCRTEquiv N hN y p)
  let g : N.primeFactors → ℂ := fun p => B p (primeCRTEquiv N hN x p) (primeCRTEquiv N hN y p)
  let d : N.primeFactors → ℂ := fun p => (if p = q then A p - B p else A p)
    (primeCRTEquiv N hN x p) (primeCRTEquiv N hN y p)
  change (∏ p, f p) - (∏ p, g p) = ∏ p, d p
  have hg : (∏ p ∈ Finset.univ.erase q, g p) = ∏ p ∈ Finset.univ.erase q, f p := by
    apply Finset.prod_congr rfl
    intro p hp
    dsimp [f,g]
    rw [he p (Finset.mem_erase.mp hp).1]
  have hd : (∏ p ∈ Finset.univ.erase q, d p) = ∏ p ∈ Finset.univ.erase q, f p := by
    apply Finset.prod_congr rfl
    intro p hp
    simp [d, f, (Finset.mem_erase.mp hp).1]
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ q),
    ← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ q),
    ← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ q), hg, hd]
  have hq : d q = f q - g q := by simp [d,f,g,Matrix.sub_apply]
  rw [hq]
  ring

/-- If each local positive matrix is bounded above by identity, their
physical tensor product is also bounded above by identity. -/
theorem physicalTensorOperator_defect_posSemidef (N : ℕ) (hN : 0 < N)
    (A : (p : N.primeFactors) → RegisterMatrix (primeRegisterDim N p))
    (hA : ∀ p, (A p).PosSemidef) (hD : ∀ p, (1 - A p).PosSemidef) :
    (1 - physicalTensorOperator N hN A).PosSemidef := by
  classical
  let F (s : Finset N.primeFactors) (p : N.primeFactors) :
      RegisterMatrix (primeRegisterDim N p) := if p ∈ s then A p else 1
  have hF (s : Finset N.primeFactors) :
      (1 - physicalTensorOperator N hN (F s)).PosSemidef := by
    induction s using Finset.induction_on with
    | empty =>
      have he : F ∅ = (fun p : N.primeFactors => (1 : RegisterMatrix (primeRegisterDim N p))) := by
        funext p
        simp [F]
      rw [he, physicalTensorOperator_one, sub_self]
      exact Matrix.PosSemidef.zero
    | @insert q s hq ih =>
      have he : ∀ p, p ≠ q → F s p = F (insert q s) p := by
        intro p hp
        simp [F, hp]
      have hp : (physicalTensorOperator N hN (F s) -
          physicalTensorOperator N hN (F (insert q s))).PosSemidef := by
        rw [physicalTensorOperator_sub_single N hN _ _ q he]
        apply physicalTensorOperator_posSemidef
        intro p
        by_cases hp : p = q
        · subst p
          simp only [if_pos rfl]
          simpa [F, hq] using hD q
        · rw [if_neg hp]
          unfold F
          split
          · exact hA p
          · exact Matrix.PosSemidef.one
      have hh := ih.add hp
      rwa [sub_add_sub_cancel] at hh
  have he : F Finset.univ = A := by
    funext p
    simp [F]
  rw [← he]
  exact hF Finset.univ

/-- Full tensor contraction, including entangled input vectors. -/
theorem physicalTensorOperator_contraction (N : ℕ) (hN : 0 < N)
    (A : (p : N.primeFactors) → RegisterMatrix (primeRegisterDim N p))
    (hA : ∀ p, registerContraction (primeRegisterDim N p) (A p)) :
    registerContraction N (physicalTensorOperator N hN A) := by
  apply (registerContraction_iff_posSemidef _ _).mpr
  rw [physicalTensorOperator_adjoint, physicalTensorOperator_mul]
  apply physicalTensorOperator_defect_posSemidef
  · intro p
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · intro p
    exact (registerContraction_iff_posSemidef _ _).mp (hA p)

theorem globalCorrelationOperator_contraction (N : ℕ) (hN : 0 < N) (n : ℕ) :
    registerContraction N (globalCorrelationOperator N hN n) := by
  unfold globalCorrelationOperator
  apply physicalTensorOperator_contraction
  intro p
  unfold correlationLocalFactor
  split
  · exact registerContraction_one _
  · exact primeCorrelationOperator_contraction _ _ _
      (Nat.prime_of_mem_primeFactors p.property).pos

theorem globalCoherenceTransition_contraction (N : ℕ) (hN : 0 < N)
    (n : ℕ) (hn : 0 < n) (hd : n ∣ N) (a : Fin N) :
    registerContraction N (globalCoherenceTransition N hN n a) := by
  unfold globalCoherenceTransition
  apply physicalTensorOperator_contraction
  intro p
  unfold coherenceLocalFactor
  split
  · exact registerContraction_one _
  · exact primeCoherenceOperator_contraction _ _ _
      (Nat.prime_of_mem_primeFactors p.property)
      (((Nat.factorization_le_iff_dvd hn.ne' hN.ne').mpr hd) p) _

theorem globalCoherenceObservable_contraction (N : ℕ) (hN : 0 < N)
    (n : ℕ) (hn : 0 < n) (hd : n ∣ N) (a : Fin N) :
    registerContraction N (globalCoherenceObservable N hN n a) := by
  unfold globalCoherenceObservable
  apply registerContraction_average
  · exact globalCoherenceTransition_contraction N hN n hn hd a
  · exact registerContraction_adjoint _ _
      (globalCoherenceTransition_contraction N hN n hn hd a)

end TensorContractions

/-! ## Arithmetic support of the physical global matrix elements -/

theorem factorization_zero_outside_register (N d p : ℕ) (hN : 0 < N)
    (hd : 0 < d) (hdN : d ∣ N) (hp : p ∉ N.primeFactors) :
    d.factorization p = 0 := by
  have hzero : N.factorization p = 0 := by
    by_contra hn
    have hm : p ∈ N.factorization.support := Finsupp.mem_support_iff.mpr hn
    rw [Nat.support_factorization] at hm
    exact hp hm
  have hle := ((Nat.factorization_le_iff_dvd hd.ne' hN.ne').mpr hdN) p
  omega

theorem sectorPeriod_dvd_iff_exponents (N : ℕ) (hN : 0 < N)
    (n : ℕ) (hn : 0 < n) (hd : n ∣ N) (k : SectorLabels N) :
    n ∣ sectorPeriod N k ↔ ∀ p : N.primeFactors, n.factorization p ≤ (k p).val := by
  obtain ⟨l, hl⟩ := sectorPeriod_exists_of_dvd N hN n hd
  rw [← hl, sectorPeriod_dvd_iff_labels]
  simp only [sectorPeriod_factorization]

/-- Diagonal correlation multiplier before the arithmetic sum over
the retained physical periods. -/
noncomputable def sectorCorrelationWeight (N n : ℕ) (k : SectorLabels N) : ℂ :=
  ∏ p : N.primeFactors,
    if n.factorization p = 0 then 1
    else (ArithmeticFunction.moebius ((p : ℕ)^(k p).val) : ℂ) /
      (Nat.totient ((p : ℕ)^(k p).val) : ℂ)

theorem globalCorrelationOperator_period_support (N : ℕ) (hN : 0 < N)
    (n : ℕ) (hn : 0 < n) (hd : n ∣ N) (j k : SectorLabels N) (a : Fin N) :
    ketPair N (globalProductKet N hN j a)
      (globalCorrelationOperator N hN n *ᵥ globalProductKet N hN k a) =
      if j = k ∧ n ∣ sectorPeriod N k then sectorCorrelationWeight N n k else 0 := by
  classical
  rw [globalCorrelationOperator_compression]
  by_cases hj : j = k
  · subst j
    by_cases h : n ∣ sectorPeriod N k
    · rw [if_pos ⟨rfl, h⟩]
      unfold sectorCorrelationWeight
      apply Finset.prod_congr rfl
      intro p _
      have hp := (sectorPeriod_dvd_iff_exponents N hN n hn hd k).mp h p
      by_cases h0 : n.factorization p = 0 <;> simp [h0, hp]
    · rw [if_neg (fun hh => h hh.2)]
      have hex : ∃ p : N.primeFactors, ¬ n.factorization p ≤ (k p).val := by
        by_contra! hh
        exact h ((sectorPeriod_dvd_iff_exponents N hN n hn hd k).mpr hh)
      obtain ⟨p,hp⟩ := hex
      have h0 : n.factorization p ≠ 0 := by omega
      apply Finset.prod_eq_zero (Finset.mem_univ p)
      simp [h0,hp]
  · rw [if_neg (fun h => hj h.1)]
    have hex : ∃ p, j p ≠ k p := by
      by_contra! hh
      exact hj (funext hh)
    obtain ⟨p,hp⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ p)
    by_cases h0 : n.factorization p = 0 <;> simp [h0,hp]

/-- The nonzero transition can only remove the selected prime powers
from a period whose complementary factor is coprime to n. -/
def sectorTransitionCompatible (N n : ℕ) (j k : SectorLabels N) : Prop :=
  ∀ p : N.primeFactors,
    if n.factorization p = 0 then j p = k p
    else (j p).val = 0 ∧ n.factorization p = (k p).val

theorem sectorTransitionCompatible_iff (N : ℕ) (hN : 0 < N)
    (n : ℕ) (hn : 0 < n) (hd : n ∣ N) (j k : SectorLabels N) :
    sectorTransitionCompatible N n j k ↔
      sectorPeriod N k = n * sectorPeriod N j ∧ (sectorPeriod N j).Coprime n := by
  classical
  constructor
  · intro h
    have hcop : (sectorPeriod N j).Coprime n := by
      by_contra hc
      obtain ⟨p,hp,hpj,hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      let q : N.primeFactors := ⟨p, hp.mem_primeFactors (hpn.trans hd) hN.ne'⟩
      have hne : n.factorization p ≠ 0 := by
        intro hz
        rcases (Nat.factorization_eq_zero_iff n p).mp hz with hh | hh | hh
        · exact hh hp
        · exact hh hpn
        · exact hn.ne' hh
      have hq := h q
      change (if n.factorization p = 0 then j q = k q
        else (j q).val = 0 ∧ n.factorization p = (k q).val) at hq
      rw [if_neg hne] at hq
      have hj0 : (sectorPeriod N j).factorization p = 0 :=
        (sectorPeriod_factorization N j q).trans hq.1
      rcases (Nat.factorization_eq_zero_iff (sectorPeriod N j) p).mp hj0 with hh | hh | hh
      · exact hh hp
      · exact hh hpj
      · exact (sectorPeriod_pos N j).ne' hh
    refine ⟨?_, hcop⟩
    apply Nat.eq_of_factorization_eq (sectorPeriod_pos N k).ne'
      (mul_ne_zero hn.ne' (sectorPeriod_pos N j).ne')
    intro p
    rw [Nat.factorization_mul hn.ne' (sectorPeriod_pos N j).ne', Finsupp.add_apply]
    by_cases hp : p ∈ N.primeFactors
    · let q : N.primeFactors := ⟨p,hp⟩
      have hj := sectorPeriod_factorization N j q
      have hk := sectorPeriod_factorization N k q
      change (sectorPeriod N j).factorization p = (j q).val at hj
      change (sectorPeriod N k).factorization p = (k q).val at hk
      rw [hj,hk]
      have hq := h q
      change (if n.factorization p = 0 then j q = k q
        else (j q).val = 0 ∧ n.factorization p = (k q).val) at hq
      by_cases h0 : n.factorization p = 0
      · rw [if_pos h0] at hq
        rw [h0, hq, zero_add]
      · rw [if_neg h0] at hq
        omega
    · rw [factorization_zero_outside_register N _ p hN (sectorPeriod_pos N k)
          (sectorPeriod_dvd N hN k) hp,
        factorization_zero_outside_register N _ p hN hn hd hp,
        factorization_zero_outside_register N _ p hN (sectorPeriod_pos N j)
          (sectorPeriod_dvd N hN j) hp, zero_add]
  · rintro ⟨he,hc⟩ p
    have hj := sectorPeriod_factorization N j p
    have hk := sectorPeriod_factorization N k p
    have hsum : (k p).val = n.factorization p + (j p).val := by
      rw [he, Nat.factorization_mul hn.ne' (sectorPeriod_pos N j).ne',
        Finsupp.add_apply, hj] at hk
      exact hk.symm
    by_cases h0 : n.factorization p = 0
    · rw [if_pos h0]
      apply Fin.ext
      omega
    · rw [if_neg h0]
      have hpn := Nat.dvd_of_factorization_pos h0
      have hj0 : (j p).val = 0 := by
        by_contra hjne
        have hne : (sectorPeriod N j).factorization p ≠ 0 := by
          rw [hj]
          exact hjne
        exact (Nat.Prime.not_coprime_iff_dvd.mpr
          ⟨p, Nat.prime_of_mem_primeFactors p.property,
            Nat.dvd_of_factorization_pos hne, hpn⟩) hc
      exact ⟨hj0, by omega⟩

/-- The transition weight does not depend on the complementary period. -/
noncomputable def sectorTransitionWeight (N n : ℕ) : ℂ :=
  ∏ p : N.primeFactors,
    if n.factorization p = 0 then 1
    else (ArithmeticFunction.moebius ((p : ℕ)^n.factorization p) : ℂ) /
      (Nat.totient ((p : ℕ)^n.factorization p) : ℂ)

theorem globalCoherenceTransition_period_support (N : ℕ) (hN : 0 < N)
    (n : ℕ) (hn : 0 < n) (hd : n ∣ N) (j k : SectorLabels N) (a : Fin N) :
    ketPair N (globalProductKet N hN j a)
      (globalCoherenceTransition N hN n a *ᵥ globalProductKet N hN k a) =
      if sectorPeriod N k = n * sectorPeriod N j ∧ (sectorPeriod N j).Coprime n
      then sectorTransitionWeight N n else 0 := by
  classical
  rw [globalCoherenceTransition_compression N hN n hn hd]
  have hs := sectorTransitionCompatible_iff N hN n hn hd j k
  by_cases h : sectorTransitionCompatible N n j k
  · rw [if_pos (hs.mp h)]
    unfold sectorTransitionWeight
    apply Finset.prod_congr rfl
    intro p _
    have hp := h p
    by_cases h0 : n.factorization p = 0
    · simp [h0] at hp
      simp [h0,hp]
    · simp only [if_neg h0] at hp
      simp only [if_neg h0, if_pos hp]
      rw [hp.2]
  · rw [if_neg (fun hh => h (hs.mpr hh))]
    have hex : ∃ p : N.primeFactors,
        ¬ (if n.factorization p = 0 then j p = k p
          else (j p).val = 0 ∧ n.factorization p = (k p).val) := by
      by_contra! hh
      exact h hh
    obtain ⟨p,hp⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ p)
    by_cases h0 : n.factorization p = 0
    · simp only [if_pos h0] at hp
      simp [h0,hp]
    · simp only [if_neg h0] at hp
      simp only [if_neg h0, if_neg hp]

/-! ## Expectation expansion of the genuine normalized state -/

theorem ketPair_sum_left (N : ℕ) {ι : Type*} (s : Finset ι)
    (u : ι → Fin N → ℂ) (v : Fin N → ℂ) :
    ketPair N (∑ i ∈ s, u i) v = ∑ i ∈ s, ketPair N (u i) v := by
  classical
  simp only [ketPair_apply, Finset.sum_apply, star_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem ketPair_sum_right (N : ℕ) {ι : Type*} (s : Finset ι)
    (u : Fin N → ℂ) (v : ι → Fin N → ℂ) :
    ketPair N u (∑ i ∈ s, v i) = ∑ i ∈ s, ketPair N u (v i) := by
  classical
  simp only [ketPair_apply, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

noncomputable def cutoffSectorAmplitude (B : ℕ) (k : SectorLabels (cutoffDimension B)) : ℝ :=
  Real.sqrt ((Nat.totient (sectorPeriod (cutoffDimension B) k) : ℝ)/
    (cutoffTotientWeight B : ℝ))

theorem cutoffSectorAmplitude_sq (B : ℕ) (k : SectorLabels (cutoffDimension B)) :
    (cutoffSectorAmplitude B k : ℂ)^2 =
      (Nat.totient (sectorPeriod (cutoffDimension B) k) : ℂ)/
        (cutoffTotientWeight B : ℂ) := by
  rw [← Complex.ofReal_pow]
  unfold cutoffSectorAmplitude
  rw [Real.sq_sqrt (by positivity), Complex.ofReal_div]
  simp

/-- Expansion of the expectation of an arbitrary physical operator,
obtained from the verified state rather than a newly assigned state. -/
theorem cutoffState_expectation_expand (B : ℕ) (hB : 0 < B)
    (A : RegisterMatrix (cutoffDimension B)) :
    ketPair (cutoffDimension B) (cutoffState B) (A *ᵥ cutoffState B) =
      ∑ j ∈ cutoffSectorLabels B, ∑ k ∈ cutoffSectorLabels B,
        ((cutoffSectorAmplitude B j : ℂ)*(cutoffSectorAmplitude B k : ℂ)) *
          ketPair (cutoffDimension B)
            (globalProductKet (cutoffDimension B) (cutoffDimension_pos B) j
              ⟨0, cutoffDimension_pos B⟩)
            (A *ᵥ globalProductKet (cutoffDimension B) (cutoffDimension_pos B) k
              ⟨0, cutoffDimension_pos B⟩) := by
  classical
  have hs : cutoffState B = ∑ k ∈ cutoffSectorLabels B,
      (cutoffSectorAmplitude B k : ℂ) •
        globalProductKet (cutoffDimension B) (cutoffDimension_pos B) k
          ⟨0, cutoffDimension_pos B⟩ := cutoffState_tensor_expansion B hB
  rw [hs, Matrix.mulVec_sum, ketPair_sum_left]
  apply Finset.sum_congr rfl
  intro j _
  rw [ketPair_sum_right]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mulVec_smul, ketPair_real_smul]

/-- The diagonal correlation expectation reduces to a single weighted
sum over the actual retained sectors. -/
theorem cutoffCorrelation_expectation_sum (B n : ℕ) (hB : 0 < B)
    (hn : 0 < n) (hnB : n ≤ B) :
    ketPair (cutoffDimension B) (cutoffState B)
      (globalCorrelationOperator (cutoffDimension B) (cutoffDimension_pos B) n *ᵥ cutoffState B) =
      ∑ j ∈ cutoffSectorLabels B,
        if n ∣ sectorPeriod (cutoffDimension B) j then
          ((Nat.totient (sectorPeriod (cutoffDimension B) j) : ℂ)/
            (cutoffTotientWeight B : ℂ)) * sectorCorrelationWeight (cutoffDimension B) n j
        else 0 := by
  classical
  rw [cutoffState_expectation_expand B hB]
  apply Finset.sum_congr rfl
  intro j hj
  calc
    _ = ((cutoffSectorAmplitude B j : ℂ)*(cutoffSectorAmplitude B j : ℂ)) *
        ketPair (cutoffDimension B)
          (globalProductKet (cutoffDimension B) (cutoffDimension_pos B) j ⟨0, cutoffDimension_pos B⟩)
          (globalCorrelationOperator (cutoffDimension B) (cutoffDimension_pos B) n *ᵥ
            globalProductKet (cutoffDimension B) (cutoffDimension_pos B) j ⟨0, cutoffDimension_pos B⟩) := by
      apply Finset.sum_eq_single_of_mem j hj
      intro k _ hkj
      rw [globalCorrelationOperator_period_support _ _ n hn (dvd_cutoffDimension B n hn hnB)]
      rw [if_neg (fun h => hkj h.1.symm), mul_zero]
    _ = _ := by
      rw [globalCorrelationOperator_period_support _ _ n hn (dvd_cutoffDimension B n hn hnB)]
      by_cases hd : n ∣ sectorPeriod (cutoffDimension B) j
      · rw [if_pos ⟨rfl, hd⟩, if_pos hd, ← pow_two, cutoffSectorAmplitude_sq]
      · rw [if_neg (fun h => hd h.2), if_neg hd, mul_zero]

/-! ## Multiplicative evaluation of the physical correlation weights -/

theorem sectorPeriod_moebius (N : ℕ) (k : SectorLabels N) :
    ArithmeticFunction.moebius (sectorPeriod N k) =
      ∏ p : N.primeFactors, ArithmeticFunction.moebius ((p : ℕ)^(k p).val) := by
  classical
  have hh (s : Finset N.primeFactors) :
      ArithmeticFunction.moebius (∏ p ∈ s, (p : ℕ)^(k p).val) =
        ∏ p ∈ s, ArithmeticFunction.moebius ((p : ℕ)^(k p).val) := by
    induction s using Finset.induction_on with
    | empty => simp [ArithmeticFunction.moebius_apply_one]
    | @insert p s hp ih =>
      have hc : ((p : ℕ)^(k p).val).Coprime (∏ q ∈ s, (q : ℕ)^(k q).val) :=
        Nat.coprime_prod_right_iff.mpr (fun q hq =>
          sectorPeriod_factors_pairwise N k (fun h => hp (h ▸ hq)))
      simp only [Finset.prod_insert hp,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc, ih]
  rw [sectorPeriod_eq]
  exact hh Finset.univ

theorem divisorTotient_primeProduct (N d : ℕ) (hN : 0 < N) (hd : d ∣ N) :
    (Nat.totient d : ℂ) =
      ∏ p : N.primeFactors, (Nat.totient ((p : ℕ)^d.factorization p) : ℂ) := by
  obtain ⟨k,hk⟩ := sectorPeriod_exists_of_dvd N hN d hd
  rw [← hk]
  simp_rw [sectorPeriod_factorization]
  exact_mod_cast sectorPeriod_totient N k

theorem divisorMoebius_primeProduct (N d : ℕ) (hN : 0 < N) (hd : d ∣ N) :
    (ArithmeticFunction.moebius d : ℂ) =
      ∏ p : N.primeFactors, (ArithmeticFunction.moebius ((p : ℕ)^d.factorization p) : ℂ) := by
  obtain ⟨k,hk⟩ := sectorPeriod_exists_of_dvd N hN d hd
  rw [← hk]
  simp_rw [sectorPeriod_factorization]
  exact_mod_cast sectorPeriod_moebius N k

theorem primeTotient_cast_ne_zero (p e : ℕ) (hp : p.Prime) :
    (Nat.totient (p^e) : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.totient_pos.mpr (pow_pos hp.pos e)).ne'

/-- The selected transition's multiplier is the Möbius/totient ratio
of the actual integer n, not of its complementary period. -/
theorem sectorTransitionWeight_eq (N n : ℕ) (hN : 0 < N) (hd : n ∣ N) :
    sectorTransitionWeight N n =
      (ArithmeticFunction.moebius n : ℂ)/(Nat.totient n : ℂ) := by
  classical
  rw [divisorMoebius_primeProduct N n hN hd, divisorTotient_primeProduct N n hN hd,
    ← Finset.prod_div_distrib]
  unfold sectorTransitionWeight
  apply Finset.prod_congr rfl
  intro p _
  by_cases he : n.factorization p = 0
  · simp [he, ArithmeticFunction.moebius_apply_one]
  · rw [if_neg he]

/-- At each retained period d=n*m, the totient multiplicity cancels
the selected translation denominators. A shared prime of n and m
forces a vanishing local Möbius factor. -/
theorem sectorCorrelationWeight_mul_totient (N n m : ℕ) (hN : 0 < N)
    (hn : 0 < n) (hm : 0 < m) (k : SectorLabels N)
    (he : sectorPeriod N k = n*m) :
    (Nat.totient (sectorPeriod N k) : ℂ) * sectorCorrelationWeight N n k =
      if m.Coprime n then (ArithmeticFunction.moebius n : ℂ)*(Nat.totient m : ℂ) else 0 := by
  classical
  have hd : n*m ∣ N := he ▸ sectorPeriod_dvd N hN k
  have hnd : n ∣ N := (dvd_mul_right n m).trans hd
  have hmd : m ∣ N := (dvd_mul_left m n).trans hd
  have hsum (p : N.primeFactors) :
      (k p).val = n.factorization p + m.factorization p := by
    rw [← sectorPeriod_factorization N k p, he,
      Nat.factorization_mul hn.ne' hm.ne', Finsupp.add_apply]
  have ht : (Nat.totient (sectorPeriod N k) : ℂ) =
      ∏ p : N.primeFactors, (Nat.totient ((p : ℕ)^(k p).val) : ℂ) := by
    exact_mod_cast sectorPeriod_totient N k
  rw [ht]
  unfold sectorCorrelationWeight
  rw [← Finset.prod_mul_distrib]
  by_cases hc : m.Coprime n
  · rw [if_pos hc, divisorMoebius_primeProduct N n hN hnd,
      divisorTotient_primeProduct N m hN hmd, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    have hp := Nat.prime_of_mem_primeFactors p.property
    by_cases h0 : n.factorization p = 0
    · rw [if_pos h0, hsum, h0, zero_add, pow_zero,
        ArithmeticFunction.moebius_apply_one]
      simp
    · have hm0 : m.factorization p = 0 := by
        by_contra hmne
        exact (Nat.Prime.not_coprime_iff_dvd.mpr
          ⟨p, hp, Nat.dvd_of_factorization_pos hmne, Nat.dvd_of_factorization_pos h0⟩) hc
      rw [if_neg h0, hsum, hm0, add_zero, pow_zero]
      simp only [Nat.totient_one, Nat.cast_one, mul_one]
      have ht0 := primeTotient_cast_ne_zero (p : ℕ) (n.factorization p) hp
      field_simp [ht0]
  · rw [if_neg hc]
    obtain ⟨p,hp,hpm,hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    let q : N.primeFactors := ⟨p, hp.mem_primeFactors (hpn.trans hnd) hN.ne'⟩
    have hne (d : ℕ) (hd : 0 < d) (hpd : p ∣ d) : d.factorization p ≠ 0 := by
      intro hz
      rcases (Nat.factorization_eq_zero_iff d p).mp hz with hh | hh | hh
      · exact hh hp
      · exact hh hpd
      · exact hd.ne' hh
    have hn0 : n.factorization q ≠ 0 := hne n hn hpn
    have hm0 : m.factorization q ≠ 0 := hne m hm hpm
    have hk2 : 2 ≤ (k q).val := by
      have hh := hsum q
      omega
    apply Finset.prod_eq_zero (Finset.mem_univ q)
    rw [if_neg hn0, ArithmeticFunction.moebius_apply_prime_pow hp (by omega : (k q).val ≠ 0),
      if_neg (by omega : (k q).val ≠ 1)]
    simp

/-- The diagonal correlation summand, expressed directly in terms of
the arithmetic period and its quotient by n. -/
theorem cutoffCorrelation_summand (B n : ℕ) (hB : 0 < B) (hn : 0 < n)
    (k : SectorLabels (cutoffDimension B))
    (hd : n ∣ sectorPeriod (cutoffDimension B) k) :
    ((Nat.totient (sectorPeriod (cutoffDimension B) k) : ℂ)/(cutoffTotientWeight B : ℂ)) *
      sectorCorrelationWeight (cutoffDimension B) n k =
      if (sectorPeriod (cutoffDimension B) k / n).Coprime n then
        (ArithmeticFunction.moebius n : ℂ) *
          (Nat.totient (sectorPeriod (cutoffDimension B) k / n) : ℂ) /
          (cutoffTotientWeight B : ℂ) else 0 := by
  let m := sectorPeriod (cutoffDimension B) k / n
  have he : sectorPeriod (cutoffDimension B) k = n*m := (Nat.mul_div_cancel' hd).symm
  have hm : 0 < m := by
    change 0 < sectorPeriod (cutoffDimension B) k / n
    exact Nat.div_pos (Nat.le_of_dvd (sectorPeriod_pos _ k) hd) hn
  have hw := sectorCorrelationWeight_mul_totient (cutoffDimension B) n m
    (cutoffDimension_pos B) hn hm k he
  change _ = if m.Coprime n then
    (ArithmeticFunction.moebius n : ℂ) * (Nat.totient m : ℂ) /
      (cutoffTotientWeight B : ℂ) else 0
  calc
    _ = ((Nat.totient (sectorPeriod (cutoffDimension B) k) : ℂ) *
        sectorCorrelationWeight (cutoffDimension B) n k) / (cutoffTotientWeight B : ℂ) := by ring
    _ = _ := by
      rw [hw]
      by_cases hc : m.Coprime n
      · simp only [if_pos hc]
      · simp only [if_neg hc, zero_div]

/-- Finite correlation identity for the physical cutoff state.
The restricted totient sum is written out to keep the register module
independent of the classical arithmetic research module. -/
theorem cutoffCorrelation_expectation_exact (B n : ℕ) (hB : 0 < B)
    (hn : 0 < n) (hnB : n ≤ B) :
    ketPair (cutoffDimension B) (cutoffState B)
      (globalCorrelationOperator (cutoffDimension B) (cutoffDimension_pos B) n *ᵥ cutoffState B) =
      (ArithmeticFunction.moebius n : ℂ) *
        (∑ m ∈ Finset.Icc 1 (B/n), if m.Coprime n then (Nat.totient m : ℂ) else 0) /
        (cutoffTotientWeight B : ℂ) := by
  classical
  let f (d : ℕ) : ℂ := if n ∣ d then
    (if (d/n).Coprime n then (ArithmeticFunction.moebius n : ℂ) *
      (Nat.totient (d/n) : ℂ)/(cutoffTotientWeight B : ℂ) else 0) else 0
  rw [cutoffCorrelation_expectation_sum B n hB hn hnB]
  calc
    _ = ∑ k ∈ cutoffSectorLabels B, f (sectorPeriod (cutoffDimension B) k) := by
      apply Finset.sum_congr rfl
      intro k _
      unfold f
      by_cases hd : n ∣ sectorPeriod (cutoffDimension B) k
      · simp only [if_pos hd]
        exact cutoffCorrelation_summand B n hB hn k hd
      · simp only [if_neg hd]
    _ = ∑ d ∈ Finset.Icc 1 B, f d := by
      rw [← Finset.sum_coe_sort (cutoffSectorLabels B), ← Finset.sum_coe_sort (Finset.Icc 1 B)]
      exact Fintype.sum_equiv (cutoffSectorEquiv B) _ _
        (fun k => congrArg f (cutoffSectorEquiv_apply B k).symm)
    _ = ∑ d ∈ (Finset.Icc 1 B).filter (fun d => n ∣ d),
          if (d/n).Coprime n then (ArithmeticFunction.moebius n : ℂ) *
            (Nat.totient (d/n) : ℂ)/(cutoffTotientWeight B : ℂ) else 0 := by
      rw [Finset.sum_filter]
    _ = ∑ m ∈ Finset.Icc 1 (B/n), if m.Coprime n then
          (ArithmeticFunction.moebius n : ℂ)*(Nat.totient m : ℂ)/
            (cutoffTotientWeight B : ℂ) else 0 := by
      symm
      refine Finset.sum_bij' (fun m _ => n*m) (fun d _ => d/n) ?_ ?_ ?_ ?_ ?_
      · intro m hm
        have hm' := Finset.mem_Icc.mp hm
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ⟨m,rfl⟩⟩
        · exact Nat.mul_pos hn (by omega)
        · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hn).mp hm'.2
      · intro d hd
        obtain ⟨hd', hdvd⟩ := Finset.mem_filter.mp hd
        have hd'' := Finset.mem_Icc.mp hd'
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hn,
          Nat.div_le_div_right hd''.2⟩
      · intro m _
        exact Nat.mul_div_cancel_left m hn
      · intro d hd
        exact Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2
      · intro m _
        rw [Nat.mul_div_cancel_left m hn]
    _ = _ := by
      rw [Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro m _
      by_cases hc : m.Coprime n
      · simp only [if_pos hc, mul_ite, mul_zero]
      · simp only [if_neg hc, mul_ite, mul_zero, zero_div]

/-! ## Exact finite coherence expectation -/

theorem cutoffSector_sum_period_complex (B : ℕ) (f : ℕ → ℂ) :
    (∑ k ∈ cutoffSectorLabels B, f (sectorPeriod (cutoffDimension B) k)) =
      ∑ d ∈ Finset.Icc 1 B, f d := by
  classical
  rw [← Finset.sum_coe_sort (cutoffSectorLabels B), ← Finset.sum_coe_sort (Finset.Icc 1 B)]
  exact Fintype.sum_equiv (cutoffSectorEquiv B) _ _
    (fun k => congrArg f (cutoffSectorEquiv_apply B k).symm)

noncomputable def cutoffPeriodAmplitude (B d : ℕ) : ℝ :=
  Real.sqrt ((Nat.totient d : ℝ)/(cutoffTotientWeight B : ℝ))

theorem cutoffPeriodAmplitude_sq (B d : ℕ) :
    (cutoffPeriodAmplitude B d : ℂ)^2 =
      (Nat.totient d : ℂ)/(cutoffTotientWeight B : ℂ) := by
  rw [← Complex.ofReal_pow]
  unfold cutoffPeriodAmplitude
  rw [Real.sq_sqrt (by positivity), Complex.ofReal_div]
  simp

theorem cutoffPeriodAmplitude_mul_coprime (B n m : ℕ) (hc : m.Coprime n) :
    cutoffPeriodAmplitude B (n*m) =
      Real.sqrt (Nat.totient n : ℝ) * cutoffPeriodAmplitude B m := by
  unfold cutoffPeriodAmplitude
  have he : (Nat.totient (n*m) : ℝ) =
      (Nat.totient n : ℝ)*(Nat.totient m : ℝ) := by
    exact_mod_cast Nat.totient_mul hc.symm
  rw [he, mul_div_assoc, Real.sqrt_mul (by positivity : 0 ≤ (Nat.totient n : ℝ))]

theorem sqrtTotient_cast_sq (n : ℕ) :
    (Real.sqrt (Nat.totient n : ℝ) : ℂ)^2 = (Nat.totient n : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  simp

theorem sqrtTotient_cast_ne_zero (n : ℕ) (hn : 0 < n) :
    (Real.sqrt (Nat.totient n : ℝ) : ℂ) ≠ 0 := by
  have hp : 0 < (Nat.totient n : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hn
  exact_mod_cast (Real.sqrt_pos.mpr hp).ne'

/-- The two amplitudes linked by the transition have an exact ratio
given by the square root of the totient of n. -/
theorem cutoffCoherence_period_summand (B n m : ℕ) (hB : 0 < B)
    (hn : 0 < n) (hc : m.Coprime n) :
    ((cutoffPeriodAmplitude B m : ℂ)*(cutoffPeriodAmplitude B (n*m) : ℂ)) *
      ((ArithmeticFunction.moebius n : ℂ)/(Nat.totient n : ℂ)) =
    (ArithmeticFunction.moebius n : ℂ)*(Nat.totient m : ℂ) /
      ((Real.sqrt (Nat.totient n : ℝ) : ℂ)*(cutoffTotientWeight B : ℂ)) := by
  rw [cutoffPeriodAmplitude_mul_coprime B n m hc, Complex.ofReal_mul,
    ← sqrtTotient_cast_sq n]
  have hs := sqrtTotient_cast_ne_zero n hn
  have hD : (cutoffTotientWeight B : ℂ) ≠ 0 := by
    exact_mod_cast (cutoffTotientWeight_pos B hB).ne'
  calc
    _ = (cutoffPeriodAmplitude B m : ℂ)^2 *
        (ArithmeticFunction.moebius n : ℂ)/(Real.sqrt (Nat.totient n : ℝ) : ℂ) := by
      field_simp [hs] <;> ring
    _ = _ := by
      rw [cutoffPeriodAmplitude_sq]
      field_simp [hs,hD] <;> ring

/-- Reindex the expectation of the actual transition matrix by the
physical periods. No coherence amplitudes are assigned independently. -/
theorem cutoffCoherenceTransition_expectation_double (B n : ℕ) (hB : 0 < B)
    (hn : 0 < n) (hnB : n ≤ B) :
    ketPair (cutoffDimension B) (cutoffState B)
      (globalCoherenceTransition (cutoffDimension B) (cutoffDimension_pos B) n
        ⟨0, cutoffDimension_pos B⟩ *ᵥ cutoffState B) =
      ∑ m ∈ Finset.Icc 1 B, ∑ d ∈ Finset.Icc 1 B,
        if d = n*m ∧ m.Coprime n then
          ((cutoffPeriodAmplitude B m : ℂ)*(cutoffPeriodAmplitude B d : ℂ)) *
            ((ArithmeticFunction.moebius n : ℂ)/(Nat.totient n : ℂ)) else 0 := by
  classical
  let f (m d : ℕ) : ℂ := if d = n*m ∧ m.Coprime n then
    ((cutoffPeriodAmplitude B m : ℂ)*(cutoffPeriodAmplitude B d : ℂ)) *
      ((ArithmeticFunction.moebius n : ℂ)/(Nat.totient n : ℂ)) else 0
  rw [cutoffState_expectation_expand B hB]
  calc
    _ = ∑ j ∈ cutoffSectorLabels B, ∑ k ∈ cutoffSectorLabels B,
        f (sectorPeriod (cutoffDimension B) j) (sectorPeriod (cutoffDimension B) k) := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rw [globalCoherenceTransition_period_support _ _ n hn (dvd_cutoffDimension B n hn hnB),
        sectorTransitionWeight_eq (cutoffDimension B) n (cutoffDimension_pos B)
          (dvd_cutoffDimension B n hn hnB)]
      unfold f cutoffPeriodAmplitude cutoffSectorAmplitude
      by_cases he : sectorPeriod (cutoffDimension B) k =
          n * sectorPeriod (cutoffDimension B) j ∧
          (sectorPeriod (cutoffDimension B) j).Coprime n
      · simp only [if_pos he]
      · simp only [if_neg he, mul_zero]
    _ = ∑ j ∈ cutoffSectorLabels B, ∑ d ∈ Finset.Icc 1 B,
        f (sectorPeriod (cutoffDimension B) j) d := by
      apply Finset.sum_congr rfl
      intro j _
      exact cutoffSector_sum_period_complex B (f (sectorPeriod (cutoffDimension B) j))
    _ = _ := cutoffSector_sum_period_complex B (fun m => ∑ d ∈ Finset.Icc 1 B, f m d)

theorem cutoffCoherence_inner_sum (B n m : ℕ) (hB : 0 < B)
    (hn : 0 < n) (hm : 0 < m) :
    (∑ d ∈ Finset.Icc 1 B,
      if d = n*m ∧ m.Coprime n then
        ((cutoffPeriodAmplitude B m : ℂ)*(cutoffPeriodAmplitude B d : ℂ)) *
          ((ArithmeticFunction.moebius n : ℂ)/(Nat.totient n : ℂ)) else 0) =
    if n*m ≤ B ∧ m.Coprime n then
      (ArithmeticFunction.moebius n : ℂ)*(Nat.totient m : ℂ) /
        ((Real.sqrt (Nat.totient n : ℝ) : ℂ)*(cutoffTotientWeight B : ℂ)) else 0 := by
  classical
  by_cases h : n*m ≤ B ∧ m.Coprime n
  · rw [if_pos h]
    rw [Finset.sum_eq_single_of_mem (n*m)
      (Finset.mem_Icc.mpr ⟨Nat.mul_pos hn hm, h.1⟩)]
    · rw [if_pos ⟨rfl,h.2⟩]
      exact cutoffCoherence_period_summand B n m hB hn h.2
    · intro d _ hd
      exact if_neg (fun he => hd he.1)
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro d hd
    have hnot : ¬ (d = n*m ∧ m.Coprime n) := by
      intro he
      have hb : d ≤ B := (Finset.mem_Icc.mp hd).2
      rw [he.1] at hb
      exact h ⟨hb, he.2⟩
    rw [if_neg hnot]

theorem cutoffCoherenceTransition_expectation_exact (B n : ℕ) (hB : 0 < B)
    (hn : 0 < n) (hnB : n ≤ B) :
    ketPair (cutoffDimension B) (cutoffState B)
      (globalCoherenceTransition (cutoffDimension B) (cutoffDimension_pos B) n
        ⟨0, cutoffDimension_pos B⟩ *ᵥ cutoffState B) =
      (ArithmeticFunction.moebius n : ℂ) *
        (∑ m ∈ Finset.Icc 1 (B/n), if m.Coprime n then (Nat.totient m : ℂ) else 0) /
        ((Real.sqrt (Nat.totient n : ℝ) : ℂ)*(cutoffTotientWeight B : ℂ)) := by
  classical
  rw [cutoffCoherenceTransition_expectation_double B n hB hn hnB]
  let g (m : ℕ) : ℂ := if m.Coprime n then
    (ArithmeticFunction.moebius n : ℂ)*(Nat.totient m : ℂ) /
      ((Real.sqrt (Nat.totient n : ℝ) : ℂ)*(cutoffTotientWeight B : ℂ)) else 0
  calc
    _ = ∑ m ∈ Finset.Icc 1 B, if m ≤ B/n then g m else 0 := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [cutoffCoherence_inner_sum B n m hB hn (Finset.mem_Icc.mp hm).1]
      unfold g
      by_cases he : m ≤ B/n
      · have hb : n*m ≤ B := by
          simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hn).mp he
        by_cases hc : m.Coprime n
        · rw [if_pos ⟨hb,hc⟩, if_pos he, if_pos hc]
        · rw [if_neg (fun hh => hc hh.2), if_pos he, if_neg hc]
      · have hb : ¬ n*m ≤ B := by
          intro hh
          exact he ((Nat.le_div_iff_mul_le hn).mpr (by simpa [Nat.mul_comm] using hh))
        rw [if_neg (fun hh => hb hh.1), if_neg he]
    _ = ∑ m ∈ Finset.Icc 1 (B/n), g m := by
      rw [← Finset.sum_filter]
      have he : (Finset.Icc 1 B).filter (fun m => m ≤ B/n) = Finset.Icc 1 (B/n) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Icc]
        have hle : B/n ≤ B := Nat.div_le_self _ _
        omega
      rw [he]
    _ = _ := by
      rw [Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro m _
      unfold g
      by_cases hc : m.Coprime n
      · simp only [if_pos hc, mul_ite, mul_zero]
      · simp only [if_neg hc, mul_ite, mul_zero, zero_div]

/-- The transition expectation is real, so taking the Hermitian
average leaves its value unchanged. -/
theorem cutoffCoherenceObservable_expectation_exact (B n : ℕ) (hB : 0 < B)
    (hn : 0 < n) (hnB : n ≤ B) :
    ketPair (cutoffDimension B) (cutoffState B)
      (globalCoherenceObservable (cutoffDimension B) (cutoffDimension_pos B) n
        ⟨0, cutoffDimension_pos B⟩ *ᵥ cutoffState B) =
      (ArithmeticFunction.moebius n : ℂ) *
        (∑ m ∈ Finset.Icc 1 (B/n), if m.Coprime n then (Nat.totient m : ℂ) else 0) /
        ((Real.sqrt (Nat.totient n : ℝ) : ℂ)*(cutoffTotientWeight B : ℂ)) := by
  classical
  unfold globalCoherenceObservable
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, ketPair_smul_right, ketPair_add_right,
    ketPair_adjoint, cutoffCoherenceTransition_expectation_exact B n hB hn hnB]
  have hs : star (∑ m ∈ Finset.Icc 1 (B/n),
      if m.Coprime n then (Nat.totient m : ℂ) else 0) =
      ∑ m ∈ Finset.Icc 1 (B/n), if m.Coprime n then (Nat.totient m : ℂ) else 0 := by
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hc : m.Coprime n
    · simp only [if_pos hc, star_natCast]
    · simp only [if_neg hc, star_zero]
  have hr : star (Real.sqrt (Nat.totient n : ℝ) : ℂ) =
      (Real.sqrt (Nat.totient n : ℝ) : ℂ) := by simp
  rw [star_div₀, star_mul, star_mul, star_intCast, hs, hr, star_natCast]
  ring

/-- Exact finite relation between the two distinct physical
observables on the same state. -/
theorem cutoffCorrelation_eq_scaled_coherence (B n : ℕ) (hB : 0 < B)
    (hn : 0 < n) (hnB : n ≤ B) :
    ketPair (cutoffDimension B) (cutoffState B)
      (globalCorrelationOperator (cutoffDimension B) (cutoffDimension_pos B) n *ᵥ cutoffState B) =
      (Real.sqrt (Nat.totient n : ℝ) : ℂ) *
        ketPair (cutoffDimension B) (cutoffState B)
          (globalCoherenceObservable (cutoffDimension B) (cutoffDimension_pos B) n
            ⟨0, cutoffDimension_pos B⟩ *ᵥ cutoffState B) := by
  rw [cutoffCorrelation_expectation_exact B n hB hn hnB,
    cutoffCoherenceObservable_expectation_exact B n hB hn hnB]
  have hs := sqrtTotient_cast_ne_zero n hn
  have hD : (cutoffTotientWeight B : ℂ) ≠ 0 := by
    exact_mod_cast (cutoffTotientWeight_pos B hB).ne'
  field_simp [hs,hD] <;> ring

/-! ## Physical period dephasing and Fourier diagonal vanishing -/

theorem registerMatrix_eq_zero_of_mulVec (N : ℕ) (A : RegisterMatrix N)
    (h : ∀ v : Fin N → ℂ, A *ᵥ v = 0) : A = 0 := by
  ext i j
  have hh := congrFun (h (Pi.single j 1)) i
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply,
    Matrix.zero_apply] using hh

theorem primeSector_commutes_symmetricTranslation (p h k : ℕ) (hk : k ≤ h) :
    primeSector p h k * symmetricTranslation (p^h) =
      symmetricTranslation (p^h) * primeSector p h k := by
  unfold symmetricTranslation
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul,
    primeSector_commutes_translation p h k hk, primeSector_commutes_translationAdjoint p h k hk]

theorem primeSector_commutes_sector (p h j k : ℕ) (hp : 0 < p)
    (hj : j ≤ h) (hk : k ≤ h) :
    primeSector p h j * primeSector p h k = primeSector p h k * primeSector p h j := by
  by_cases he : j = k
  · subst j
    rfl
  · rw [primeSector_mul_of_ne p h j k hp hj hk he,
      primeSector_mul_of_ne p h k j hp hk hj (Ne.symm he)]

theorem primeSector_commutes_threshold (p h k e : ℕ) (hp : 0 < p) (hk : k ≤ h) :
    primeSector p h k * primeThreshold p h e =
      primeThreshold p h e * primeSector p h k := by
  classical
  unfold primeThreshold
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  apply primeSector_commutes_sector p h k j hp hk
  have hh := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  omega

theorem primeSector_commutes_correlation (p h k e : ℕ) (hp : 0 < p) (hk : k ≤ h) :
    primeSector p h k * primeCorrelationOperator p h e =
      primeCorrelationOperator p h e * primeSector p h k := by
  unfold primeCorrelationOperator
  rw [← Matrix.mul_assoc, primeSector_commutes_threshold p h k e hp hk,
    Matrix.mul_assoc, primeSector_commutes_symmetricTranslation p h k hk, ← Matrix.mul_assoc]

/-- Every diagonal block vanishes as an operator on the full local
register, not merely as a compression between distinguished kets. -/
theorem primeCoherenceOperator_sector_sandwich_zero (p h e k : ℕ)
    (hp : p.Prime) (he : 0 < e) (heh : e ≤ h) (hk : k ≤ h) (x : Fin (p^h)) :
    primeSector p h k * primeCoherenceOperator p h e x * primeSector p h k = 0 := by
  apply registerMatrix_eq_zero_of_mulVec
  intro v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  unfold primeCoherenceOperator
  rw [← Matrix.mulVec_mulVec, ketOuter_mulVec, Matrix.mulVec_smul]
  by_cases hk0 : k = 0
  · subst k
    have hc : symmetricTranslation (p^h) *ᵥ (primeSector p h 0 *ᵥ v) =
        primeSector p h 0 *ᵥ (symmetricTranslation (p^h) *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        primeSector_commutes_symmetricTranslation p h 0 (Nat.zero_le h)]
    rw [hc, ketPair_move_selfAdjoint _ _ _ _ (primeSector_selfAdjoint p h 0),
      primeSector_mulVec_unitKet p h 0 e hp (Nat.zero_le h) heh,
      if_neg (by omega : 0 ≠ e)]
    simp [ketPair_apply]
  · rw [primeSector_mulVec_unitKet p h k 0 hp hk (Nat.zero_le h),
      if_neg hk0, smul_zero]

theorem globalSector_commutes_correlation (N : ℕ) (hN : 0 < N)
    (n : ℕ) (k : SectorLabels N) :
    globalSector N hN k * globalCorrelationOperator N hN n =
      globalCorrelationOperator N hN n * globalSector N hN k := by
  change physicalTensorOperator N hN (fun p => primeSector (p : ℕ)
    (N.factorization p) (k p).val) * physicalTensorOperator N hN (correlationLocalFactor N n) =
    physicalTensorOperator N hN (correlationLocalFactor N n) *
      physicalTensorOperator N hN (fun p => primeSector (p : ℕ) (N.factorization p) (k p).val)
  rw [physicalTensorOperator_mul, physicalTensorOperator_mul]
  congr 1
  funext p
  have hp := Nat.prime_of_mem_primeFactors p.property
  have hk : (k p).val ≤ N.factorization p := by have := (k p).isLt; omega
  unfold correlationLocalFactor
  by_cases he : n.factorization p = 0
  · simp [he]
  · rw [if_neg he]
    exact primeSector_commutes_correlation _ _ _ _ hp.pos hk

theorem globalCoherenceTransition_sector_sandwich_zero (N : ℕ) (hN : 0 < N)
    (n : ℕ) (hn : 1 < n) (hd : n ∣ N) (k : SectorLabels N) (a : Fin N) :
    globalSector N hN k * globalCoherenceTransition N hN n a * globalSector N hN k = 0 := by
  classical
  have hn0 : 0 < n := by omega
  have hex : ∃ p : N.primeFactors, n.factorization p ≠ 0 := by
    by_contra! hh
    have he : n = 1 := by
      apply Nat.eq_of_factorization_eq hn0.ne' (by decide)
      intro p
      simp only [Nat.factorization_one, Finsupp.zero_apply]
      by_cases hp : p ∈ N.primeFactors
      · exact hh ⟨p,hp⟩
      · exact factorization_zero_outside_register N n p hN hn0 hd hp
    omega
  obtain ⟨p,hp⟩ := hex
  have he : n.factorization p ≤ N.factorization p :=
    ((Nat.factorization_le_iff_dvd hn0.ne' hN.ne').mpr hd) p
  have hk : (k p).val ≤ N.factorization p := by have := (k p).isLt; omega
  let P (q : N.primeFactors) : RegisterMatrix (primeRegisterDim N q) :=
    primeSector (q : ℕ) (N.factorization q) (k q).val
  change physicalTensorOperator N hN P *
    physicalTensorOperator N hN (coherenceLocalFactor N hN n a) *
      physicalTensorOperator N hN P = 0
  rw [physicalTensorOperator_mul, physicalTensorOperator_mul]
  have hz : P p * coherenceLocalFactor N hN n a p * P p = 0 := by
    unfold P coherenceLocalFactor
    rw [if_neg hp]
    exact primeCoherenceOperator_sector_sandwich_zero _ _ _ _
      (Nat.prime_of_mem_primeFactors p.property) (Nat.pos_of_ne_zero hp) he hk _
  unfold physicalTensorOperator
  rw [tensorMatrix_eq_zero_of_factor (primeRegisterDim N) _ p hz] <;> rfl

theorem globalCoherenceObservable_sector_sandwich_zero (N : ℕ) (hN : 0 < N)
    (n : ℕ) (hn : 1 < n) (hd : n ∣ N) (k : SectorLabels N) (a : Fin N) :
    globalSector N hN k * globalCoherenceObservable N hN n a * globalSector N hN k = 0 := by
  have hz := globalCoherenceTransition_sector_sandwich_zero N hN n hn hd k a
  have hz' : globalSector N hN k * (globalCoherenceTransition N hN n a).conjTranspose *
      globalSector N hN k = 0 := by
    have hh := congrArg (fun A : RegisterMatrix N => A.conjTranspose) hz
    simpa only [Matrix.conjTranspose_mul, globalSector_selfAdjoint,
      Matrix.conjTranspose_zero, ← Matrix.mul_assoc] using hh
  unfold globalCoherenceObservable
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, hz, hz', add_zero, smul_zero]

/-- The nonselective projective measurement of the actual exact
period, defined on arbitrary physical density matrices. -/
noncomputable def periodDephase (N : ℕ) (hN : 0 < N) (rho : RegisterMatrix N) :
    RegisterMatrix N :=
  ∑ k : SectorLabels N, globalSector N hN k * rho * globalSector N hN k

theorem trace_mul_periodDephase (N : ℕ) (hN : 0 < N)
    (A rho : RegisterMatrix N) :
    Matrix.trace (A * periodDephase N hN rho) =
      ∑ k : SectorLabels N,
        Matrix.trace ((globalSector N hN k * A * globalSector N hN k) * rho) := by
  classical
  unfold periodDephase
  rw [Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm ((A * globalSector N hN k) * rho) (globalSector N hN k)]
  simp only [Matrix.mul_assoc]

theorem periodDephase_coherence_zero (N : ℕ) (hN : 0 < N)
    (n : ℕ) (hn : 1 < n) (hd : n ∣ N) (a : Fin N) (rho : RegisterMatrix N) :
    Matrix.trace (globalCoherenceObservable N hN n a * periodDephase N hN rho) = 0 := by
  rw [trace_mul_periodDephase]
  simp only [globalCoherenceObservable_sector_sandwich_zero N hN n hn hd,
    zero_mul, Matrix.trace_zero, Finset.sum_const_zero]

theorem periodDephase_correlation_preserved (N : ℕ) (hN : 0 < N)
    (n : ℕ) (rho : RegisterMatrix N) :
    Matrix.trace (globalCorrelationOperator N hN n * periodDephase N hN rho) =
      Matrix.trace (globalCorrelationOperator N hN n * rho) := by
  classical
  rw [trace_mul_periodDephase]
  have he (k : SectorLabels N) :
      globalSector N hN k * globalCorrelationOperator N hN n * globalSector N hN k =
        globalCorrelationOperator N hN n * globalSector N hN k := by
    rw [globalSector_commutes_correlation N hN n k, Matrix.mul_assoc, globalSector_idempotent]
  simp_rw [he]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, globalSector_resolution, mul_one]

/-- The diagonal of C vanishes on any vector fixed by an exact
period projection, including every cyclic Fourier eigenvector. -/
theorem coherence_diagonal_zero_of_sector (N : ℕ) (hN : 0 < N)
    (n : ℕ) (hn : 1 < n) (hd : n ∣ N) (a : Fin N)
    (k : SectorLabels N) (v : Fin N → ℂ)
    (hv : globalSector N hN k *ᵥ v = v) :
    ketPair N v (globalCoherenceObservable N hN n a *ᵥ v) = 0 := by
  calc
    _ = ketPair N (globalSector N hN k *ᵥ v)
        (globalCoherenceObservable N hN n a *ᵥ (globalSector N hN k *ᵥ v)) := by
      rw [hv]
    _ = ketPair N v ((globalSector N hN k * globalCoherenceObservable N hN n a *
        globalSector N hN k) *ᵥ v) := by
      rw [ketPair_mulVec_left, globalSector_selfAdjoint,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = 0 := by
      rw [globalCoherenceObservable_sector_sandwich_zero N hN n hn hd, Matrix.zero_mulVec]
      simp [ketPair_apply]

theorem coherence_diagonal_zero_of_eigen (N : ℕ) (hN : 0 < N)
    (n : ℕ) (hn : 1 < n) (hd : n ∣ N) (a : Fin N)
    (v : Fin N → ℂ) (lam : ℂ)
    (hv : cyclicTranslation N *ᵥ v = lam • v) :
    ketPair N v (globalCoherenceObservable N hN n a *ᵥ v) = 0 := by
  classical
  by_cases hv0 : v = 0
  · subst v
    simp [ketPair_apply]
  obtain ⟨k,hk⟩ := sectorPeriod_exists_of_dvd N hN (orderOf lam)
    (cyclicTranslation_eigen_order_dvd N hN v lam hv0 hv)
  apply coherence_diagonal_zero_of_sector N hN n hn hd a k v
  rw [globalSector_mulVec_of_order N hN k v lam hv, if_pos hk.symm]

theorem trace_mul_ketOuter_self (N : ℕ) (A : RegisterMatrix N) (v : Fin N → ℂ) :
    Matrix.trace (A * ketOuter N v v) = ketPair N v (A *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ketOuter, Matrix.of_apply,
    ketPair_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Rank-one dephasing of a pure state in a specified orthonormal
basis b; the expression is defined for any finite family. -/
noncomputable def pureBasisDephase (N : ℕ) {ι : Type*} [Fintype ι]
    (b : ι → Fin N → ℂ) (v : Fin N → ℂ) : RegisterMatrix N :=
  ∑ i, (star (ketPair N (b i) v) * ketPair N (b i) v) • ketOuter N (b i) (b i)

/-- Complete dephasing in any orthonormal cyclic eigenbasis kills
the coherence expectation. The stronger formula does not need
orthonormality or completeness to establish the zero trace. -/
theorem basisDephase_coherence_zero (N : ℕ) (hN : 0 < N)
    (n : ℕ) (hn : 1 < n) (hd : n ∣ N) (a : Fin N)
    {ι : Type*} [Fintype ι] (b : ι → Fin N → ℂ) (lam : ι → ℂ)
    (hb : ∀ i, cyclicTranslation N *ᵥ b i = lam i • b i) (v : Fin N → ℂ) :
    Matrix.trace (globalCoherenceObservable N hN n a * pureBasisDephase N b v) = 0 := by
  classical
  unfold pureBasisDephase
  rw [Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [Matrix.mul_smul, Matrix.trace_smul, trace_mul_ketOuter_self,
    coherence_diagonal_zero_of_eigen N hN n hn hd a (b i) (lam i) (hb i), smul_zero]

/-! ## Product Fourier dephasing and squarefree nonvanishing -/

theorem primeCRTEquiv_rotate (N : ℕ) (hN : 0 < N) (x : Fin N)
    (p : N.primeFactors) :
    primeCRTEquiv N hN (finRotate N x) p =
      finRotate (primeRegisterDim N p) (primeCRTEquiv N hN x p) := by
  have hd : primeRegisterDim N p ∣ N := calc
    _ ∣ ∏ q : N.primeFactors, primeRegisterDim N q :=
      Finset.dvd_prod_of_mem (primeRegisterDim N) (Finset.mem_univ p)
    _ = N := (primeRegisterDim_product N hN).symm
  rw [primeCRTEquiv_apply, primeCRTEquiv_apply, finRotate_residueIndex]
  apply Fin.ext
  rw [residueIndex_val, residueIndex_val]
  exact finRotate_mod_divisor N (primeRegisterDim N p) hd x

theorem primeCRTEquiv_rotate_symm (N : ℕ) (hN : 0 < N) (x : Fin N)
    (p : N.primeFactors) :
    primeCRTEquiv N hN ((finRotate N).symm x) p =
      (finRotate (primeRegisterDim N p)).symm (primeCRTEquiv N hN x p) := by
  apply (finRotate (primeRegisterDim N p)).injective
  rw [← primeCRTEquiv_rotate N hN ((finRotate N).symm x) p,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Pull a product of arbitrary local kets back to the physical
register. This construction is not limited to the period kets. -/
noncomputable def productRegisterKet (N : ℕ) (hN : 0 < N)
    (v : (p : N.primeFactors) → Fin (primeRegisterDim N p) → ℂ) : Fin N → ℂ :=
  fun x => ∏ p : N.primeFactors, v p (primeCRTEquiv N hN x p)

theorem productRegisterKet_translation_eigen (N : ℕ) (hN : 0 < N)
    (v : (p : N.primeFactors) → Fin (primeRegisterDim N p) → ℂ)
    (lam : N.primeFactors → ℂ)
    (hv : ∀ p, cyclicTranslation (primeRegisterDim N p) *ᵥ v p = lam p • v p) :
    cyclicTranslation N *ᵥ productRegisterKet N hN v =
      (∏ p, lam p) • productRegisterKet N hN v := by
  funext x
  rw [cyclicTranslation_mulVec_apply]
  unfold productRegisterKet
  simp only [Pi.smul_apply, smul_eq_mul, primeCRTEquiv_rotate_symm]
  calc
    _ = ∏ p : N.primeFactors, (cyclicTranslation (primeRegisterDim N p) *ᵥ v p)
        (primeCRTEquiv N hN x p) := by
      apply Finset.prod_congr rfl
      intro p _
      rw [cyclicTranslation_mulVec_apply]
    _ = _ := by
      simp only [hv, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

theorem productRegisterKet_pair (N : ℕ) (hN : 0 < N)
    (u v : (p : N.primeFactors) → Fin (primeRegisterDim N p) → ℂ) :
    ketPair N (productRegisterKet N hN u) (productRegisterKet N hN v) =
      ∏ p : N.primeFactors, ketPair (primeRegisterDim N p) (u p) (v p) := by
  rw [ketPair_apply]
  unfold productRegisterKet
  calc
    _ = ∑ z : ((p : N.primeFactors) → Fin (primeRegisterDim N p)),
        star (∏ p, u p (z p)) * ∏ p, v p (z p) :=
      Fintype.sum_equiv (primeCRTEquiv N hN) _ _ (fun _ => rfl)
    _ = _ := tensorKet_pair (primeRegisterDim N) u v

theorem physicalTensorOperator_mulVec_productRegisterKet (N : ℕ) (hN : 0 < N)
    (A : (p : N.primeFactors) → RegisterMatrix (primeRegisterDim N p))
    (v : (p : N.primeFactors) → Fin (primeRegisterDim N p) → ℂ) :
    physicalTensorOperator N hN A *ᵥ productRegisterKet N hN v =
      productRegisterKet N hN (fun p => A p *ᵥ v p) := by
  funext x
  calc
    _ = (tensorMatrix (primeRegisterDim N) A *ᵥ
        (fun y => ∏ p : N.primeFactors, v p (y p))) (primeCRTEquiv N hN x) := by
      simp only [Matrix.mulVec, dotProduct, physicalTensorOperator,
        Matrix.submatrix_apply, productRegisterKet]
      exact Fintype.sum_equiv (primeCRTEquiv N hN) _ _ (fun _ => rfl)
    _ = _ := tensorMatrix_mulVec_product (primeRegisterDim N) A v (primeCRTEquiv N hN x)

theorem cyclicTranslation_adjoint_eigen (N : ℕ) (v : Fin N → ℂ) (lam : ℂ)
    (hv : cyclicTranslation N *ᵥ v = lam • v) :
    (cyclicTranslation N).conjTranspose *ᵥ v = lam⁻¹ • v := by
  have hh := congrArg (fun w : Fin N → ℂ => (cyclicTranslation N).conjTranspose *ᵥ w) hv
  change (cyclicTranslation N).conjTranspose *ᵥ (cyclicTranslation N *ᵥ v) =
    (cyclicTranslation N).conjTranspose *ᵥ (lam • v) at hh
  rw [Matrix.mulVec_mulVec, cyclicTranslation_conjTranspose_mul, Matrix.one_mulVec,
    Matrix.mulVec_smul] at hh
  by_cases hl : lam = 0
  · have hv0 : v = 0 := by simpa [hl] using hh
    simp [hv0]
  · calc
      _ = lam⁻¹ • (lam • ((cyclicTranslation N).conjTranspose *ᵥ v)) := by
        rw [smul_smul, inv_mul_cancel₀ hl, one_smul]
      _ = _ := congrArg (fun w : Fin N → ℂ => lam⁻¹ • w) hh.symm

theorem symmetricTranslation_eigen (N : ℕ) (v : Fin N → ℂ) (lam : ℂ)
    (hv : cyclicTranslation N *ᵥ v = lam • v) :
    symmetricTranslation N *ᵥ v = ((1/2 : ℂ)*(lam + lam⁻¹)) • v := by
  unfold symmetricTranslation
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, hv, cyclicTranslation_adjoint_eigen N v lam hv,
    ← add_smul, smul_smul]

theorem primeCorrelationOperator_eigen (p h e : ℕ) (hp : 0 < p)
    (v : Fin (p^h) → ℂ) (lam : ℂ)
    (hv : cyclicTranslation (p^h) *ᵥ v = lam • v) :
    ∃ c : ℂ, primeCorrelationOperator p h e *ᵥ v = c • v := by
  classical
  let c (k : ℕ) : ℂ :=
    if lam^(p^k) = 1 ∧ (k = 0 ∨ lam^(p^(k-1)) ≠ 1) then 1 else 0
  have hs : primeThreshold p h e *ᵥ v =
      (∑ k ∈ (Finset.range (h+1)).filter (fun k => e ≤ k), c k) • v := by
    unfold primeThreshold
    rw [Matrix.sum_mulVec, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro k hk
    have hkh : k ≤ h := by
      have hh := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      omega
    rw [primeSector_mulVec_of_eigen p h k hp hkh v lam hv]
    unfold c
    split <;> simp
  unfold primeCorrelationOperator
  rw [← Matrix.mulVec_mulVec, symmetricTranslation_eigen _ v lam hv, Matrix.mulVec_smul,
    hs, smul_smul]
  exact ⟨_, rfl⟩

theorem globalCorrelationOperator_product_eigen (N : ℕ) (hN : 0 < N) (n : ℕ)
    (v : (p : N.primeFactors) → Fin (primeRegisterDim N p) → ℂ)
    (lam : N.primeFactors → ℂ)
    (hv : ∀ p, cyclicTranslation (primeRegisterDim N p) *ᵥ v p = lam p • v p) :
    ∃ c : ℂ, globalCorrelationOperator N hN n *ᵥ productRegisterKet N hN v =
      c • productRegisterKet N hN v := by
  classical
  have he (p : N.primeFactors) : ∃ c : ℂ,
      correlationLocalFactor N n p *ᵥ v p = c • v p := by
    unfold correlationLocalFactor
    by_cases hz : n.factorization p = 0
    · rw [if_pos hz]
      exact ⟨1, by simp⟩
    · rw [if_neg hz]
      exact primeCorrelationOperator_eigen _ _ _
        (Nat.prime_of_mem_primeFactors p.property).pos (v p) (lam p) (hv p)
  choose c hc using he
  refine ⟨∏ p, c p, ?_⟩
  unfold globalCorrelationOperator
  rw [physicalTensorOperator_mulVec_productRegisterKet]
  funext x
  simp only [productRegisterKet, hc, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

/-- A product of local Fourier eigenbases, expressed in the
original physical coordinates. -/
noncomputable def productFourierKet (N : ℕ) (hN : 0 < N)
    (b : (p : N.primeFactors) → Fin (primeRegisterDim N p) → Fin (primeRegisterDim N p) → ℂ)
    (i : (p : N.primeFactors) → Fin (primeRegisterDim N p)) : Fin N → ℂ :=
  productRegisterKet N hN (fun p => b p (i p))

theorem productFourierKet_normalized (N : ℕ) (hN : 0 < N)
    (b : (p : N.primeFactors) → Fin (primeRegisterDim N p) → Fin (primeRegisterDim N p) → ℂ)
    (hb : ∀ p i, ketPair (primeRegisterDim N p) (b p i) (b p i) = 1)
    (i : (p : N.primeFactors) → Fin (primeRegisterDim N p)) :
    ketPair N (productFourierKet N hN b i) (productFourierKet N hN b i) = 1 := by
  unfold productFourierKet
  rw [productRegisterKet_pair]
  simp [hb]

theorem productFourierKet_resolution (N : ℕ) (hN : 0 < N)
    (b : (p : N.primeFactors) → Fin (primeRegisterDim N p) → Fin (primeRegisterDim N p) → ℂ)
    (hb : ∀ p, (∑ i, ketOuter (primeRegisterDim N p) (b p i) (b p i)) = 1) :
    (∑ i, ketOuter N (productFourierKet N hN b i) (productFourierKet N hN b i)) = 1 := by
  classical
  have he : (∑ i, ketOuter N (productFourierKet N hN b i) (productFourierKet N hN b i)) =
      physicalTensorOperator N hN
        (fun p => ∑ i, ketOuter (primeRegisterDim N p) (b p i) (b p i)) := by
    ext x y
    simp only [Matrix.sum_apply, ketOuter, Matrix.of_apply, productFourierKet,
      productRegisterKet, star_prod, ← Finset.prod_mul_distrib, physicalTensorOperator,
      Matrix.submatrix_apply, tensorMatrix_apply]
    exact (Fintype.prod_sum (fun p i =>
      b p i (primeCRTEquiv N hN x p) * star (b p i (primeCRTEquiv N hN y p)))).symm
  rw [he]
  simp_rw [hb]
  exact physicalTensorOperator_one N hN

theorem productFourierDephase_coherence_zero (N : ℕ) (hN : 0 < N)
    (n : ℕ) (hn : 1 < n) (hd : n ∣ N) (a : Fin N)
    (b : (p : N.primeFactors) → Fin (primeRegisterDim N p) → Fin (primeRegisterDim N p) → ℂ)
    (lam : (p : N.primeFactors) → Fin (primeRegisterDim N p) → ℂ)
    (hb : ∀ p i, cyclicTranslation (primeRegisterDim N p) *ᵥ b p i = lam p i • b p i)
    (v : Fin N → ℂ) :
    Matrix.trace (globalCoherenceObservable N hN n a *
      pureBasisDephase N (productFourierKet N hN b) v) = 0 := by
  apply basisDephase_coherence_zero N hN n hn hd a _ (fun i => ∏ p, lam p (i p))
  intro i
  exact productRegisterKet_translation_eigen N hN (fun p => b p (i p))
    (fun p => lam p (i p)) (fun p => hb p (i p))

/-- Diagonal expectation preservation for a normalized eigenbasis
with resolution of identity. -/
theorem basisDephase_preserves_eigenObservable (N : ℕ) {ι : Type*} [Fintype ι]
    (b : ι → Fin N → ℂ) (v : Fin N → ℂ) (A : RegisterMatrix N)
    (c : ι → ℂ) (hb : ∀ i, ketPair N (b i) (b i) = 1)
    (hres : (∑ i, ketOuter N (b i) (b i)) = 1)
    (ha : ∀ i, A *ᵥ b i = c i • b i) :
    Matrix.trace (A * pureBasisDephase N b v) = ketPair N v (A *ᵥ v) := by
  classical
  have hs : (∑ i, ketPair N (b i) v • b i) = v := by
    have hh := congrArg (fun M : RegisterMatrix N => M *ᵥ v) hres
    change (∑ i, ketOuter N (b i) (b i)) *ᵥ v = (1 : RegisterMatrix N) *ᵥ v at hh
    rw [Matrix.sum_mulVec, Matrix.one_mulVec] at hh
    simpa only [ketOuter_mulVec] using hh
  unfold pureBasisDephase
  rw [Matrix.mul_sum, Matrix.trace_sum]
  calc
    _ = ∑ i, ketPair N v (A *ᵥ (ketPair N (b i) v • b i)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hstar : ketPair N v (b i) = star (ketPair N (b i) v) := by
        simp only [ketPair_apply, star_sum, star_mul, star_star, mul_comm]
      rw [Matrix.mul_smul, Matrix.trace_smul, trace_mul_ketOuter_self,
        Matrix.mulVec_smul, ha i]
      simp only [ketPair_smul_right, hb i, mul_one, smul_eq_mul, hstar]
      ring
    _ = ketPair N v (A *ᵥ (∑ i, ketPair N (b i) v • b i)) := by
      rw [Matrix.mulVec_sum, ketPair_sum_right]
    _ = _ := by rw [hs]

theorem productFourierDephase_correlation_preserved (N : ℕ) (hN : 0 < N) (n : ℕ)
    (b : (p : N.primeFactors) → Fin (primeRegisterDim N p) → Fin (primeRegisterDim N p) → ℂ)
    (lam : (p : N.primeFactors) → Fin (primeRegisterDim N p) → ℂ)
    (hb : ∀ p i, cyclicTranslation (primeRegisterDim N p) *ᵥ b p i = lam p i • b p i)
    (hunit : ∀ p i, ketPair (primeRegisterDim N p) (b p i) (b p i) = 1)
    (hres : ∀ p, (∑ i, ketOuter (primeRegisterDim N p) (b p i) (b p i)) = 1)
    (v : Fin N → ℂ) :
    Matrix.trace (globalCorrelationOperator N hN n *
      pureBasisDephase N (productFourierKet N hN b) v) =
      ketPair N v (globalCorrelationOperator N hN n *ᵥ v) := by
  classical
  have he (i : (p : N.primeFactors) → Fin (primeRegisterDim N p)) :
      ∃ c : ℂ, globalCorrelationOperator N hN n *ᵥ productFourierKet N hN b i =
        c • productFourierKet N hN b i :=
    globalCorrelationOperator_product_eigen N hN n (fun p => b p (i p))
      (fun p => lam p (i p)) (fun p => hb p (i p))
  choose c hc using he
  exact basisDephase_preserves_eigenObservable N _ v _ c
    (productFourierKet_normalized N hN b hunit)
    (productFourierKet_resolution N hN b hres) hc

theorem restrictedTotient_complex_ne_zero (B n : ℕ) (hn : 0 < n) (hnB : n ≤ B) :
    (∑ m ∈ Finset.Icc 1 (B/n), if m.Coprime n then (Nat.totient m : ℂ) else 0) ≠ 0 := by
  classical
  have hmem : 1 ∈ Finset.Icc 1 (B/n) :=
    Finset.mem_Icc.mpr ⟨le_rfl, (Nat.le_div_iff_mul_le hn).mpr (by simpa using hnB)⟩
  have hpos : 0 < ∑ m ∈ Finset.Icc 1 (B/n),
      if m.Coprime n then Nat.totient m else 0 := by
    have hh := Finset.single_le_sum
      (f := fun m => if m.Coprime n then Nat.totient m else 0)
      (fun m _ => Nat.zero_le _) hmem
    have h1 : 1 ≤ ∑ m ∈ Finset.Icc 1 (B/n),
        if m.Coprime n then Nat.totient m else 0 := by simpa using hh
    omega
  have hc : ((∑ m ∈ Finset.Icc 1 (B/n),
      if m.Coprime n then Nat.totient m else 0 : ℕ) : ℂ) =
      ∑ m ∈ Finset.Icc 1 (B/n), if m.Coprime n then (Nat.totient m : ℂ) else 0 := by
    push_cast
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : m.Coprime n <;> simp [hm]
  rw [← hc]
  exact_mod_cast hpos.ne'

/-- The nontrivial coherent expectation is nonzero precisely for
squarefree n, before any asymptotic limit. -/
theorem cutoffCoherence_expectation_ne_zero_iff_squarefree (B n : ℕ)
    (hB : 0 < B) (hn : 0 < n) (hnB : n ≤ B) :
    ketPair (cutoffDimension B) (cutoffState B)
      (globalCoherenceObservable (cutoffDimension B) (cutoffDimension_pos B) n
        ⟨0, cutoffDimension_pos B⟩ *ᵥ cutoffState B) ≠ 0 ↔ Squarefree n := by
  rw [cutoffCoherenceObservable_expectation_exact B n hB hn hnB]
  have hs := restrictedTotient_complex_ne_zero B n hn hnB
  have ht := sqrtTotient_cast_ne_zero n hn
  have hD : (cutoffTotientWeight B : ℂ) ≠ 0 := by
    exact_mod_cast (cutoffTotientWeight_pos B hB).ne'
  constructor
  · intro h
    by_contra hnSF
    exact h (by rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnSF]; simp)
  · intro hnSF
    have hm : (ArithmeticFunction.moebius n : ℂ) ≠ 0 := by
      exact_mod_cast ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hnSF
    exact div_ne_zero (mul_ne_zero hm hs) (mul_ne_zero ht hD)

/-! ## Physical prime bipartitions and reduced density matrices -/

section PrimeBipartition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual complementary coordinate indices of a chosen tensor factor. -/
abbrev ComplementIndex (p : ι) : Type _ := ↥(Finset.univ.erase p)

/-- Splitting a dependent tuple into one coordinate and all the remaining
coordinates. No arithmetic state or probability enters this equivalence. -/
noncomputable def coordinateBipartition (d : ι → ℕ) (p : ι) :
    ((q : ι) → Fin (d q)) ≃
      Fin (d p) × ((q : ComplementIndex p) → Fin (d q.val)) where
  toFun z := (z p, fun q => z q.val)
  invFun w q := if h : q = p then h.symm ▸ w.1
    else w.2 ⟨q, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩
  left_inv z := by
    funext q
    by_cases h : q = p
    · subst q
      simp
    · simp [h]
  right_inv w := by
    apply Prod.ext
    · simp
    · funext q
      have h := (Finset.mem_erase.mp q.property).1
      simp [h]

end PrimeBipartition

/-- CRT coordinates of the prime subsystem and its physical complement. -/
abbrev PrimeComplement (N : ℕ) (p : N.primeFactors) :=
  (q : ComplementIndex p) → Fin (primeRegisterDim N q.val)

noncomputable def primeBipartitionEquiv (N : ℕ) (hN : 0 < N)
    (p : N.primeFactors) :
    Fin N ≃ Fin (primeRegisterDim N p) × PrimeComplement N p :=
  (primeCRTEquiv N hN).trans (coordinateBipartition (primeRegisterDim N) p)

section ReducedDensity

open scoped ComplexOrder MatrixOrder

variable {β : Type*} [Fintype β]

/-- The partial trace of the physical rank-one matrix |u><v|, with
respect to a specified physical bipartition. The sum is over the
coordinate basis of the complementary register, not period labels. -/
noncomputable def partialTraceKetOuter (N M : ℕ) (e : Fin N ≃ Fin M × β)
    (u v : Fin N → ℂ) : RegisterMatrix M :=
  fun x y => ∑ z : β, u (e.symm (x,z)) * star (v (e.symm (y,z)))

theorem partialTraceKetOuter_trace (N M : ℕ) (e : Fin N ≃ Fin M × β)
    (u v : Fin N → ℂ) :
    Matrix.trace (partialTraceKetOuter N M e u v) = ketPair N v u := by
  classical
  calc
    _ = ∑ x : Fin M, ∑ z : β, star (v (e.symm (x,z))) * u (e.symm (x,z)) := by
      simp only [Matrix.trace, Matrix.diag_apply, partialTraceKetOuter, mul_comm]
    _ = ∑ w : Fin M × β, star (v (e.symm w)) * u (e.symm w) := by
      rw [Fintype.sum_prod_type]
    _ = _ := by
      rw [ketPair_apply]
      exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

theorem partialTraceKetOuter_adjoint (N M : ℕ) (e : Fin N ≃ Fin M × β)
    (u v : Fin N → ℂ) :
    (partialTraceKetOuter N M e u v).conjTranspose =
      partialTraceKetOuter N M e v u := by
  classical
  ext x y
  simp only [Matrix.conjTranspose_apply, partialTraceKetOuter, star_sum, star_mul, star_star]
  <;> (apply Finset.sum_congr rfl; intro z _; ring)

theorem partialTraceKetOuter_posSemidef (N M : ℕ) (e : Fin N ≃ Fin M × β)
    (v : Fin N → ℂ) :
    (partialTraceKetOuter N M e v v).PosSemidef := by
  classical
  let C : Matrix β (Fin M) ℂ := fun z x => star (v (e.symm (x,z)))
  have he : C.conjTranspose * C = partialTraceKetOuter N M e v v := by
    ext x y
    change (∑ z : β, star (star (v (e.symm (x,z)))) * star (v (e.symm (y,z)))) =
      ∑ z : β, v (e.symm (x,z)) * star (v (e.symm (y,z)))
    simp only [star_star]
  rw [← he]
  exact Matrix.posSemidef_conjTranspose_mul_self C

theorem partialTraceKetOuter_sum_left (N M : ℕ) (e : Fin N ≃ Fin M × β)
    {α : Type*} (s : Finset α) (u : α → Fin N → ℂ) (v : Fin N → ℂ) :
    partialTraceKetOuter N M e (∑ i ∈ s, u i) v =
      ∑ i ∈ s, partialTraceKetOuter N M e (u i) v := by
  classical
  ext x y
  simp only [partialTraceKetOuter, Finset.sum_apply, Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem partialTraceKetOuter_sum_right (N M : ℕ) (e : Fin N ≃ Fin M × β)
    {α : Type*} (s : Finset α) (u : Fin N → ℂ) (v : α → Fin N → ℂ) :
    partialTraceKetOuter N M e u (∑ i ∈ s, v i) =
      ∑ i ∈ s, partialTraceKetOuter N M e u (v i) := by
  classical
  ext x y
  simp only [partialTraceKetOuter, Finset.sum_apply, Matrix.sum_apply, star_sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem partialTraceKetOuter_real_smul (N M : ℕ) (e : Fin N ≃ Fin M × β)
    (u v : Fin N → ℂ) (a b : ℝ) :
    partialTraceKetOuter N M e ((a : ℂ) • u) ((b : ℂ) • v) =
      ((a : ℂ)*(b : ℂ)) • partialTraceKetOuter N M e u v := by
  classical
  ext x y
  simp only [partialTraceKetOuter, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    star_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  have hb : star (b : ℂ) = (b : ℂ) := by simp
  rw [hb]
  ring

end ReducedDensity

/-- Evaluation of a physical product ket after the actual CRT split. -/
theorem productRegisterKet_bipartition_apply (N : ℕ) (hN : 0 < N)
    (p : N.primeFactors)
    (v : (q : N.primeFactors) → Fin (primeRegisterDim N q) → ℂ)
    (x : Fin (primeRegisterDim N p)) (z : PrimeComplement N p) :
    productRegisterKet N hN v ((primeBipartitionEquiv N hN p).symm (x,z)) =
      v p x * ∏ q : ComplementIndex p, v q.val (z q) := by
  classical
  let a := (primeBipartitionEquiv N hN p).symm (x,z)
  have he : primeBipartitionEquiv N hN p a = (x,z) :=
    (primeBipartitionEquiv N hN p).apply_symm_apply _
  have hx := congrArg Prod.fst he
  have hz := congrArg Prod.snd he
  change primeCRTEquiv N hN a p = x at hx
  change (fun q : ComplementIndex p => primeCRTEquiv N hN a q.val) = z at hz
  change (∏ q : N.primeFactors, v q (primeCRTEquiv N hN a q)) = _
  rw [← Finset.mul_prod_erase Finset.univ
    (fun q => v q (primeCRTEquiv N hN a q)) (Finset.mem_univ p), hx,
    ← Finset.prod_coe_sort (Finset.univ.erase p)]
  congr 1
  apply Finset.prod_congr rfl
  intro q _
  rw [congrFun hz q]

/-- The partial trace of a product transition is the local transition
times the inner product of all complementary local factors. -/
theorem partialTraceKetOuter_productRegisterKet (N : ℕ) (hN : 0 < N)
    (p : N.primeFactors)
    (u v : (q : N.primeFactors) → Fin (primeRegisterDim N q) → ℂ) :
    partialTraceKetOuter N (primeRegisterDim N p) (primeBipartitionEquiv N hN p)
      (productRegisterKet N hN u) (productRegisterKet N hN v) =
      (∏ q : ComplementIndex p, ketPair (primeRegisterDim N q.val)
        (v q.val) (u q.val)) • ketOuter (primeRegisterDim N p) (u p) (v p) := by
  classical
  ext x y
  simp only [partialTraceKetOuter, productRegisterKet_bipartition_apply,
    Matrix.smul_apply, ketOuter, Matrix.of_apply, smul_eq_mul]
  rw [← tensorKet_pair (fun q : ComplementIndex p => primeRegisterDim N q.val)
    (fun q => v q.val) (fun q => u q.val), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  rw [star_mul]
  ring

/-- The normalized product period ket restricted to one prime factor. -/
noncomputable def localSectorKet (N : ℕ) (hN : 0 < N)
    (p : N.primeFactors) (k : SectorLabels N) (a : Fin N) :
    Fin (primeRegisterDim N p) → ℂ :=
  primeUnitKet (p : ℕ) (N.factorization p) (k p).val (primeCRTEquiv N hN a p)

theorem localSectorKet_pair (N : ℕ) (hN : 0 < N) (p : N.primeFactors)
    (j k : SectorLabels N) (a : Fin N) :
    ketPair (primeRegisterDim N p) (localSectorKet N hN p j a)
      (localSectorKet N hN p k a) = if j p = k p then 1 else 0 := by
  classical
  unfold localSectorKet
  rw [primeUnitKet_pair _ _ _ _ (Nat.prime_of_mem_primeFactors p.property)
    (by have := (j p).isLt; omega) (by have := (k p).isLt; omega)]
  by_cases h : j p = k p
  · rw [if_pos h, if_pos (congrArg Fin.val h)]
  · rw [if_neg h, if_neg (fun he => h (Fin.ext he))]

/-- The complementary orthogonality selection rule is obtained from
the tensor inner product; it is not imposed on the density matrix. -/
theorem partialTraceKetOuter_globalProductKet (N : ℕ) (hN : 0 < N)
    (p : N.primeFactors) (j k : SectorLabels N) (a : Fin N) :
    partialTraceKetOuter N (primeRegisterDim N p) (primeBipartitionEquiv N hN p)
      (globalProductKet N hN j a) (globalProductKet N hN k a) =
      if ∀ q : ComplementIndex p, j q.val = k q.val then
        ketOuter (primeRegisterDim N p) (localSectorKet N hN p j a)
          (localSectorKet N hN p k a) else 0 := by
  classical
  change partialTraceKetOuter N (primeRegisterDim N p) (primeBipartitionEquiv N hN p)
      (productRegisterKet N hN (fun q => localSectorKet N hN q j a))
      (productRegisterKet N hN (fun q => localSectorKet N hN q k a)) = _
  rw [partialTraceKetOuter_productRegisterKet]
  by_cases h : ∀ q : ComplementIndex p, j q.val = k q.val
  · rw [if_pos h]
    have he : (∏ q : ComplementIndex p, ketPair (primeRegisterDim N q.val)
        (localSectorKet N hN q.val k a) (localSectorKet N hN q.val j a)) = 1 := by
      apply Finset.prod_eq_one
      intro q _
      rw [localSectorKet_pair, if_pos (h q).symm]
    rw [he, one_smul]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨q,hq⟩ := h
    have he : (∏ r : ComplementIndex p, ketPair (primeRegisterDim N r.val)
        (localSectorKet N hN r.val k a) (localSectorKet N hN r.val j a)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ q)
      rw [localSectorKet_pair, if_neg (Ne.symm hq)]
    rw [he, zero_smul]

/-- The reduced state of a prime subsystem of the original coherent
cutoff register: trace out the complementary physical coordinates. -/
noncomputable def cutoffPrimeReducedState (B : ℕ) (p : (cutoffDimension B).primeFactors) :
    RegisterMatrix (primeRegisterDim (cutoffDimension B) p) :=
  partialTraceKetOuter (cutoffDimension B) (primeRegisterDim (cutoffDimension B) p)
    (primeBipartitionEquiv (cutoffDimension B) (cutoffDimension_pos B) p)
    (cutoffState B) (cutoffState B)

theorem cutoffPrimeReducedState_trace (B : ℕ) (hB : 0 < B)
    (p : (cutoffDimension B).primeFactors) :
    Matrix.trace (cutoffPrimeReducedState B p) = 1 := by
  unfold cutoffPrimeReducedState
  rw [partialTraceKetOuter_trace, cutoffState_normalized B hB]

theorem cutoffPrimeReducedState_selfAdjoint (B : ℕ)
    (p : (cutoffDimension B).primeFactors) :
    (cutoffPrimeReducedState B p).conjTranspose = cutoffPrimeReducedState B p := by
  unfold cutoffPrimeReducedState
  rw [partialTraceKetOuter_adjoint]

open scoped ComplexOrder MatrixOrder in
theorem cutoffPrimeReducedState_posSemidef (B : ℕ)
    (p : (cutoffDimension B).primeFactors) :
    (cutoffPrimeReducedState B p).PosSemidef :=
  partialTraceKetOuter_posSemidef _ _ _ _

/-- Exact reduced-state expansion in the normalized local period kets.
Only pairs having identical complementary period exponents survive. -/
theorem cutoffPrimeReducedState_expansion (B : ℕ) (hB : 0 < B)
    (p : (cutoffDimension B).primeFactors) :
    cutoffPrimeReducedState B p =
      ∑ j ∈ cutoffSectorLabels B, ∑ k ∈ cutoffSectorLabels B,
        ((cutoffSectorAmplitude B j : ℂ)*(cutoffSectorAmplitude B k : ℂ)) •
          (if ∀ q : ComplementIndex p, j q.val = k q.val then
            ketOuter (primeRegisterDim (cutoffDimension B) p)
              (localSectorKet (cutoffDimension B) (cutoffDimension_pos B) p j
                ⟨0, cutoffDimension_pos B⟩)
              (localSectorKet (cutoffDimension B) (cutoffDimension_pos B) p k
                ⟨0, cutoffDimension_pos B⟩) else 0) := by
  classical
  have hs : cutoffState B = ∑ k ∈ cutoffSectorLabels B,
      (cutoffSectorAmplitude B k : ℂ) •
        globalProductKet (cutoffDimension B) (cutoffDimension_pos B) k
          ⟨0, cutoffDimension_pos B⟩ := cutoffState_tensor_expansion B hB
  unfold cutoffPrimeReducedState
  rw [hs, partialTraceKetOuter_sum_left]
  apply Finset.sum_congr rfl
  intro j _
  rw [partialTraceKetOuter_sum_right]
  apply Finset.sum_congr rfl
  intro k _
  rw [partialTraceKetOuter_real_smul, partialTraceKetOuter_globalProductKet]

/-- Trace of the product of two rank-one operators, useful for the
purity of the reduced state in its orthonormal sector family. -/
theorem trace_ketOuter_mul_ketOuter (N : ℕ) (u v w z : Fin N → ℂ) :
    Matrix.trace (ketOuter N u v * ketOuter N w z) =
      ketPair N v w * ketPair N z u := by
  classical
  calc
    _ = ∑ i : Fin N, ∑ j : Fin N, (star (z i) * u i) * (star (v j) * w j) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ketOuter, Matrix.of_apply]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [ketPair_apply, ketPair_apply,
        mul_comm (∑ j : Fin N, star (v j) * w j) (∑ i : Fin N, star (z i) * u i),
        Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]

/-! ## Arithmetic entries of the physical prime reduced state -/

/-- The genuinely retained period with the chosen prime factor removed. -/
noncomputable def sectorComplementPeriod (N : ℕ) (p : N.primeFactors)
    (j : SectorLabels N) : ℕ :=
  ∏ q ∈ Finset.univ.erase p, (q : ℕ)^(j q).val

theorem sectorComplementPeriod_pos (N : ℕ) (p : N.primeFactors)
    (j : SectorLabels N) : 0 < sectorComplementPeriod N p j := by
  unfold sectorComplementPeriod
  exact Finset.prod_pos (fun q _ => pow_pos (Nat.prime_of_mem_primeFactors q.property).pos _)

theorem sectorPeriod_eq_prime_mul_complement (N : ℕ) (p : N.primeFactors)
    (j : SectorLabels N) :
    sectorPeriod N j = (p : ℕ)^(j p).val * sectorComplementPeriod N p j := by
  classical
  unfold sectorPeriod sectorComplementPeriod
  exact (Finset.mul_prod_erase Finset.univ (fun q : N.primeFactors =>
    (q : ℕ)^(j q).val) (Finset.mem_univ p)).symm

theorem sectorComplementPeriod_coprime (N : ℕ) (p : N.primeFactors)
    (j : SectorLabels N) : (sectorComplementPeriod N p j).Coprime (p : ℕ) := by
  classical
  apply Nat.Coprime.symm
  unfold sectorComplementPeriod
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  have hc : (p : ℕ).Coprime (q : ℕ) :=
    (Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.property)
      (Nat.prime_of_mem_primeFactors q.property)).mpr
      (Subtype.coe_ne_coe.mpr (Ne.symm (Finset.mem_erase.mp hq).1))
  simpa only [pow_one] using Nat.Coprime.pow 1 (j q).val hc

theorem sectorComplementPeriod_factorization (N : ℕ) (p : N.primeFactors)
    (j : SectorLabels N) (q : ComplementIndex p) :
    (sectorComplementPeriod N p j).factorization q.val = (j q.val).val := by
  classical
  unfold sectorComplementPeriod
  rw [Nat.factorization_prod_apply (fun r _ =>
    (pow_pos (Nat.prime_of_mem_primeFactors r.property).pos _).ne')]
  rw [Finset.sum_eq_single_of_mem q.val q.property]
  · exact Nat.factorization_pow_self (Nat.prime_of_mem_primeFactors q.val.property)
  · intro r _ hrq
    have hne : (r : ℕ) ≠ (q.val : ℕ) := fun h => hrq (Subtype.ext h)
    rw [(Nat.prime_of_mem_primeFactors r.property).factorization_pow]
    simp [Finsupp.single_apply, hne]

theorem sectorComplementPeriod_eq_iff (N : ℕ) (p : N.primeFactors)
    (j k : SectorLabels N) :
    sectorComplementPeriod N p j = sectorComplementPeriod N p k ↔
      ∀ q : ComplementIndex p, j q.val = k q.val := by
  classical
  constructor
  · intro h q
    apply Fin.ext
    rw [← sectorComplementPeriod_factorization N p j q,
      ← sectorComplementPeriod_factorization N p k q, h]
  · intro h
    unfold sectorComplementPeriod
    apply Finset.prod_congr rfl
    intro q hq
    have he : j q = k q := h ⟨q,hq⟩
    rw [he]

/-- Splitting a physical period into its bounded chosen-prime exponent
and a coprime complementary period is unique. -/
theorem sectorPeriod_eq_prime_mul_iff (N : ℕ) (p : N.primeFactors)
    (j : SectorLabels N) (i : Fin (N.factorization p+1)) (m : ℕ)
    (hm : 0 < m) (hc : m.Coprime (p : ℕ)) :
    sectorPeriod N j = (p : ℕ)^i.val * m ↔
      j p = i ∧ sectorComplementPeriod N p j = m := by
  classical
  have hp := Nat.prime_of_mem_primeFactors p.property
  have hpow : 0 < (p : ℕ)^i.val := pow_pos hp.pos _
  constructor
  · intro he
    have hz : m.factorization p = 0 := by
      by_contra hn
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p, hp, Nat.dvd_of_factorization_pos hn, dvd_rfl⟩) hc
    have hf := sectorPeriod_factorization N j p
    rw [he, Nat.factorization_mul hpow.ne' hm.ne', Finsupp.add_apply,
      Nat.factorization_pow_self hp, hz, add_zero] at hf
    have hj : j p = i := Fin.ext hf.symm
    refine ⟨hj, ?_⟩
    rw [sectorPeriod_eq_prime_mul_complement N p j, hj] at he
    have hh := congrArg (fun d : ℕ => d / (p : ℕ)^i.val) he
    simpa only [Nat.mul_div_cancel_left _ hpow] using hh
  · rintro ⟨hj,hc'⟩
    rw [sectorPeriod_eq_prime_mul_complement N p j, hj, hc']

/-- Both prime powers fit with the same complementary period exactly
when the larger exponent fits. -/
theorem primePower_cutoff_iff (B p i l m : ℕ) (hp : 0 < p) :
    p^i*m ≤ B ∧ p^l*m ≤ B ↔ m ≤ B/(p^(max i l)) := by
  have mono (a b : ℕ) (hab : a ≤ b) : p^a ≤ p^b := by
    have he : b = a + (b-a) := by omega
    rw [he, pow_add]
    have hpos : 0 < p^(b-a) := pow_pos hp _
    have hle : 1 ≤ p^(b-a) := by omega
    calc
      p^a = p^a * 1 := by simp
      _ ≤ _ := Nat.mul_le_mul_left _ hle
  constructor
  · rintro ⟨hi,hl⟩
    apply (Nat.le_div_iff_mul_le (pow_pos hp (max i l))).mpr
    rcases le_total i l with hh | hh
    · rw [max_eq_right hh]
      simpa only [Nat.mul_comm] using hl
    · rw [max_eq_left hh]
      simpa only [Nat.mul_comm] using hi
  · intro h
    have hh : p^(max i l)*m ≤ B := by
      simpa only [Nat.mul_comm] using
        (Nat.le_div_iff_mul_le (pow_pos hp (max i l))).mp h
    exact ⟨(Nat.mul_le_mul_right m (mono i (max i l) (le_max_left _ _))).trans hh,
      (Nat.mul_le_mul_right m (mono l (max i l) (le_max_right _ _))).trans hh⟩

/-- The selected local sector vector indexed directly by the exponent. -/
noncomputable def primeSectorVector (N : ℕ) (hN : 0 < N)
    (p : N.primeFactors) (i : Fin (N.factorization p+1)) (a : Fin N) :
    Fin (primeRegisterDim N p) → ℂ :=
  primeUnitKet (p : ℕ) (N.factorization p) i.val (primeCRTEquiv N hN a p)

theorem primeSectorVector_pair (N : ℕ) (hN : 0 < N)
    (p : N.primeFactors) (i l : Fin (N.factorization p+1)) (a : Fin N) :
    ketPair (primeRegisterDim N p) (primeSectorVector N hN p i a)
      (primeSectorVector N hN p l a) = if i = l then 1 else 0 := by
  classical
  unfold primeSectorVector
  rw [primeUnitKet_pair _ _ _ _ (Nat.prime_of_mem_primeFactors p.property)
    (by have := i.isLt; omega) (by have := l.isLt; omega)]
  by_cases h : i = l
  · rw [if_pos h, if_pos (congrArg Fin.val h)]
  · rw [if_neg h, if_neg (fun he => h (Fin.ext he))]

/-- Matrix coefficient of the actual reduced physical density operator.
The arithmetic expression below is not its definition. -/
noncomputable def cutoffPrimeReducedEntry (B : ℕ) (p : (cutoffDimension B).primeFactors)
    (i l : Fin ((cutoffDimension B).factorization p+1)) : ℂ :=
  ketPair (primeRegisterDim (cutoffDimension B) p)
    (primeSectorVector (cutoffDimension B) (cutoffDimension_pos B) p i
      ⟨0, cutoffDimension_pos B⟩)
    (cutoffPrimeReducedState B p *ᵥ
      primeSectorVector (cutoffDimension B) (cutoffDimension_pos B) p l
        ⟨0, cutoffDimension_pos B⟩)

theorem cutoffPrimeReducedEntry_double (B : ℕ) (hB : 0 < B)
    (p : (cutoffDimension B).primeFactors)
    (i l : Fin ((cutoffDimension B).factorization p+1)) :
    cutoffPrimeReducedEntry B p i l =
      ∑ j ∈ cutoffSectorLabels B, ∑ k ∈ cutoffSectorLabels B,
        if j p = i ∧ k p = l ∧
          sectorComplementPeriod (cutoffDimension B) p j =
            sectorComplementPeriod (cutoffDimension B) p k then
          (cutoffSectorAmplitude B j : ℂ)*(cutoffSectorAmplitude B k : ℂ)
        else 0 := by
  classical
  unfold cutoffPrimeReducedEntry
  rw [cutoffPrimeReducedState_expansion B hB p, Matrix.sum_mulVec, ketPair_sum_right]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.sum_mulVec, ketPair_sum_right]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.smul_mulVec, ketPair_smul_right]
  by_cases h : sectorComplementPeriod (cutoffDimension B) p j =
      sectorComplementPeriod (cutoffDimension B) p k
  · have hc := (sectorComplementPeriod_eq_iff _ p j k).mp h
    rw [if_pos hc, ketOuter_mulVec, ketPair_smul_right]
    have hj : ketPair (primeRegisterDim (cutoffDimension B) p)
        (primeSectorVector (cutoffDimension B) (cutoffDimension_pos B) p i
          ⟨0, cutoffDimension_pos B⟩)
        (localSectorKet (cutoffDimension B) (cutoffDimension_pos B) p j
          ⟨0, cutoffDimension_pos B⟩) = if i = j p then 1 else 0 :=
      primeSectorVector_pair _ _ p i (j p) _
    have hk : ketPair (primeRegisterDim (cutoffDimension B) p)
        (localSectorKet (cutoffDimension B) (cutoffDimension_pos B) p k
          ⟨0, cutoffDimension_pos B⟩)
        (primeSectorVector (cutoffDimension B) (cutoffDimension_pos B) p l
          ⟨0, cutoffDimension_pos B⟩) = if k p = l then 1 else 0 :=
      primeSectorVector_pair _ _ p (k p) l _
    rw [hj,hk]
    by_cases hji : j p = i
    · by_cases hkl : k p = l
      · rw [if_pos hji.symm, if_pos hkl, if_pos ⟨hji,hkl,h⟩, one_mul, mul_one]
      · have hnot : ¬ (j p = i ∧ k p = l ∧
            sectorComplementPeriod (cutoffDimension B) p j =
              sectorComplementPeriod (cutoffDimension B) p k) := fun hh => hkl hh.2.1
        rw [if_pos hji.symm, if_neg hkl, if_neg hnot]
        simp
    · have hnot : ¬ (j p = i ∧ k p = l ∧
          sectorComplementPeriod (cutoffDimension B) p j =
            sectorComplementPeriod (cutoffDimension B) p k) := fun hh => hji hh.1
      rw [if_neg (Ne.symm hji), if_neg hnot]
      simp
  · have hc : ¬ ∀ q : ComplementIndex p, j q.val = k q.val :=
      fun hh => h ((sectorComplementPeriod_eq_iff _ p j k).mpr hh)
    rw [if_neg hc, Matrix.zero_mulVec]
    simp [ketPair_apply, h]

/-- The retained label of any given positive period at most B. -/
noncomputable def selectedLabelOfPeriod (B d : ℕ) (hd : 0 < d) (hdB : d ≤ B) :
    SectorLabels (cutoffDimension B) :=
  ((cutoffSectorEquiv B).symm ⟨d, Finset.mem_Icc.mpr ⟨hd,hdB⟩⟩).val

theorem selectedLabelOfPeriod_mem (B d : ℕ) (hd : 0 < d) (hdB : d ≤ B) :
    selectedLabelOfPeriod B d hd hdB ∈ cutoffSectorLabels B :=
  ((cutoffSectorEquiv B).symm ⟨d, Finset.mem_Icc.mpr ⟨hd,hdB⟩⟩).property

theorem selectedLabelOfPeriod_period (B d : ℕ) (hd : 0 < d) (hdB : d ≤ B) :
    sectorPeriod (cutoffDimension B) (selectedLabelOfPeriod B d hd hdB) = d := by
  have he := cutoffSectorEquiv_apply B
    ((cutoffSectorEquiv B).symm ⟨d, Finset.mem_Icc.mpr ⟨hd,hdB⟩⟩)
  rw [Equiv.apply_symm_apply] at he
  exact he.symm

/-- For a fixed row label the inner sum has at most one surviving
column: the label with the same complementary period and exponent l. -/
theorem cutoffPrimeReducedEntry_inner (B : ℕ)
    (p : (cutoffDimension B).primeFactors)
    (i l : Fin ((cutoffDimension B).factorization p+1))
    (j : SectorLabels (cutoffDimension B)) :
    (∑ k ∈ cutoffSectorLabels B,
        if j p = i ∧ k p = l ∧
          sectorComplementPeriod (cutoffDimension B) p j =
            sectorComplementPeriod (cutoffDimension B) p k then
          (cutoffSectorAmplitude B j : ℂ)*(cutoffSectorAmplitude B k : ℂ) else 0) =
      if j p = i ∧ (p : ℕ)^l.val * sectorComplementPeriod (cutoffDimension B) p j ≤ B then
        (cutoffSectorAmplitude B j : ℂ) *
          (cutoffPeriodAmplitude B ((p : ℕ)^l.val * sectorComplementPeriod (cutoffDimension B) p j) : ℂ)
      else 0 := by
  classical
  let m := sectorComplementPeriod (cutoffDimension B) p j
  have hm : 0 < m := sectorComplementPeriod_pos _ p j
  have hc : m.Coprime (p : ℕ) := sectorComplementPeriod_coprime _ p j
  have hp := Nat.prime_of_mem_primeFactors p.property
  have hpos : 0 < (p : ℕ)^l.val * m := Nat.mul_pos (pow_pos hp.pos _) hm
  change (∑ k ∈ cutoffSectorLabels B,
    if j p = i ∧ k p = l ∧ m = sectorComplementPeriod (cutoffDimension B) p k then
      (cutoffSectorAmplitude B j : ℂ)*(cutoffSectorAmplitude B k : ℂ) else 0) =
    if j p = i ∧ (p : ℕ)^l.val * m ≤ B then
      (cutoffSectorAmplitude B j : ℂ)*(cutoffPeriodAmplitude B ((p : ℕ)^l.val*m) : ℂ) else 0
  by_cases h : j p = i ∧ (p : ℕ)^l.val*m ≤ B
  · let k := selectedLabelOfPeriod B ((p : ℕ)^l.val*m) hpos h.2
    have hmem : k ∈ cutoffSectorLabels B := selectedLabelOfPeriod_mem _ _ _ _
    have he : sectorPeriod (cutoffDimension B) k = (p : ℕ)^l.val*m :=
      selectedLabelOfPeriod_period _ _ _ _
    have hk := (sectorPeriod_eq_prime_mul_iff _ p k l m hm hc).mp he
    rw [if_pos h, Finset.sum_eq_single_of_mem k hmem]
    · rw [if_pos ⟨h.1,hk.1,hk.2.symm⟩]
      unfold cutoffSectorAmplitude cutoffPeriodAmplitude
      rw [he]
    · intro k' _ hk'
      apply if_neg
      intro hh
      have he' := (sectorPeriod_eq_prime_mul_iff _ p k' l m hm hc).mpr ⟨hh.2.1,hh.2.2.symm⟩
      exact hk' (sectorPeriod_injective _ (he'.trans he.symm))
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro k hk
    apply if_neg
    intro hh
    have he := (sectorPeriod_eq_prime_mul_iff _ p k l m hm hc).mpr ⟨hh.2.1,hh.2.2.symm⟩
    have hb := (mem_cutoffSectorLabels B k).mp hk
    rw [he] at hb
    exact h ⟨hh.1,hb⟩

theorem cutoffPrimeReducedEntry_single (B : ℕ) (hB : 0 < B)
    (p : (cutoffDimension B).primeFactors)
    (i l : Fin ((cutoffDimension B).factorization p+1)) :
    cutoffPrimeReducedEntry B p i l =
      ∑ j ∈ cutoffSectorLabels B,
        if j p = i ∧ (p : ℕ)^l.val * sectorComplementPeriod (cutoffDimension B) p j ≤ B then
          (cutoffSectorAmplitude B j : ℂ) *
            (cutoffPeriodAmplitude B ((p : ℕ)^l.val *
              sectorComplementPeriod (cutoffDimension B) p j) : ℂ) else 0 := by
  rw [cutoffPrimeReducedEntry_double B hB p i l]
  apply Finset.sum_congr rfl
  intro j _
  exact cutoffPrimeReducedEntry_inner B p i l j

/-- Multiplicativity of the two physical amplitudes on a shared
coprime complementary period. -/
theorem cutoffPrimeReducedEntry_amplitude (B p i l m : ℕ) (hc : m.Coprime p) :
    (cutoffPeriodAmplitude B (p^i*m) : ℂ)*(cutoffPeriodAmplitude B (p^l*m) : ℂ) =
      ((Real.sqrt (Nat.totient (p^i) : ℝ) : ℂ) *
        (Real.sqrt (Nat.totient (p^l) : ℝ) : ℂ)) *
        (Nat.totient m : ℂ)/(cutoffTotientWeight B : ℂ) := by
  have hi : m.Coprime (p^i) := by
    simpa only [pow_one] using Nat.Coprime.pow 1 i hc
  have hl : m.Coprime (p^l) := by
    simpa only [pow_one] using Nat.Coprime.pow 1 l hc
  rw [cutoffPeriodAmplitude_mul_coprime _ _ _ hi, cutoffPeriodAmplitude_mul_coprime _ _ _ hl,
    Complex.ofReal_mul, Complex.ofReal_mul]
  calc
    _ = ((Real.sqrt (Nat.totient (p^i) : ℝ) : ℂ) *
      (Real.sqrt (Nat.totient (p^l) : ℝ) : ℂ)) * (cutoffPeriodAmplitude B m : ℂ)^2 := by ring
    _ = _ := by rw [cutoffPeriodAmplitude_sq]; ring

/-- Exact arithmetic entries of the independently constructed reduced
density matrix. The cutoff on the common complementary period is
determined by the larger of the two local period exponents. -/
theorem cutoffPrimeReducedEntry_exact (B : ℕ) (hB : 0 < B)
    (p : (cutoffDimension B).primeFactors)
    (i l : Fin ((cutoffDimension B).factorization p+1)) :
    cutoffPrimeReducedEntry B p i l =
      ((Real.sqrt (Nat.totient ((p : ℕ)^i.val) : ℝ) : ℂ) *
        (Real.sqrt (Nat.totient ((p : ℕ)^l.val) : ℝ) : ℂ)) *
      (∑ m ∈ Finset.Icc 1 (B/((p : ℕ)^(max i.val l.val))),
        if m.Coprime (p : ℕ) then (Nat.totient m : ℂ) else 0) /
        (cutoffTotientWeight B : ℂ) := by
  classical
  let s := (cutoffSectorLabels B).filter (fun j => j p = i ∧
    (p : ℕ)^l.val * sectorComplementPeriod (cutoffDimension B) p j ≤ B)
  let t := (Finset.Icc 1 (B/((p : ℕ)^(max i.val l.val)))).filter
    (fun m => m.Coprime (p : ℕ))
  let f (j : SectorLabels (cutoffDimension B)) : ℂ :=
    (cutoffSectorAmplitude B j : ℂ) *
      (cutoffPeriodAmplitude B ((p : ℕ)^l.val * sectorComplementPeriod (cutoffDimension B) p j) : ℂ)
  let g (m : ℕ) : ℂ :=
    ((Real.sqrt (Nat.totient ((p : ℕ)^i.val) : ℝ) : ℂ) *
      (Real.sqrt (Nat.totient ((p : ℕ)^l.val) : ℝ) : ℂ)) *
        (Nat.totient m : ℂ)/(cutoffTotientWeight B : ℂ)
  have hp := Nat.prime_of_mem_primeFactors p.property
  have hs (j : SectorLabels (cutoffDimension B)) (hj : j ∈ s) :
      sectorComplementPeriod (cutoffDimension B) p j ∈ t := by
    have hh := Finset.mem_filter.mp hj
    have hb := (mem_cutoffSectorLabels B j).mp hh.1
    rw [sectorPeriod_eq_prime_mul_complement _ p j, hh.2.1] at hb
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨sectorComplementPeriod_pos _ p j, ?_⟩,
      sectorComplementPeriod_coprime _ p j⟩
    exact (primePower_cutoff_iff B p i.val l.val
      (sectorComplementPeriod (cutoffDimension B) p j) hp.pos).mp ⟨hb,hh.2.2⟩
  have ht (m : ℕ) (hm : m ∈ t) : 0 < m ∧ m.Coprime (p : ℕ) ∧
      (p : ℕ)^i.val*m ≤ B ∧ (p : ℕ)^l.val*m ≤ B := by
    have hh := Finset.mem_filter.mp hm
    have hh' := Finset.mem_Icc.mp hh.1
    exact ⟨hh'.1, hh.2, (primePower_cutoff_iff B p i.val l.val m hp.pos).mpr hh'.2⟩
  let back (m : ℕ) (hm : m ∈ t) : SectorLabels (cutoffDimension B) :=
    selectedLabelOfPeriod B ((p : ℕ)^i.val*m)
      (Nat.mul_pos (pow_pos hp.pos _) (ht m hm).1) (ht m hm).2.2.1
  have back_period (m : ℕ) (hm : m ∈ t) :
      sectorPeriod (cutoffDimension B) (back m hm) = (p : ℕ)^i.val*m :=
    selectedLabelOfPeriod_period _ _ _ _
  have back_parts (m : ℕ) (hm : m ∈ t) :
      back m hm p = i ∧ sectorComplementPeriod (cutoffDimension B) p (back m hm) = m :=
    (sectorPeriod_eq_prime_mul_iff _ p (back m hm) i m
      (ht m hm).1 (ht m hm).2.1).mp (back_period m hm)
  calc
    _ = ∑ j ∈ s, f j := by
      rw [cutoffPrimeReducedEntry_single B hB p i l]
      dsimp only [s, f]
      rw [Finset.sum_filter]
    _ = ∑ m ∈ t, g m := by
      symm
      refine Finset.sum_bij' back
        (fun j _ => sectorComplementPeriod (cutoffDimension B) p j) ?_ ?_ ?_ ?_ ?_
      · intro m hm
        apply Finset.mem_filter.mpr
        refine ⟨selectedLabelOfPeriod_mem _ _ _ _, (back_parts m hm).1, ?_⟩
        rw [(back_parts m hm).2]
        exact (ht m hm).2.2.2
      · intro j hj
        exact hs j hj
      · intro m hm
        exact (back_parts m hm).2
      · intro j hj
        apply sectorPeriod_injective (cutoffDimension B)
        rw [back_period (sectorComplementPeriod (cutoffDimension B) p j) (hs j hj),
          sectorPeriod_eq_prime_mul_complement _ p j, (Finset.mem_filter.mp hj).2.1]
      · intro m hm
        change g m = (cutoffPeriodAmplitude B
          (sectorPeriod (cutoffDimension B) (back m hm)) : ℂ) *
            (cutoffPeriodAmplitude B ((p : ℕ)^l.val *
              sectorComplementPeriod (cutoffDimension B) p (back m hm)) : ℂ)
        rw [back_period m hm, (back_parts m hm).2]
        exact (cutoffPrimeReducedEntry_amplitude B p i.val l.val m (ht m hm).2.1).symm
    _ = _ := by
      dsimp only [t, g]
      rw [← Finset.sum_filter, Finset.mul_sum, Finset.sum_div]


/-! ## Physical purity and arithmetic shells of the prime reduced state -/

/-- Reconstruction from the matrix coefficients of a specified finite
family of kets. It is the identity on the span of their outer products
when the family is orthonormal; completeness is not assumed. -/
noncomputable def ketFamilyReconstruction (N : ℕ) {ι : Type*} [Fintype ι]
    (b : ι → Fin N → ℂ) : RegisterMatrix N →ₗ[ℂ] RegisterMatrix N where
  toFun A := ∑ i, ∑ j, (ketPair N (b i) (A *ᵥ b j)) • ketOuter N (b i) (b j)
  map_add' A B := by
    simp only [Matrix.add_mulVec, ketPair_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [RingHom.id_apply, Matrix.smul_mulVec, ketPair_smul_right,
      mul_smul, Finset.smul_sum]

theorem ketFamilyReconstruction_rankOne (N : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → Fin N → ℂ) (hb : ∀ i j, ketPair N (b i) (b j) = if i = j then 1 else 0)
    (j k : ι) :
    ketFamilyReconstruction N b (ketOuter N (b j) (b k)) = ketOuter N (b j) (b k) := by
  classical
  change (∑ i, ∑ l, (ketPair N (b i) (ketOuter N (b j) (b k) *ᵥ b l)) •
    ketOuter N (b i) (b l)) = _
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single k]
    · simp [ketOuter_mulVec, ketPair_smul_right, hb]
    · intro l _ hl
      rw [ketOuter_mulVec, ketPair_smul_right, hb k l, if_neg (Ne.symm hl),
        zero_mul, zero_smul]
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro l _
    rw [ketOuter_mulVec, ketPair_smul_right, hb i j, if_neg hi, mul_zero, zero_smul]
  · simp

/-- The selected local sector family, at the physical origin. -/
noncomputable def cutoffPrimeSectorVector (B : ℕ) (p : (cutoffDimension B).primeFactors)
    (i : Fin ((cutoffDimension B).factorization p+1)) :
    Fin (primeRegisterDim (cutoffDimension B) p) → ℂ :=
  primeSectorVector (cutoffDimension B) (cutoffDimension_pos B) p i
    ⟨0, cutoffDimension_pos B⟩

theorem cutoffPrimeSectorVector_pair (B : ℕ) (p : (cutoffDimension B).primeFactors)
    (i j : Fin ((cutoffDimension B).factorization p+1)) :
    ketPair (primeRegisterDim (cutoffDimension B) p)
      (cutoffPrimeSectorVector B p i) (cutoffPrimeSectorVector B p j) =
      if i = j then 1 else 0 :=
  primeSectorVector_pair _ _ p i j _

/-- The full physical reduced operator is reconstructed by its
coefficients in the orthonormal family of local period vectors.
In particular no additional orthogonal directions contribute to its trace. -/
theorem cutoffPrimeReducedState_reconstruction (B : ℕ) (hB : 0 < B)
    (p : (cutoffDimension B).primeFactors) :
    cutoffPrimeReducedState B p =
      ∑ i : Fin ((cutoffDimension B).factorization p+1),
        ∑ j : Fin ((cutoffDimension B).factorization p+1),
          (cutoffPrimeReducedEntry B p i j) •
            ketOuter (primeRegisterDim (cutoffDimension B) p)
              (cutoffPrimeSectorVector B p i) (cutoffPrimeSectorVector B p j) := by
  classical
  let R := ketFamilyReconstruction (primeRegisterDim (cutoffDimension B) p)
    (cutoffPrimeSectorVector B p)
  have he : R (cutoffPrimeReducedState B p) = cutoffPrimeReducedState B p := by
    rw [cutoffPrimeReducedState_expansion B hB p]
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    by_cases h : ∀ q : ComplementIndex p, j q.val = k q.val
    · rw [if_pos h]
      change ketFamilyReconstruction _ (cutoffPrimeSectorVector B p)
          (ketOuter _ (cutoffPrimeSectorVector B p (j p)) (cutoffPrimeSectorVector B p (k p))) =
        ketOuter _ (cutoffPrimeSectorVector B p (j p)) (cutoffPrimeSectorVector B p (k p))
      exact ketFamilyReconstruction_rankOne _ _ (cutoffPrimeSectorVector_pair B p) _ _
    · rw [if_neg h, map_zero]
  exact he.symm

theorem trace_mul_ketOuter (N : ℕ) (A : RegisterMatrix N) (u v : Fin N → ℂ) :
    Matrix.trace (A * ketOuter N u v) = ketPair N v (A *ᵥ u) := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ketOuter, Matrix.of_apply,
    ketPair_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Purity of the actual reduced state is the trace of its square,
computed without assuming the sector family is a complete basis. -/
theorem cutoffPrimeReducedState_purity_sum (B : ℕ) (hB : 0 < B)
    (p : (cutoffDimension B).primeFactors) :
    Matrix.trace (cutoffPrimeReducedState B p * cutoffPrimeReducedState B p) =
      ∑ i : Fin ((cutoffDimension B).factorization p+1),
        ∑ j : Fin ((cutoffDimension B).factorization p+1),
          cutoffPrimeReducedEntry B p i j * cutoffPrimeReducedEntry B p j i := by
  classical
  let A := cutoffPrimeReducedState B p
  calc
    _ = Matrix.trace (A * (∑ i : Fin ((cutoffDimension B).factorization p+1),
        ∑ j : Fin ((cutoffDimension B).factorization p+1),
          (cutoffPrimeReducedEntry B p i j) •
            ketOuter (primeRegisterDim (cutoffDimension B) p)
              (cutoffPrimeSectorVector B p i) (cutoffPrimeSectorVector B p j))) :=
      congrArg (fun M => Matrix.trace (A * M)) (cutoffPrimeReducedState_reconstruction B hB p)
    _ = _ := by
      rw [Matrix.mul_sum, Matrix.trace_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.mul_sum, Matrix.trace_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.mul_smul, Matrix.trace_smul, trace_mul_ketOuter] <;> rfl

/-- The real restricted totient ratio which occurs at the maximum
of two local period exponents in the exact reduced matrix. -/
@[expose] noncomputable def cutoffPrimeTotientRatio (B p j : ℕ) : ℝ :=
  (∑ m ∈ Finset.Icc 1 (B/(p^j)), if m.Coprime p then (Nat.totient m : ℝ) else 0) /
    (cutoffTotientWeight B : ℝ)

/-- Export the real shell-ratio formula without introducing a dependency
from the physical register to the classical arithmetic module. -/
theorem cutoffPrimeTotientRatio_eq_sum (B p j : ℕ) :
    cutoffPrimeTotientRatio B p j =
      (∑ m ∈ Finset.Icc 1 (B/(p^j)), if m.Coprime p then (Nat.totient m : ℝ) else 0) /
        (cutoffTotientWeight B : ℝ) := rfl

theorem cutoffPrimeReducedEntry_real (B : ℕ) (hB : 0 < B)
    (p : (cutoffDimension B).primeFactors)
    (i l : Fin ((cutoffDimension B).factorization p+1)) :
    cutoffPrimeReducedEntry B p i l =
      ((Real.sqrt (Nat.totient ((p : ℕ)^i.val) : ℝ) *
        Real.sqrt (Nat.totient ((p : ℕ)^l.val) : ℝ) *
          cutoffPrimeTotientRatio B p (max i.val l.val) : ℝ) : ℂ) := by
  classical
  rw [cutoffPrimeReducedEntry_exact B hB p i l]
  unfold cutoffPrimeTotientRatio
  have he : ((∑ m ∈ Finset.Icc 1 (B/((p : ℕ)^(max i.val l.val))),
      if m.Coprime (p : ℕ) then (Nat.totient m : ℝ) else 0 : ℝ) : ℂ) =
      ∑ m ∈ Finset.Icc 1 (B/((p : ℕ)^(max i.val l.val))),
        if m.Coprime (p : ℕ) then (Nat.totient m : ℂ) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    push_cast <;> rfl
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_div, he]
  push_cast <;> ring

/-- All reduced sector entries are real and their products in the
trace of the square are totient weights times a squared ratio. -/
theorem cutoffPrimeReducedEntry_product (B : ℕ) (hB : 0 < B)
    (p : (cutoffDimension B).primeFactors)
    (i l : Fin ((cutoffDimension B).factorization p+1)) :
    cutoffPrimeReducedEntry B p i l * cutoffPrimeReducedEntry B p l i =
      (((Nat.totient ((p : ℕ)^i.val) : ℝ) *
        (Nat.totient ((p : ℕ)^l.val) : ℝ) *
          cutoffPrimeTotientRatio B p (max i.val l.val)^2 : ℝ) : ℂ) := by
  rw [cutoffPrimeReducedEntry_real B hB p i l, cutoffPrimeReducedEntry_real B hB p l i,
    max_comm l.val i.val, ← Complex.ofReal_mul]
  congr 1
  calc
    _ = Real.sqrt (Nat.totient ((p : ℕ)^i.val) : ℝ)^2 *
        Real.sqrt (Nat.totient ((p : ℕ)^l.val) : ℝ)^2 *
          cutoffPrimeTotientRatio B p (max i.val l.val)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]

/-- Real purity and linear entropy of the independently constructed
prime reduced physical density operator. -/
noncomputable def cutoffPrimePurity (B : ℕ) (p : (cutoffDimension B).primeFactors) : ℝ :=
  (Matrix.trace (cutoffPrimeReducedState B p * cutoffPrimeReducedState B p)).re

@[expose] noncomputable def cutoffPrimeLinearEntropy (B : ℕ) (p : (cutoffDimension B).primeFactors) : ℝ :=
  1 - cutoffPrimePurity B p

theorem cutoffPrimePurity_exact (B : ℕ) (hB : 0 < B)
    (p : (cutoffDimension B).primeFactors) :
    cutoffPrimePurity B p =
      ∑ i : Fin ((cutoffDimension B).factorization p+1),
        ∑ l : Fin ((cutoffDimension B).factorization p+1),
          (Nat.totient ((p : ℕ)^i.val) : ℝ) * (Nat.totient ((p : ℕ)^l.val) : ℝ) *
            cutoffPrimeTotientRatio B p (max i.val l.val)^2 := by
  classical
  unfold cutoffPrimePurity
  rw [cutoffPrimeReducedState_purity_sum B hB p]
  simp_rw [cutoffPrimeReducedEntry_product B hB p]
  have he : ((∑ i : Fin ((cutoffDimension B).factorization p+1),
      ∑ l : Fin ((cutoffDimension B).factorization p+1),
        (Nat.totient ((p : ℕ)^i.val) : ℝ) * (Nat.totient ((p : ℕ)^l.val) : ℝ) *
          cutoffPrimeTotientRatio B p (max i.val l.val)^2 : ℝ) : ℂ) =
      ∑ i : Fin ((cutoffDimension B).factorization p+1),
        ∑ l : Fin ((cutoffDimension B).factorization p+1),
          (((Nat.totient ((p : ℕ)^i.val) : ℝ) * (Nat.totient ((p : ℕ)^l.val) : ℝ) *
            cutoffPrimeTotientRatio B p (max i.val l.val)^2 : ℝ) : ℂ) := by
    push_cast <;> rfl
  rw [← he, Complex.ofReal_re]

/-- Sum over a square of indices, grouped by the larger index.
The cumulative weight squared counts the entire square, so the
difference of successive squares is exactly its outer shell. -/
theorem sum_max_weighted_range (r : ℕ) (w g : ℕ → ℝ) :
    (∑ i ∈ Finset.range r, ∑ j ∈ Finset.range r, w i*w j*g (max i j)) =
      ∑ k ∈ Finset.range r,
        ((∑ i ∈ Finset.range (k+1), w i)^2 - (∑ i ∈ Finset.range k, w i)^2) * g k := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ (fun i => ∑ j ∈ Finset.range (r+1), w i*w j*g (max i j)),
      Finset.sum_range_succ (fun k =>
        ((∑ i ∈ Finset.range (k+1), w i)^2 - (∑ i ∈ Finset.range k, w i)^2) * g k)]
    have hl : (∑ i ∈ Finset.range r, ∑ j ∈ Finset.range (r+1), w i*w j*g (max i j)) =
        (∑ i ∈ Finset.range r, ∑ j ∈ Finset.range r, w i*w j*g (max i j)) +
          (∑ i ∈ Finset.range r, w i)*w r*g r := by
      calc
        _ = ∑ i ∈ Finset.range r,
            ((∑ j ∈ Finset.range r, w i*w j*g (max i j)) + w i*w r*g r) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_range_succ, max_eq_right (Finset.mem_range.mp hi).le]
        _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_mul]
    have hr : (∑ j ∈ Finset.range (r+1), w r*w j*g (max r j)) =
        w r*(∑ j ∈ Finset.range r, w j)*g r + w r*w r*g r := by
      rw [Finset.sum_range_succ, max_self]
      congr 1
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      rw [max_eq_left (Finset.mem_range.mp hj).le]
    rw [hl, hr, ih, Finset.sum_range_succ (fun i => w i)]
    ring

/-- The total totient multiplicity of the local periods through p^j
is exactly the dimension of that period register. -/
theorem primePowerTotient_cumulative (p j : ℕ) (hp : p.Prime) :
    (∑ i ∈ Finset.range (j+1), (Nat.totient (p^i) : ℝ)) = (p : ℝ)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, Nat.totient_prime_pow_succ hp,
      Nat.cast_mul, Nat.cast_sub hp.pos]
    push_cast
    rw [pow_succ]
    ring

/-- The arithmetic weight of the shell with maximum exponent j. -/
noncomputable def primePurityShellWeight (p j : ℕ) : ℝ :=
  if j = 0 then 1 else ((p : ℝ)^j)^2 - ((p : ℝ)^(j-1))^2

theorem primePurityShellWeight_eq_cumulative (p j : ℕ) (hp : p.Prime) :
    ((∑ i ∈ Finset.range (j+1), (Nat.totient (p^i) : ℝ))^2 -
      (∑ i ∈ Finset.range j, (Nat.totient (p^i) : ℝ))^2) = primePurityShellWeight p j := by
  cases j with
  | zero => simp [primePurityShellWeight]
  | succ j =>
    rw [primePowerTotient_cumulative p (j+1) hp, primePowerTotient_cumulative p j hp]
    simp [primePurityShellWeight]

/-- Exact one-dimensional shell formula for the physical purity. -/
theorem cutoffPrimePurity_shell (B : ℕ) (hB : 0 < B)
    (p : (cutoffDimension B).primeFactors) :
    cutoffPrimePurity B p =
      ∑ j ∈ Finset.range ((cutoffDimension B).factorization p+1),
        primePurityShellWeight p j * cutoffPrimeTotientRatio B p j^2 := by
  classical
  let r := (cutoffDimension B).factorization p+1
  have he : cutoffPrimePurity B p =
      ∑ i ∈ Finset.range r, ∑ l ∈ Finset.range r,
        (Nat.totient ((p : ℕ)^i) : ℝ) * (Nat.totient ((p : ℕ)^l) : ℝ) *
          cutoffPrimeTotientRatio B p (max i l)^2 := by
    rw [cutoffPrimePurity_exact B hB p]
    change (∑ i : Fin r, ∑ l : Fin r,
        (Nat.totient ((p : ℕ)^i.val) : ℝ) * (Nat.totient ((p : ℕ)^l.val) : ℝ) *
          cutoffPrimeTotientRatio B p (max i.val l.val)^2) = _
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ∑ l : Fin r,
        (Nat.totient ((p : ℕ)^i) : ℝ) * (Nat.totient ((p : ℕ)^l.val) : ℝ) *
          cutoffPrimeTotientRatio B p (max i l.val)^2)]
    apply Finset.sum_congr rfl
    intro i _
    exact Fin.sum_univ_eq_sum_range (fun l : ℕ =>
        (Nat.totient ((p : ℕ)^i) : ℝ) * (Nat.totient ((p : ℕ)^l) : ℝ) *
          cutoffPrimeTotientRatio B p (max i l)^2) r
  rw [he, sum_max_weighted_range r (fun i => (Nat.totient ((p : ℕ)^i) : ℝ))
    (fun j => cutoffPrimeTotientRatio B p j^2)]
  apply Finset.sum_congr rfl
  intro j _
  rw [primePurityShellWeight_eq_cumulative _ j (Nat.prime_of_mem_primeFactors p.property)]

/-- The nonzero limiting purity shells telescope after the squared
geometric decay from the arithmetic totient ratios is inserted. -/
theorem primePurityShellWeight_scaled_succ (p j : ℕ) (hp : 0 < p) :
    primePurityShellWeight p (j+1) * (1 / ((p : ℝ)^(j+1))^2)^2 =
      1 / ((p : ℝ)^(j+1))^2 - 1 / ((p : ℝ)^(j+2))^2 := by
  unfold primePurityShellWeight
  rw [if_neg (by omega : j+1 ≠ 0), show j+1-1 = j by omega,
    show j+2 = j+1+1 by omega, pow_succ (p : ℝ) (j+1), pow_succ (p : ℝ) j]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hj0 : (p : ℝ)^j ≠ 0 := pow_ne_zero _ hp0
  field_simp [hp0, hj0] <;> ring

/-- Finite geometric shell sum for the limiting kernel, before the
common density ratio is squared. This determines its total mass as
1 + p^(-2) when p is prime, with an explicit tail. -/
theorem primePurityShellWeight_scaled_sum (p r : ℕ) (hp : 0 < p) :
    (∑ j ∈ Finset.range (r+1),
      primePurityShellWeight p j * (1 / ((p : ℝ)^j)^2)^2) =
      1 + 1/(p : ℝ)^2 - 1/((p : ℝ)^(r+1))^2 := by
  induction r with
  | zero => simp [primePurityShellWeight]
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, primePurityShellWeight_scaled_succ p r hp]
    ring



/-- The arithmetic shell weight is nonnegative and at most the square
of the cumulative multiplicity. These bounds are exported for the
dominated-convergence argument in the independent arithmetic module. -/
theorem primePurityShellWeight_bounds (p j : ℕ) (hp : 1 ≤ p) :
    0 ≤ primePurityShellWeight p j ∧
      primePurityShellWeight p j ≤ ((p : ℝ)^j)^2 := by
  cases j with
  | zero => simp [primePurityShellWeight]
  | succ j =>
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have hpow : (p : ℝ)^j ≤ (p : ℝ)^(j+1) := by
      rw [pow_succ]
      calc
        _ = (p : ℝ)^j*1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpR (by positivity)
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (p : ℝ)^j) hpow 2
    have hj : Nat.succ j ≠ 0 := Nat.succ_ne_zero _
    simp only [primePurityShellWeight, if_neg hj, Nat.succ_sub_one]
    exact ⟨sub_nonneg.mpr hsq, sub_le_self _ (sq_nonneg _)⟩


/-! ## Nonseparability across a physical prime bipartition -/

/-- Separability of the actual pure cutoff ket across the chosen prime
and its whole complementary physical register, with no product
assumption on the complementary ket itself. -/
def cutoffPrimeSeparable (B : ℕ) (p : (cutoffDimension B).primeFactors) : Prop :=
  ∃ (u : Fin (primeRegisterDim (cutoffDimension B) p) → ℂ)
    (v : PrimeComplement (cutoffDimension B) p → ℂ),
    ∀ x z, cutoffState B
      ((primeBipartitionEquiv (cutoffDimension B) (cutoffDimension_pos B) p).symm
        (x,z)) = u x * v z

/-- A factorized physical ket gives a scalar multiple of a local
rank-one density. Hence every two-by-two principal minor in any family
of local vectors vanishes, in particular in the period-sector family. -/
theorem cutoffPrimeReducedEntry_minor_zero_of_separable (B : ℕ)
    (p : (cutoffDimension B).primeFactors)
    (h : cutoffPrimeSeparable B p)
    (i l : Fin ((cutoffDimension B).factorization p+1)) :
    cutoffPrimeReducedEntry B p i i * cutoffPrimeReducedEntry B p l l =
      cutoffPrimeReducedEntry B p i l * cutoffPrimeReducedEntry B p l i := by
  classical
  unfold cutoffPrimeSeparable at h
  rcases h with ⟨u,v,hprod⟩
  let c : ℂ := ∑ z : PrimeComplement (cutoffDimension B) p, v z * star (v z)
  have hρ : cutoffPrimeReducedState B p =
      c • ketOuter (primeRegisterDim (cutoffDimension B) p) u u := by
    unfold cutoffPrimeReducedState
    ext x y
    simp only [partialTraceKetOuter, hprod, star_mul, Matrix.smul_apply,
      ketOuter, Matrix.of_apply, smul_eq_mul, c]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    ring
  simp only [cutoffPrimeReducedEntry, hρ, Matrix.smul_mulVec,
    ketPair_smul_right, ketOuter_mulVec]
  ring

/-! ## Explicit local Fourier eigenbases -/

/-- The canonical complex primitive root for a cyclic register. -/
noncomputable def localFourierRoot (N : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))

theorem localFourierRoot_primitive (N : ℕ) (hN : 0 < N) :
    IsPrimitiveRoot (localFourierRoot N) N :=
  Complex.isPrimitiveRoot_exp N hN.ne'

theorem localFourierRoot_power_period (N : ℕ) (hN : 0 < N) (i : Fin N) :
    (localFourierRoot N ^ i.val)^N = 1 := by
  rw [← pow_mul, Nat.mul_comm i.val N, pow_mul,
    (localFourierRoot_primitive N hN).pow_eq_one, one_pow]

/-- The normalized Fourier ket, with the positive exponential convention.
Its physical forward-shift eigenvalue is the inverse phase. -/
noncomputable def localFourierKet (N : ℕ) (i : Fin N) : Fin N → ℂ :=
  (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) • (fun x => (localFourierRoot N ^ i.val)^x.val)

theorem localFourierKet_eigen (N : ℕ) (hN : 0 < N) (i : Fin N) :
    cyclicTranslation N *ᵥ localFourierKet N i =
      (localFourierRoot N ^ i.val)⁻¹ • localFourierKet N i := by
  have hp := localFourierRoot_power_period N hN i
  have hz : localFourierRoot N ^ i.val ≠ 0 :=
    pow_ne_zero _ ((localFourierRoot_primitive N hN).ne_zero hN.ne')
  have hmod (m : ℕ) :
      (localFourierRoot N ^ i.val)^(m % N) =
        (localFourierRoot N ^ i.val)^m := by
    symm
    calc
      _ = (localFourierRoot N ^ i.val)^(m % N + N*(m/N)) :=
        congrArg (fun k : ℕ => (localFourierRoot N ^ i.val)^k)
          (Nat.mod_add_div m N).symm
      _ = _ := by rw [pow_add, pow_mul, hp, one_pow, mul_one]
  funext x
  obtain ⟨y,rfl⟩ := (finRotate N).surjective x
  rw [cyclicTranslation_mulVec_apply, Equiv.symm_apply_apply]
  have hy : finRotate N y = residueIndex N hN (y.val+1) := by
    rw [← finRotate_residueIndex, residueIndex_self]
  have hphase : (localFourierRoot N ^ i.val)^(finRotate N y).val =
      (localFourierRoot N ^ i.val)^y.val * localFourierRoot N ^ i.val := by
    rw [hy, residueIndex_val, hmod, pow_succ]
  simp only [localFourierKet, Pi.smul_apply, smul_eq_mul, hphase]
  field_simp [hz] <;> ring

theorem localFourierPhase_star_mul_self (N : ℕ) (hN : 0 < N) (i : Fin N) :
    star (localFourierRoot N ^ i.val) * localFourierRoot N ^ i.val = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    norm_pow, (localFourierRoot_primitive N hN).norm'_eq_one hN.ne']
  simp

/-- The Fourier kets are orthonormal in the actual coordinate pairing.
The geometric sum is zero for distinct phases even if their ratio is
not itself a primitive N-th root. -/
theorem localFourierKet_pair (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    ketPair N (localFourierKet N i) (localFourierKet N j) =
      if i = j then 1 else 0 := by
  classical
  let w : ℂ := star (localFourierRoot N ^ i.val) * localFourierRoot N ^ j.val
  have hw : w^N = 1 := by
    dsimp [w]
    rw [mul_pow, ← map_pow (starRingEnd ℂ), localFourierRoot_power_period N hN i,
      localFourierRoot_power_period N hN j]
    simp
  have hwiff : w = 1 ↔ i = j := by
    constructor
    · intro he
      have hi := localFourierPhase_star_mul_self N hN i
      have hn : star (localFourierRoot N ^ i.val) ≠ 0 := by
        intro h
        rw [h, zero_mul] at hi
        exact zero_ne_one hi
      have he' : localFourierRoot N ^ i.val = localFourierRoot N ^ j.val :=
        mul_left_cancel₀ hn (hi.trans he.symm)
      exact Fin.ext ((localFourierRoot_primitive N hN).pow_inj i.isLt j.isLt he')
    · rintro rfl
      exact localFourierPhase_star_mul_self N hN i
  have hs : (∑ x : Fin N, w^x.val) = if i = j then (N : ℂ) else 0 := by
    by_cases hij : i = j
    · rw [if_pos hij, hwiff.mpr hij]
      simp
    · rw [if_neg hij, Fin.sum_univ_eq_sum_range (fun k : ℕ => w^k)]
      have hn : 1-w ≠ 0 := sub_ne_zero.mpr (Ne.symm (fun h => hij (hwiff.mp h)))
      apply eq_zero_of_ne_zero_of_mul_left_eq_zero hn
      rw [mul_neg_geom_sum, hw, sub_self]
  unfold localFourierKet
  rw [ketPair_real_smul]
  have hr : ketPair N (fun x : Fin N => (localFourierRoot N ^ i.val)^x.val)
      (fun x : Fin N => (localFourierRoot N ^ j.val)^x.val) =
      ∑ x : Fin N, w^x.val := by
    rw [ketPair_apply]
    apply Finset.sum_congr rfl
    intro x _
    rw [star_pow, ← mul_pow]
  rw [hr, hs]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij]
    have hn : (0 : ℝ) < N := by exact_mod_cast hN
    have hsq : (Real.sqrt (N : ℝ))^2 = N := Real.sq_sqrt hn.le
    have hreal : (Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ))⁻¹ * (N : ℝ) = 1 := by
      field_simp [ne_of_gt (Real.sqrt_pos.2 hn)] <;> nlinarith
    exact_mod_cast hreal
  · rw [if_neg hij, if_neg hij, mul_zero]

theorem localFourierKet_symm (N : ℕ) (i x : Fin N) :
    localFourierKet N i x = localFourierKet N x i := by
  simp only [localFourierKet, Pi.smul_apply, smul_eq_mul, ← pow_mul]
  rw [Nat.mul_comm i.val x.val]

/-- The complete Fourier family resolves the identity of the physical
register, not merely the selected period-sector subspace. -/
theorem localFourierKet_resolution (N : ℕ) (hN : 0 < N) :
    (∑ i, ketOuter N (localFourierKet N i) (localFourierKet N i)) = 1 := by
  classical
  ext x y
  simp only [Matrix.sum_apply, ketOuter, Matrix.of_apply, Matrix.one_apply]
  calc
    _ = ketPair N (localFourierKet N y) (localFourierKet N x) := by
      rw [ketPair_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [localFourierKet_symm N i x, localFourierKet_symm N i y, mul_comm]
    _ = _ := by rw [localFourierKet_pair N hN]; by_cases h : x = y <;> simp [h, eq_comm]

/-- Orthogonality of the full product Fourier family, including the
empty product for the one-dimensional register. -/
theorem canonicalProductFourierKet_pair (N : ℕ) (hN : 0 < N)
    (i j : (p : N.primeFactors) → Fin (primeRegisterDim N p)) :
    ketPair N (productFourierKet N hN (fun p => localFourierKet (primeRegisterDim N p)) i)
      (productFourierKet N hN (fun p => localFourierKet (primeRegisterDim N p)) j) =
      if i = j then 1 else 0 := by
  classical
  unfold productFourierKet
  rw [productRegisterKet_pair]
  have he : (∏ p : N.primeFactors, ketPair (primeRegisterDim N p)
      (localFourierKet (primeRegisterDim N p) (i p))
      (localFourierKet (primeRegisterDim N p) (j p))) =
      ∏ p : N.primeFactors, (if i p = j p then (1 : ℂ) else 0) := by
    apply Finset.prod_congr rfl
    intro p _
    exact localFourierKet_pair _ (primeRegisterDim_pos N p) _ _
  rw [he]
  by_cases h : i = j
  · subst j
    simp
  · rw [if_neg h]
    have hex : ∃ p, i p ≠ j p := by
      by_contra! hh
      exact h (funext hh)
    obtain ⟨p,hp⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ p)
    rw [if_neg hp]

theorem canonicalProductFourierKet_resolution (N : ℕ) (hN : 0 < N) :
    (∑ i, ketOuter N
      (productFourierKet N hN (fun p => localFourierKet (primeRegisterDim N p)) i)
      (productFourierKet N hN (fun p => localFourierKet (primeRegisterDim N p)) i)) = 1 :=
  productFourierKet_resolution N hN _
    (fun p => localFourierKet_resolution _ (primeRegisterDim_pos N p))

/-- Complete product Fourier dephasing in the actual CRT factors. -/
noncomputable def canonicalProductFourierDephase (N : ℕ) (hN : 0 < N)
    (v : Fin N → ℂ) : RegisterMatrix N :=
  pureBasisDephase N (productFourierKet N hN (fun p => localFourierKet (primeRegisterDim N p))) v

theorem canonicalProductFourierDephase_coherence_zero (N : ℕ) (hN : 0 < N)
    (n : ℕ) (hn : 1 < n) (hd : n ∣ N) (a : Fin N) (v : Fin N → ℂ) :
    Matrix.trace (globalCoherenceObservable N hN n a *
      canonicalProductFourierDephase N hN v) = 0 := by
  unfold canonicalProductFourierDephase
  exact productFourierDephase_coherence_zero N hN n hn hd a _
    (fun p i => (localFourierRoot (primeRegisterDim N p) ^ i.val)⁻¹)
    (fun p i => localFourierKet_eigen _ (primeRegisterDim_pos N p) i) v

theorem canonicalProductFourierDephase_correlation_preserved (N : ℕ) (hN : 0 < N)
    (n : ℕ) (v : Fin N → ℂ) :
    Matrix.trace (globalCorrelationOperator N hN n *
      canonicalProductFourierDephase N hN v) =
      ketPair N v (globalCorrelationOperator N hN n *ᵥ v) := by
  unfold canonicalProductFourierDephase
  exact productFourierDephase_correlation_preserved N hN n _
    (fun p i => (localFourierRoot (primeRegisterDim N p) ^ i.val)⁻¹)
    (fun p i => localFourierKet_eigen _ (primeRegisterDim_pos N p) i)
    (fun p i => by rw [localFourierKet_pair _ (primeRegisterDim_pos N p)]; simp)
    (fun p => localFourierKet_resolution _ (primeRegisterDim_pos N p)) v

/-! ## Normalized convex mixture after complete Fourier dephasing -/

/-- For a normalized ket and a complete orthonormal family, the
dephased matrix is a convex combination of normalized rank-one
projectors, with the actual squared-overlap probabilities. -/
theorem pureBasisDephase_convex (N : ℕ) {ι : Type*} [Fintype ι]
    (b : ι → Fin N → ℂ) (v : Fin N → ℂ)
    (hb : ∀ i, ketPair N (b i) (b i) = 1)
    (hres : (∑ i, ketOuter N (b i) (b i)) = 1)
    (hv : ketPair N v v = 1) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      pureBasisDephase N b v = ∑ i, (w i : ℂ) • ketOuter N (b i) (b i) := by
  classical
  let w : ι → ℝ := fun i => Complex.normSq (ketPair N (b i) v)
  have hw (i : ι) : (w i : ℂ) = star (ketPair N (b i) v) * ketPair N (b i) v :=
    Complex.normSq_eq_conj_mul_self
  have ht (i : ι) : Matrix.trace (ketOuter N (b i) (b i)) = 1 := by
    simpa [hb i] using trace_mul_ketOuter_self N (1 : RegisterMatrix N) (b i)
  have htrace : Matrix.trace (pureBasisDephase N b v) = 1 := by
    have h := basisDephase_preserves_eigenObservable N b v (1 : RegisterMatrix N)
      (fun _ => 1) hb hres (fun i => by simp)
    simpa [hv] using h
  have hsum : ((∑ i, w i : ℝ) : ℂ) = 1 := by
    push_cast
    rw [← htrace, pureBasisDephase, Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.trace_smul, ht i, smul_eq_mul, mul_one]
    exact hw i
  refine ⟨w,fun i => Complex.normSq_nonneg _, ?_, ?_⟩
  · exact_mod_cast hsum
  · unfold pureBasisDephase
    apply Finset.sum_congr rfl
    intro i _
    rw [hw i]

/-- The canonical CRT Fourier dephasing of a normalized physical
ket is a separable mixture in the full prime tensor product: every
projector here comes from an actual product of normalized local kets. -/
theorem canonicalProductFourierDephase_convex (N : ℕ) (hN : 0 < N)
    (v : Fin N → ℂ) (hv : ketPair N v v = 1) :
    ∃ w : ((p : N.primeFactors) → Fin (primeRegisterDim N p)) → ℝ,
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      canonicalProductFourierDephase N hN v = ∑ i, (w i : ℂ) • ketOuter N
        (productFourierKet N hN (fun p => localFourierKet (primeRegisterDim N p)) i)
        (productFourierKet N hN (fun p => localFourierKet (primeRegisterDim N p)) i) := by
  unfold canonicalProductFourierDephase
  exact pureBasisDephase_convex N _ v
    (fun i => by rw [canonicalProductFourierKet_pair N hN] <;> simp)
    (canonicalProductFourierKet_resolution N hN) hv

/-- The elected coherently prepared cutoff ket has a normalized
separable Fourier-dephased mixture. -/
theorem cutoffFourierDephase_convex (B : ℕ) (hB : 0 < B) :
    ∃ w : ((p : (cutoffDimension B).primeFactors) →
      Fin (primeRegisterDim (cutoffDimension B) p)) → ℝ,
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      canonicalProductFourierDephase (cutoffDimension B) (cutoffDimension_pos B)
        (cutoffState B) = ∑ i, (w i : ℂ) • ketOuter (cutoffDimension B)
        (productFourierKet (cutoffDimension B) (cutoffDimension_pos B)
          (fun p => localFourierKet (primeRegisterDim (cutoffDimension B) p)) i)
        (productFourierKet (cutoffDimension B) (cutoffDimension_pos B)
          (fun p => localFourierKet (primeRegisterDim (cutoffDimension B) p)) i) :=
  canonicalProductFourierDephase_convex _ _ _ (cutoffState_normalized B hB)

/-! ## Nonseparability across arbitrary groups of prime registers -/

section GroupBipartition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Split the dependent physical coordinate tuple into any subset of
indices and its complement. -/
def groupCoordinateEquiv (d : ι → ℕ) (s : Finset ι) :
    ((p : ι) → Fin (d p)) ≃
      ((p : s) → Fin (d p.val)) ×
        ((p : (Finset.univ \ s : Finset ι)) → Fin (d p.val)) where
  toFun x := (fun p => x p.val, fun p => x p.val)
  invFun z p := if h : p ∈ s then z.1 ⟨p,h⟩
    else z.2 ⟨p,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩⟩
  left_inv x := by
    funext p
    by_cases h : p ∈ s <;> simp [h]
  right_inv z := by
    apply Prod.ext
    · funext p
      simp [p.property]
    · funext p
      have hp := (Finset.mem_sdiff.mp p.property).2
      simp [hp]

theorem group_prod_split (s : Finset ι) (f : ι → ℂ) :
    (∏ p, f p) =
      (∏ p : s, f p.val) * (∏ p : (Finset.univ \ s : Finset ι), f p.val) := by
  rw [Finset.prod_coe_sort s, Finset.prod_coe_sort (Finset.univ \ s), mul_comm]
  exact (Finset.prod_sdiff (Finset.subset_univ s)).symm

end GroupBipartition

abbrev GroupCoordinates (N : ℕ) (s : Finset N.primeFactors) :=
  (p : s) → Fin (primeRegisterDim N p.val)

noncomputable def groupBipartitionEquiv (N : ℕ) (hN : 0 < N)
    (s : Finset N.primeFactors) :
    Fin N ≃ GroupCoordinates N s × GroupCoordinates N (Finset.univ \ s) :=
  (primeCRTEquiv N hN).trans (groupCoordinateEquiv (primeRegisterDim N) s)

/-- Product factorization of the actual pure physical cutoff state
across a subset of its prime registers and the remaining registers.
The two group kets are arbitrary, not necessarily products internally. -/
def cutoffGroupSeparable (B : ℕ) (s : Finset (cutoffDimension B).primeFactors) : Prop :=
  ∃ (u : GroupCoordinates (cutoffDimension B) s → ℂ)
    (v : GroupCoordinates (cutoffDimension B) (Finset.univ \ s) → ℂ),
    ∀ x z, cutoffState B
      ((groupBipartitionEquiv (cutoffDimension B) (cutoffDimension_pos B) s).symm
        (x,z)) = u x * v z

/-- Overlap with a normalized physical product sector ket. -/
noncomputable def cutoffSectorOverlap (B : ℕ)
    (k : SectorLabels (cutoffDimension B)) : ℂ :=
  ketPair (cutoffDimension B)
    (globalProductKet (cutoffDimension B) (cutoffDimension_pos B) k
      ⟨0,cutoffDimension_pos B⟩) (cutoffState B)

/-- The overlap is supported exactly on the retained sectors, with
the amplitude derived from the genuine cutoff state expansion. -/
theorem cutoffSectorOverlap_eq (B : ℕ) (hB : 0 < B)
    (k : SectorLabels (cutoffDimension B)) :
    cutoffSectorOverlap B k =
      if sectorPeriod (cutoffDimension B) k ≤ B then (cutoffSectorAmplitude B k : ℂ)
      else 0 := by
  classical
  unfold cutoffSectorOverlap
  have hs : cutoffState B = ∑ j ∈ cutoffSectorLabels B,
      (cutoffSectorAmplitude B j : ℂ) •
        globalProductKet (cutoffDimension B) (cutoffDimension_pos B) j
          ⟨0,cutoffDimension_pos B⟩ := cutoffState_tensor_expansion B hB
  rw [hs, ketPair_sum_right]
  simp only [ketPair_smul_right, globalProductKet_pair]
  by_cases hk : k ∈ cutoffSectorLabels B
  · rw [if_pos ((mem_cutoffSectorLabels B k).mp hk)]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · exact fun h => (h hk).elim
  · rw [if_neg (fun h => hk ((mem_cutoffSectorLabels B k).mpr h))]
    apply Finset.sum_eq_zero
    intro j hj
    have hne : k ≠ j := by
      intro he
      subst j
      exact hk hj
    simp [hne]

/-- A group overlap with an arbitrary ket in one group. Its dependence
on sector labels is restricted to that group. -/
noncomputable def groupSectorOverlap (N : ℕ) (hN : 0 < N)
    (s : Finset N.primeFactors) (k : SectorLabels N) (a : Fin N)
    (u : GroupCoordinates N s → ℂ) : ℂ :=
  ∑ x : GroupCoordinates N s,
    star (∏ p : s, localSectorKet N hN p.val k a (x p)) * u x

theorem groupSectorOverlap_congr (N : ℕ) (hN : 0 < N)
    (s : Finset N.primeFactors) (j k : SectorLabels N) (a : Fin N)
    (u : GroupCoordinates N s → ℂ) (h : ∀ p ∈ s, j p = k p) :
    groupSectorOverlap N hN s j a u = groupSectorOverlap N hN s k a u := by
  unfold groupSectorOverlap
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg (fun z : ℂ => star z * u x)
  apply Finset.prod_congr rfl
  intro p _
  simp only [localSectorKet, h p.val p.property]

theorem globalProductKet_group_apply (N : ℕ) (hN : 0 < N)
    (s : Finset N.primeFactors) (k : SectorLabels N) (a : Fin N)
    (x : GroupCoordinates N s) (z : GroupCoordinates N (Finset.univ \ s)) :
    globalProductKet N hN k a ((groupBipartitionEquiv N hN s).symm (x,z)) =
      (∏ p : s, localSectorKet N hN p.val k a (x p)) *
        (∏ p : (Finset.univ \ s : Finset N.primeFactors),
          localSectorKet N hN p.val k a (z p)) := by
  classical
  let y := (groupBipartitionEquiv N hN s).symm (x,z)
  have he : groupBipartitionEquiv N hN s y = (x,z) :=
    (groupBipartitionEquiv N hN s).apply_symm_apply _
  have hx := congrArg Prod.fst he
  have hz := congrArg Prod.snd he
  change (fun p : s => primeCRTEquiv N hN y p.val) = x at hx
  change (fun p : (Finset.univ \ s : Finset N.primeFactors) =>
    primeCRTEquiv N hN y p.val) = z at hz
  change (∏ p : N.primeFactors,
    localSectorKet N hN p k a (primeCRTEquiv N hN y p)) = _
  rw [group_prod_split s]
  congr 1
  · apply Finset.prod_congr rfl
    intro p _
    rw [congrFun hx p]
  · apply Finset.prod_congr rfl
    intro p _
    rw [congrFun hz p]

/-- Physical tensor factorization implies factorization of all
measured product-sector overlaps. -/
theorem cutoffSectorOverlap_factor (B : ℕ) (s : Finset (cutoffDimension B).primeFactors)
    (u : GroupCoordinates (cutoffDimension B) s → ℂ)
    (v : GroupCoordinates (cutoffDimension B) (Finset.univ \ s) → ℂ)
    (h : ∀ x z, cutoffState B
      ((groupBipartitionEquiv (cutoffDimension B) (cutoffDimension_pos B) s).symm
        (x,z)) = u x * v z) (k : SectorLabels (cutoffDimension B)) :
    cutoffSectorOverlap B k =
      groupSectorOverlap (cutoffDimension B) (cutoffDimension_pos B) s k
        ⟨0,cutoffDimension_pos B⟩ u *
      groupSectorOverlap (cutoffDimension B) (cutoffDimension_pos B) (Finset.univ \ s) k
        ⟨0,cutoffDimension_pos B⟩ v := by
  classical
  let N := cutoffDimension B
  let e := groupBipartitionEquiv N (cutoffDimension_pos B) s
  let a : Fin N := ⟨0,cutoffDimension_pos B⟩
  unfold cutoffSectorOverlap
  rw [ketPair_apply]
  calc
    _ = ∑ w : GroupCoordinates N s × GroupCoordinates N (Finset.univ \ s),
        star (globalProductKet N (cutoffDimension_pos B) k a (e.symm w)) *
          cutoffState B (e.symm w) := by
      exact Fintype.sum_equiv e _ _ (fun x => by rw [e.symm_apply_apply x])
    _ = _ := by
      rw [Fintype.sum_prod_type]
      unfold groupSectorOverlap
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      change star (globalProductKet N (cutoffDimension_pos B) k a (e.symm (x,z))) *
        cutoffState B (e.symm (x,z)) = _
      rw [show e = groupBipartitionEquiv N (cutoffDimension_pos B) s from rfl,
        globalProductKet_group_apply, h x z, star_mul]
      ring

/-- A factorized physical state forces the rectangle identity for
four labels agreeing along the respective sides of the partition. -/
theorem cutoffSectorOverlap_rectangle (B : ℕ) (s : Finset (cutoffDimension B).primeFactors)
    (h : cutoffGroupSeparable B s)
    (j00 j01 j10 j11 : SectorLabels (cutoffDimension B))
    (h0 : ∀ p ∈ s, j00 p = j01 p) (h1 : ∀ p ∈ s, j10 p = j11 p)
    (g0 : ∀ p ∈ Finset.univ \ s, j00 p = j10 p)
    (g1 : ∀ p ∈ Finset.univ \ s, j01 p = j11 p) :
    cutoffSectorOverlap B j00 * cutoffSectorOverlap B j11 =
      cutoffSectorOverlap B j01 * cutoffSectorOverlap B j10 := by
  obtain ⟨u,v,hh⟩ := h
  simp only [cutoffSectorOverlap_factor B s u v hh]
  rw [groupSectorOverlap_congr _ _ s j00 j01 _ u h0,
    groupSectorOverlap_congr _ _ s j10 j11 _ u h1,
    groupSectorOverlap_congr _ _ (Finset.univ \ s) j00 j10 _ v g0,
    groupSectorOverlap_congr _ _ (Finset.univ \ s) j01 j11 _ v g1]
  ring

/-- Put the maximal exponent at each chosen index and zero elsewhere. -/
def topSectorLabel (N : ℕ) (s : Finset N.primeFactors) : SectorLabels N :=
  fun p => if p ∈ s then ⟨N.factorization p, Nat.lt_succ_self _⟩ else 0

theorem topSectorLabel_period (N : ℕ) (s : Finset N.primeFactors) :
    sectorPeriod N (topSectorLabel N s) =
      ∏ p ∈ s, (p : ℕ)^N.factorization p := by
  classical
  rw [sectorPeriod_eq]
  calc
    _ = ∏ p : N.primeFactors, if p ∈ s then (p : ℕ)^N.factorization p else 1 := by
      apply Finset.prod_congr rfl
      intro p _
      by_cases hp : p ∈ s <;> simp [topSectorLabel,hp]
    _ = _ := by
      have he : (Finset.univ : Finset N.primeFactors).filter (fun p => p ∈ s) = s := by
        ext p
        simp
      rw [← Finset.prod_filter, he]

/-- Every largest allowed prime power is itself retained, but its
square exceeds the cutoff. -/
theorem cutoff_maxPrimePower_bounds (B : ℕ) (hB : 0 < B)
    (p : (cutoffDimension B).primeFactors) :
    (p : ℕ)^(cutoffDimension B).factorization p ≤ B ∧
      B < ((p : ℕ)^(cutoffDimension B).factorization p)^2 := by
  obtain ⟨hp,hpB⟩ := (mem_cutoffDimension_primeFactors B (p : ℕ) hB).mp p.property
  rw [cutoffDimension_factorization B p hB hp]
  let e := Nat.log (p : ℕ) B
  have he : 1 ≤ e := (Nat.le_log_iff_pow_le hp.one_lt hB.ne').mpr (by simpa using hpB)
  have hnext : B < (p : ℕ)^(e+1) := by
    by_contra! h
    have hh := (Nat.le_log_iff_pow_le hp.one_lt hB.ne').mpr h
    change e+1 ≤ e at hh
    omega
  have hle : (p : ℕ) ≤ (p : ℕ)^e := by
    calc
      (p : ℕ) = (p : ℕ)^1 := by simp
      _ ≤ _ := pow_le_pow_right₀ hp.one_lt.le he
  refine ⟨Nat.pow_log_le_self _ hB.ne', hnext.trans_le ?_⟩
  rw [pow_succ, pow_two]
  exact Nat.mul_le_mul_left _ hle

theorem cutoffSectorOverlap_ne_zero (B : ℕ) (hB : 0 < B)
    (k : SectorLabels (cutoffDimension B)) (hk : sectorPeriod (cutoffDimension B) k ≤ B) :
    cutoffSectorOverlap B k ≠ 0 := by
  rw [cutoffSectorOverlap_eq B hB k, if_pos hk]
  intro hz
  have hsq := cutoffSectorAmplitude_sq B k
  rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hsq
  have hφ : (Nat.totient (sectorPeriod (cutoffDimension B) k) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (sectorPeriod_pos _ k)).ne'
  have hD : (cutoffTotientWeight B : ℂ) ≠ 0 := by
    exact_mod_cast (cutoffTotientWeight_pos B hB).ne'
  exact (div_ne_zero hφ hD) hsq.symm

/-- Every nontrivial bipartition of the prime registers of the actual
coherent cutoff state is nonseparable. Two maximal prime powers,
one from either side, witness an excluded corner of the sector
amplitude rectangle, while the other three corners are retained. -/
theorem cutoffGroup_nonseparable (B : ℕ) (hB : 3 ≤ B)
    (s : Finset (cutoffDimension B).primeFactors)
    (hs : s.Nonempty) (ht : (Finset.univ \ s).Nonempty) :
    ¬ cutoffGroupSeparable B s := by
  classical
  intro hsep
  have hB0 : 0 < B := by omega
  obtain ⟨p,hp⟩ := hs
  obtain ⟨q,hq⟩ := ht
  have hqs : q ∉ s := (Finset.mem_sdiff.mp hq).2
  have hpq : p ≠ q := by
    intro h
    subst q
    exact hqs hp
  let N := cutoffDimension B
  let a := (p : ℕ)^N.factorization p
  let b := (q : ℕ)^N.factorization q
  have ha : a ≤ B ∧ B < a^2 := cutoff_maxPrimePower_bounds B hB0 p
  have hb : b ≤ B ∧ B < b^2 := cutoff_maxPrimePower_bounds B hB0 q
  have hab : B < a*b := by
    rcases le_total a b with h | h
    · exact ha.2.trans_le (by rw [pow_two]; exact Nat.mul_le_mul_left _ h)
    · exact hb.2.trans_le (by rw [pow_two]; exact Nat.mul_le_mul_right _ h)
  let j00 := topSectorLabel N ∅
  let j01 := topSectorLabel N {q}
  let j10 := topSectorLabel N {p}
  let j11 := topSectorLabel N {p,q}
  have e01 : sectorPeriod N j01 = b := by simp [j01,topSectorLabel_period,b]
  have e10 : sectorPeriod N j10 = a := by simp [j10,topSectorLabel_period,a]
  have e11 : sectorPeriod N j11 = a*b := by
    change sectorPeriod N (topSectorLabel N {p,q}) = a*b
    rw [topSectorLabel_period, Finset.prod_insert (by simpa using hpq),
      Finset.prod_singleton]
  have hminor := cutoffSectorOverlap_rectangle B s hsep j00 j01 j10 j11
    (by
      intro r hr
      have hn : r ≠ q := by intro h; subst r; exact hqs hr
      simp [j00,j01,topSectorLabel,hn])
    (by
      intro r hr
      have hn : r ≠ q := by intro h; subst r; exact hqs hr
      simp [j10,j11,topSectorLabel,hn])
    (by
      intro r hr
      have hn : r ≠ p := by intro h; subst r; exact (Finset.mem_sdiff.mp hr).2 hp
      simp [j00,j10,topSectorLabel,hn])
    (by
      intro r hr
      have hn : r ≠ p := by intro h; subst r; exact (Finset.mem_sdiff.mp hr).2 hp
      simp [j01,j11,topSectorLabel,hn])
  have hz : cutoffSectorOverlap B j11 = 0 := by
    rw [cutoffSectorOverlap_eq B hB0, if_neg (by rw [e11]; exact not_le_of_gt hab)]
  rw [hz,mul_zero] at hminor
  exact (mul_ne_zero
    (cutoffSectorOverlap_ne_zero B hB0 j01 (by rw [e01]; exact hb.1))
    (cutoffSectorOverlap_ne_zero B hB0 j10 (by rw [e10]; exact ha.1))) hminor.symm

end QuantumRegister
end TruncatedSieveFlux
