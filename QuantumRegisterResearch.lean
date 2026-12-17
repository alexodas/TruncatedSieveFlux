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

end QuantumRegister
end TruncatedSieveFlux
