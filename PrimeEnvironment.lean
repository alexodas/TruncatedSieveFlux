module

public import PrimeMarginalCRT
public import Mathlib.LinearAlgebra.Matrix.Rank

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

/-! ## Exact recovery on a coordinate code

An injection e labels the logical basis by physical coordinates. The
decoder compresses to those coordinates and sends each unused coordinate
to a fixed logical basis state. No outcome is discarded.
-/

section Recovery

open Matrix
open scoped Matrix

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def inclusion (e : κ ↪ ι) : Matrix ι κ ℂ :=
  Matrix.of fun i a => if i = e a then 1 else 0

def reset (e : κ ↪ ι) (a₀ : κ) (t : ι) : Matrix κ ι ℂ :=
  Matrix.of fun a i =>
    if i = t then (if ∃ b, e b = t then 0 else if a = a₀ then 1 else 0) else 0

def decode (e : κ ↪ ι) (a₀ : κ) (Y : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  (inclusion e)ᴴ * Y * inclusion e +
    ∑ t : ι, reset e a₀ t * Y * (reset e a₀ t)ᴴ

theorem inclusion_isometry (e : κ ↪ ι) :
    (inclusion e)ᴴ * inclusion e = 1 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (e a)]
  · simp [Matrix.conjTranspose_apply, inclusion, Matrix.one_apply, e.injective.eq_iff]
  · intro i _ hi
    simp [Matrix.conjTranspose_apply, inclusion, hi]
  · simp

private theorem reset_product (e : κ ↪ ι) (a₀ : κ) (t i j : ι) :
    ((reset e a₀ t)ᴴ * reset e a₀ t) i j =
      if i = t then (if j = t then (if ∃ b, e b = t then 0 else 1) else 0) else 0 := by
  by_cases hi : i = t
  · subst i
    by_cases hj : j = t
    · subst j
      rw [Matrix.mul_apply, Finset.sum_eq_single a₀]
      · by_cases h : ∃ b, e b = t <;>
          simp [Matrix.conjTranspose_apply, reset, h]
      · intro a _ ha
        simp [Matrix.conjTranspose_apply, reset, ha]
      · simp
    · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, reset, hj]
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, reset, hi]

/-- Completeness of the compression branch and all reset branches. -/
theorem decoder_complete (e : κ ↪ ι) (a₀ : κ) :
    ((inclusion e)ᴴ)ᴴ * (inclusion e)ᴴ +
      (∑ t : ι, (reset e a₀ t)ᴴ * reset e a₀ t) = 1 := by
  rw [Matrix.conjTranspose_conjTranspose]
  ext i j
  simp only [Matrix.add_apply, Matrix.sum_apply, reset_product,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases h : ∃ b, e b = i
  · obtain ⟨b, rfl⟩ := h
    have hex : ∃ a, e a = e b := ⟨b, rfl⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · by_cases hj : j = e b
      · subst j
        simp [Matrix.conjTranspose_apply, inclusion, hex]
      · simp [Matrix.conjTranspose_apply, inclusion, hex, hj, Ne.symm hj, Matrix.one_apply]
    · intro a _ ha
      have hba : e b ≠ e a := fun hba => ha (e.injective hba.symm)
      simp [inclusion, hba]
    · simp
  · have hn : ∀ a, i ≠ e a := fun a ha => h ⟨a, ha.symm⟩
    by_cases hj : j = i
    · subst j
      simp [Matrix.mul_apply, inclusion, hn, h]
    · simp [Matrix.mul_apply, inclusion, Matrix.one_apply, hn, h, hj, Ne.symm hj]

private theorem reset_inclusion (e : κ ↪ ι) (a₀ : κ) (t : ι) :
    reset e a₀ t * inclusion e = 0 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (e b)]
  · by_cases ht : e b = t
    · have he : ∃ c, e c = t := ⟨b, ht⟩
      simp [inclusion, reset, he]
    · simp [inclusion, reset, ht]
  · intro i _ hi
    simp [inclusion, hi]
  · simp

theorem decode_encoded (e : κ ↪ ι) (a₀ : κ) (X : Matrix κ κ ℂ) :
    decode e a₀ (inclusion e * X * (inclusion e)ᴴ) = X := by
  unfold decode
  have hz : ∀ t, reset e a₀ t * (inclusion e * X * (inclusion e)ᴴ) = 0 := by
    intro t
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, reset_inclusion, Matrix.zero_mul, Matrix.zero_mul]
  simp only [hz, Matrix.zero_mul, Finset.sum_const_zero, add_zero]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, inclusion_isometry, Matrix.one_mul,
    Matrix.mul_assoc, inclusion_isometry, Matrix.mul_one]

private theorem encoded_row (e : κ ↪ ι) (X : Matrix κ κ ℂ) (i j : ι)
    (h : (inclusion e * X * (inclusion e)ᴴ) i j ≠ 0) : ∃ a, e a = i := by
  by_contra hn
  have hi : ∀ a, i ≠ e a := fun a ha => hn ⟨a, ha.symm⟩
  apply h
  simp [Matrix.mul_apply, inclusion, hi]

/-- Every input matrix is recovered exactly when all code coordinates
belong to one residual class. -/
theorem recover_class (B Q : ℕ) (m : ι → ℕ)
    (hm : ∀ i, 0 < m i ∧ m i ≤ B) (e : κ ↪ ι) (a₀ : κ)
    (hc : ∀ a b, residues (B / m (e a)) Q = residues (B / m (e b)) Q)
    (X : Matrix κ κ ℂ) :
    decode e a₀ (channel B Q m (inclusion e * X * (inclusion e)ᴴ)) = X := by
  have hs : ∀ i j, (inclusion e * X * (inclusion e)ᴴ) i j ≠ 0 →
      residues (B / m i) Q = residues (B / m j) Q := by
    intro i j hij
    obtain ⟨a, rfl⟩ := encoded_row e X i j hij
    have hj : ∃ b, e b = j := by
      by_contra hn
      have hne : ∀ b, j ≠ e b := fun b hb => hn ⟨b, hb.symm⟩
      apply hij
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, inclusion, hne]
    obtain ⟨b, rfl⟩ := hj
    exact hc a b
  rw [channel_fixed B Q m hm _ hs, decode_encoded]

#print axioms inclusion_isometry
#print axioms decoder_complete
#print axioms recover_class

end Recovery

/-! ## A necessary condition for arbitrary exact recovery

A finite family implementing the identity on all logical matrices has
only scalar Kraus operators. This applies to the composite of an encoder,
the physical channel and a decoder, regardless of the choice of basis.
-/

section Converse

open Matrix
open scoped Matrix

variable {τ κ : Type} [Fintype κ] [DecidableEq κ]

private theorem zero_of_sum_squares (T : Finset τ) (z : τ → ℂ)
    (h : (∑ t ∈ T, z t * star (z t)) = 0) (t : τ) (ht : t ∈ T) :
    z t = 0 := by
  have hr := congrArg Complex.re h
  simp only [Complex.re_sum, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.zero_re] at hr
  have hle : ‖z t‖ ^ 2 ≤ ∑ u ∈ T, ‖z u‖ ^ 2 :=
    Finset.single_le_sum (f := fun u => ‖z u‖ ^ 2) (fun u _ => sq_nonneg _) ht
  rw [hr] at hle
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (z t)])

private def unitEntry (a b : κ) : Matrix κ κ ℂ :=
  Matrix.of fun i j => if i = a then (if j = b then 1 else 0) else 0

private theorem unitEntry_action (A : Matrix κ κ ℂ) (a b i j : κ) :
    (A * unitEntry a b * Aᴴ) i j = A i a * star (A j b) := by
  have col (k : κ) : (A * unitEntry a b) i k = if k = b then A i a else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · by_cases hk : k = b <;> simp [unitEntry, hk]
    · intro l _ hl
      simp [unitEntry, hl]
    · simp
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · simp [col, Matrix.conjTranspose_apply]
  · intro l _ hl
    simp [col, hl]
  · simp

/-- The identity on matrix units forces each individual branch to be
a scalar multiple of the identity, even when some branches vanish. -/
theorem identity_branches_scalar (T : Finset τ) (A : τ → Matrix κ κ ℂ)
    (hid : ∀ X : Matrix κ κ ℂ, (∑ t ∈ T, A t * X * (A t)ᴴ) = X)
    (a₀ : κ) (t : τ) (ht : t ∈ T) :
    A t = (A t a₀ a₀) • (1 : Matrix κ κ ℂ) := by
  have gram (i j a b : κ) :
      (∑ u ∈ T, A u i a * star (A u j b)) = unitEntry a b i j := by
    have h := congrArg (fun M : Matrix κ κ ℂ => M i j) (hid (unitEntry a b))
    simpa only [Matrix.sum_apply, unitEntry_action] using h
  have diagGram (i j : κ) : (∑ u ∈ T, A u i i * star (A u j j)) = 1 := by
    rw [gram]
    simp [unitEntry]
  have same (i : κ) : A t i i = A t a₀ a₀ := by
    apply sub_eq_zero.mp
    refine zero_of_sum_squares T (fun u => A u i i - A u a₀ a₀) ?_ t ht
    simp only [star_sub, sub_mul, mul_sub, Finset.sum_sub_distrib, diagGram,
      sub_self]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.smul_apply, Matrix.one_apply, if_true, smul_eq_mul, mul_one]
    exact same i
  · have hz : A t i j = 0 := by
      refine zero_of_sum_squares T (fun u => A u i j) ?_ t ht
      rw [gram]
      simp [unitEntry, hij]
    simp [Matrix.smul_apply, Matrix.one_apply, hij, hz]

#print axioms identity_branches_scalar

end Converse

/-! ## Necessary Knill–Laflamme condition for the physical channel -/

section Compression

open Matrix
open scoped Matrix

variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A deterministic decoder with a finite family of Kraus operators.
The recovery equality is imposed on all logical matrices. -/
def exactCode (B Q : ℕ) (m : ι → ℕ) (W : Matrix ι κ ℂ)
    (T : Finset τ) (D : τ → Matrix κ ι ℂ) : Prop :=
  Wᴴ * W = 1 ∧
  (∑ t ∈ T, (D t)ᴴ * D t) = 1 ∧
  ∀ X : Matrix κ κ ℂ,
    (∑ t ∈ T, D t * channel B Q m (W * X * Wᴴ) * (D t)ᴴ) = X

/-- The extra index denotes compression. The other indices reset unused
coordinates, exactly as in the explicit decoder above. -/
def classDecoder (e : κ ↪ ι) (a : κ) : Option ι → Matrix κ ι ℂ
  | none => (inclusion e)ᴴ
  | some t => reset e a t

theorem class_exactCode (B Q : ℕ) (m : ι → ℕ)
    (hm : ∀ i, 0 < m i ∧ m i ≤ B) (e : κ ↪ ι) (a : κ)
    (hc : ∀ i j, residues (B / m (e i)) Q = residues (B / m (e j)) Q) :
    exactCode B Q m (inclusion e) Finset.univ (classDecoder e a) := by
  refine ⟨inclusion_isometry e, ?_, ?_⟩
  · rw [Fintype.sum_option]
    exact decoder_complete e a
  · intro X
    rw [Fintype.sum_option]
    simpa only [classDecoder, Matrix.conjTranspose_conjTranspose, decode] using
      recover_class B Q m hm e a hc X

/-- Each composite branch acts by a scalar on the logical system. -/
theorem exactCode.branch {B Q : ℕ} {m : ι → ℕ} {W : Matrix ι κ ℂ}
    {T : Finset τ} {D : τ → Matrix κ ι ℂ} (h : exactCode B Q m W T D)
    (a : κ) {t : τ} (ht : t ∈ T) {u : ℕ} (hu : u ∈ residues B Q) :
    D t * (kraus B Q m u * W) =
      (D t * (kraus B Q m u * W)) a a • (1 : Matrix κ κ ℂ) := by
  let A : τ × ℕ → Matrix κ κ ℂ := fun z => D z.1 * (kraus B Q m z.2 * W)
  have hid : ∀ X : Matrix κ κ ℂ,
      (∑ z ∈ T ×ˢ (residues B Q), A z * X * (A z)ᴴ) = X := by
    intro X
    rw [Finset.sum_product]
    simpa only [A, channel, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.conjTranspose_mul, Matrix.mul_assoc] using h.2.2 X
  exact identity_branches_scalar _ A hid a (t, u) (Finset.mem_product.mpr ⟨ht, hu⟩)

/-- Summing over the decoder removes it from the compressed product.
The encoder need not be supported on a single residual class. -/
theorem exactCode.knill_laflamme {B Q : ℕ} {m : ι → ℕ} {W : Matrix ι κ ℂ}
    {T : Finset τ} {D : τ → Matrix κ ι ℂ} (h : exactCode B Q m W T D)
    (a : κ) {u v : ℕ} (hu : u ∈ residues B Q) (hv : v ∈ residues B Q) :
    ∃ c : ℂ, (kraus B Q m u * W)ᴴ * (kraus B Q m v * W) =
      c • (1 : Matrix κ κ ℂ) := by
  let U := kraus B Q m u * W
  let V := kraus B Q m v * W
  let c : τ → ℂ := fun t => star ((D t * U) a a) * (D t * V) a a
  refine ⟨∑ t ∈ T, c t, ?_⟩
  calc
    Uᴴ * V = Uᴴ * (∑ t ∈ T, (D t)ᴴ * D t) * V := by
      rw [h.2.1, Matrix.mul_one]
    _ = ∑ t ∈ T, (D t * U)ᴴ * (D t * V) := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul,
        Matrix.mul_assoc]
    _ = ∑ t ∈ T, c t • (1 : Matrix κ κ ℂ) := by
      refine Finset.sum_congr rfl ?_
      intro t ht
      have hU : D t * U = (D t * U) a a • (1 : Matrix κ κ ℂ) := h.branch a ht hu
      have hV : D t * V = (D t * V) a a • (1 : Matrix κ κ ℂ) := h.branch a ht hv
      rw [hU, hV, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.smul_mul, Matrix.one_mul, smul_smul]
    _ = _ := by rw [Finset.sum_smul]

#print axioms class_exactCode
#print axioms exactCode.branch
#print axioms exactCode.knill_laflamme

end Compression

/-! ## A single extremal environment outcome bounds every exact code

Choose an active row with largest residual cutoff. Its last residual
index selects precisely its class among all active rows. The diagonal
case of the necessary condition then forces full logical rank there.
-/

section Bound

open Matrix
open scoped Matrix

variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def classAt (B Q : ℕ) (m : ι → ℕ) (i : ι) : Finset ι :=
  Finset.univ.filter fun j => residues (B / m j) Q = residues (B / m i) Q

private theorem gram_rank_bound (A : Matrix ι κ ℂ) (S : Finset ι)
    (hs : ∀ i, i ∉ S → ∀ a, A i a = 0)
    (hn : ∃ i a, A i a ≠ 0)
    (hg : ∃ c : ℂ, Aᴴ * A = c • (1 : Matrix κ κ ℂ)) :
    Fintype.card κ ≤ S.card := by
  obtain ⟨i, a, hia⟩ := hn
  obtain ⟨c, hc⟩ := hg
  have hne : c ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at hc
    have hd := congrArg (fun M : Matrix κ κ ℂ => M a a) hc
    apply hia
    refine zero_of_sum_squares Finset.univ (fun j => A j a) ?_ i (Finset.mem_univ _)
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply,
      mul_comm] using hd
  have hinv : (c⁻¹ • Aᴴ) * A = (1 : Matrix κ κ ℂ) := by
    rw [Matrix.smul_mul, hc, smul_smul, inv_mul_cancel₀ hne, one_smul]
  calc
    Fintype.card κ = (1 : Matrix κ κ ℂ).rank := Matrix.rank_one.symm
    _ = ((c⁻¹ • Aᴴ) * A).rank := congrArg Matrix.rank hinv.symm
    _ ≤ A.rank := Matrix.rank_mul_le_right _ _
    _ ≤ S.card := by
      apply Matrix.rank_le_card_of_support_subset
      rw [Function.support_subset_iff']
      intro j hj
      have hrow : A j = 0 := funext (hs j hj)
      exact hrow

private theorem last_residue_class (Q : ℕ) {b d u : ℕ}
    (hmax : ∀ v ∈ residues b Q, v ≤ u)
    (hd : d ≤ b) (hud : u ∈ residues d Q) :
    residues d Q = residues b Q := by
  refine le_antisymm (nested Q hd) ?_
  intro v hv
  have hupper := (Finset.mem_Icc.mp (Finset.mem_filter.mp hud).1).2
  obtain ⟨hi, hcop⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hi).1, (hmax v hv).trans hupper⟩, hcop⟩

/-- Some residual class is at least as large as the whole logical space,
even for an encoder mixing coordinates from different classes. -/
theorem exactCode.dimension_bound {B Q : ℕ} {m : ι → ℕ} {W : Matrix ι κ ℂ}
    {T : Finset τ} {D : τ → Matrix κ ι ℂ} (h : exactCode B Q m W T D)
    (hm : ∀ i, 0 < m i ∧ m i ≤ B) (a₀ : κ) :
    ∃ i, Fintype.card κ ≤ (classAt B Q m i).card := by
  classical
  let active := Finset.univ.filter fun i => ∃ a, W i a ≠ 0
  have ha : active.Nonempty := by
    by_contra hempty
    have hw : W = 0 := by
      ext i a
      by_contra hia
      exact hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hia⟩⟩
    have he := congrArg (fun M : Matrix κ κ ℂ => M a₀ a₀) h.1
    simp [hw] at he
  obtain ⟨i, hi, htop⟩ := Finset.exists_max_image active (fun j => B / m j) ha
  obtain ⟨a, hia⟩ := (Finset.mem_filter.mp hi).2
  have h1 : 1 ∈ residues (B / m i) Q := by
    have hp : 1 ≤ B / m i := Nat.div_pos (hm i).2 (hm i).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hp⟩, by simp⟩
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image (residues (B / m i) Q) id ⟨1, h1⟩
  have huB := nested Q (Nat.div_le_self B (m i)) hu
  refine ⟨i, gram_rank_bound (kraus B Q m u * W) _ ?_ ?_
    (h.knill_laflamme a₀ huB huB)⟩
  · intro j hj b
    rw [kraus, Matrix.diagonal_mul]
    by_cases hw : W j b = 0
    · rw [hw, mul_zero]
    have hjact : j ∈ active :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hw⟩
    have hout : u ∉ residues (B / m j) Q := by
      intro hjU
      apply hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        last_residue_class Q (b := B / m i) (d := B / m j) (u := u) hmax (htop j hjact) hjU⟩
    simp [amplitude, hout]
  · refine ⟨i, a, ?_⟩
    have hp := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
    have ht : 0 < (u.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp
    have hw := residual_mass_pos (B := B) Q (hm i).1 (hm i).2
    have hz : 0 < amplitude B Q (m i) u := by
      rw [amplitude, if_pos hu]
      exact div_pos (Real.sqrt_pos.mpr ht) (Real.sqrt_pos.mpr hw)
    rw [kraus, Matrix.diagonal_mul]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hz.ne') hia

#print axioms exactCode.dimension_bound

end Bound

/-! ## Exact one-use optimum, including whole qubits -/

section Optimum

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Every finite decoder family is allowed. Only positive logical
dimensions represent messages. -/
def recoverable (B Q : ℕ) (m : ι → ℕ) (k : ℕ) : Prop :=
  0 < k ∧ ∃ (W : Matrix ι (Fin k) ℂ) (τ : Type) (T : Finset τ)
    (D : τ → Matrix (Fin k) ι ℂ), exactCode B Q m W T D

def maxClass (B Q : ℕ) (m : ι → ℕ) : ℕ :=
  Finset.univ.sup fun i => (classAt B Q m i).card

theorem maxClass_attained [Nonempty ι] (B Q : ℕ) (m : ι → ℕ) :
    ∃ i, maxClass B Q m = (classAt B Q m i).card := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
    (fun j => (classAt B Q m j).card) Finset.univ_nonempty
  unfold maxClass
  exact ⟨i, le_antisymm (Finset.sup_le hmax) (Finset.le_sup
    (f := fun j => (classAt B Q m j).card) hi)⟩

theorem maxClass_pos [Nonempty ι] (B Q : ℕ) (m : ι → ℕ) :
    0 < maxClass B Q m := by
  obtain ⟨i, hi⟩ := maxClass_attained B Q m
  rw [hi]
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

/-- A code exists in every positive dimension up to the largest class.
The upper bound quantifies over all encoders and deterministic decoders. -/
theorem recoverable_iff [Nonempty ι] (B Q : ℕ) (m : ι → ℕ)
    (hm : ∀ i, 0 < m i ∧ m i ≤ B) (k : ℕ) :
    recoverable B Q m k ↔ 0 < k ∧ k ≤ maxClass B Q m := by
  constructor
  · rintro ⟨hk, W, τ, T, D, h⟩
    obtain ⟨i, hi⟩ := h.dimension_bound hm ⟨0, hk⟩
    rw [Fintype.card_fin] at hi
    exact ⟨hk, hi.trans (Finset.le_sup (f := fun j => (classAt B Q m j).card)
      (Finset.mem_univ i))⟩
  · rintro ⟨hk, hle⟩
    obtain ⟨i, hi⟩ := maxClass_attained B Q m
    let S := classAt B Q m i
    have hcard : k ≤ Fintype.card ↥S := by
      rw [Fintype.card_coe]
      rw [hi] at hle
      exact hle
    let f := (Fintype.equivFin ↥S).symm
    let e : Fin k ↪ ι :=
      ⟨fun a => (f (Fin.castLE hcard a)).val, by
        intro a b hab
        have he : f (Fin.castLE hcard a) = f (Fin.castLE hcard b) :=
          Subtype.ext hab
        have hv := congrArg (fun x : Fin (Fintype.card ↥S) => x.val) (f.injective he)
        exact Fin.ext hv⟩
    have hs (a : Fin k) : residues (B / m (e a)) Q = residues (B / m i) Q := by
      have ha : e a ∈ classAt B Q m i := (f (Fin.castLE hcard a)).property
      exact (Finset.mem_filter.mp ha).2
    let a₀ : Fin k := ⟨0, hk⟩
    exact ⟨hk, inclusion e, Option ι, Finset.univ, classDecoder e a₀,
      class_exactCode B Q m hm e a₀ (fun a b => (hs a).trans (hs b).symm)⟩

theorem recoverable_qubits_iff [Nonempty ι] (B Q : ℕ) (m : ι → ℕ)
    (hm : ∀ i, 0 < m i ∧ m i ≤ B) (q : ℕ) :
    recoverable B Q m (2 ^ q) ↔ q ≤ Nat.log 2 (maxClass B Q m) := by
  rw [recoverable_iff B Q m hm, Nat.le_log_iff_pow_le (by decide : 1 < 2)
    (maxClass_pos B Q m).ne']
  exact and_iff_right (by positivity)

#print axioms recoverable_iff
#print axioms recoverable_qubits_iff

end Optimum

end

end SieveThreshold.CRT.Protection
