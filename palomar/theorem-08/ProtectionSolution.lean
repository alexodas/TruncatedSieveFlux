module

public import Mathlib
import all QuantumRegisterResearch
import all PrimeMarginal
import all PrimeMarginalCRT
import all PrimeEnvironment
import all PrimeClassBounds

@[expose] public section

/-! The selected theorem is at the end. The register construction fixes
the physical meaning of the coherence used by the one-use channel. -/

namespace ProtectionSpec.Register

open Matrix ComplexOrder
open scoped Matrix

/-! ## Spectral cutoff on the cyclic register -/

abbrev RegisterMatrix (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

/-- Congruence averaging matrix. Its entry is d/N precisely for pairs
of residues with the same reduction modulo d. -/
noncomputable def congruenceProjector (N d : ℕ) : RegisterMatrix N :=
  fun x y => if x.val % d = y.val % d then (d : ℂ)/(N : ℂ) else 0

/-- Difference of nested orthogonal projectors. For consecutive prime
powers these are the candidate exact-period sectors. -/
noncomputable def congruenceDifference (N d e : ℕ) : RegisterMatrix N :=
  congruenceProjector N e - congruenceProjector N d

noncomputable def primeSector (p h : ℕ) : ℕ → RegisterMatrix (p^h)
  | 0 => congruenceProjector (p^h) 1
  | k+1 => congruenceDifference (p^h) (p^k) (p^(k+1))

/-- Standard residue index of a natural number in a positive register. -/
def residueIndex (N : ℕ) (hN : 0 < N) (m : ℕ) : Fin N :=
  ⟨m % N, Nat.mod_lt m hN⟩

section FiniteCRT

variable {ι : Type*} [Fintype ι]

/-- Physical coordinate map on a finite product of cyclic registers. -/
def finiteCRTCoordinates (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (x : Fin (∏ i, n i)) : (i : ι) → Fin (n i) :=
  fun i => residueIndex (n i) (hn i) x.val

theorem finiteCRTCoordinates_bijective (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) (hc : Pairwise (fun i j => (n i).Coprime (n j))) :
    Function.Bijective (finiteCRTCoordinates n hn) := by
  classical
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, by
    simp [Fintype.card_pi]⟩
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
    change m.val % n i = (v i).val
    have hh := m.property i (Finset.mem_univ i)
    change m.val % n i = (v i).val % n i at hh
    simpa only [Nat.mod_eq_of_lt (v i).isLt] using hh

/-- Global CRT basis permutation for any finite coprime family. -/
noncomputable def finiteCRTEquiv (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (hc : Pairwise (fun i j => (n i).Coprime (n j))) :
    Fin (∏ i, n i) ≃ ((i : ι) → Fin (n i)) :=
  Equiv.ofBijective _ (finiteCRTCoordinates_bijective n hn hc)

end FiniteCRT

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

section TensorAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix of a finite tensor product in its actual product coordinate basis. -/
noncomputable def tensorMatrix (n : ι → ℕ) (A : (i : ι) → RegisterMatrix (n i)) :
    Matrix ((i : ι) → Fin (n i)) ((i : ι) → Fin (n i)) ℂ :=
  fun x y => ∏ i, A i (x i) (y i)

end TensorAlgebra

/-- Bounded local period exponents in the actual prime-factor registers. -/
abbrev SectorLabels (N : ℕ) :=
  (p : N.primeFactors) → Fin (N.factorization p+1)

/-- The arithmetic period corresponding to a tuple of sector labels. -/
def sectorPeriod (N : ℕ) (k : SectorLabels N) : ℕ :=
  ∏ p : N.primeFactors, (p : ℕ)^(k p).val

/-- Tensor of all exact local sectors, transported into the original
physical residue register by the actual CRT permutation. -/
noncomputable def globalSector (N : ℕ) (hN : 0 < N) (k : SectorLabels N) :
    RegisterMatrix N :=
  (tensorMatrix (primeRegisterDim N)
    (fun p => primeSector (p : ℕ) (N.factorization p) (k p).val)).submatrix
      (primeCRTEquiv N hN) (primeCRTEquiv N hN)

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
  exact (show 0 < d from (Finset.mem_Icc.mp hd).1).ne'

/-- Precisely those physical sector labels with period at most B are
retained by the spectral cutoff. -/
noncomputable def cutoffSectorLabels (B : ℕ) :
    Finset (SectorLabels (cutoffDimension B)) := by
  classical
  exact Finset.univ.filter (fun k => sectorPeriod (cutoffDimension B) k ≤ B)

/-- The total arithmetic multiplicity retained by the cutoff. -/
def cutoffTotientWeight (B : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc 1 B, Nat.totient d

/-- The actual spectral projector, retaining only eigenvalues whose
multiplicative order is at most B. No state amplitudes are prescribed. -/
noncomputable def cutoffProjector (B : ℕ) : RegisterMatrix (cutoffDimension B) :=
  ∑ k ∈ cutoffSectorLabels B, globalSector (cutoffDimension B) (cutoffDimension_pos B) k

/-- Amplitude of the projection of the localized origin ket onto the retained subspace. -/
noncomputable def cutoffKetWeight (B : ℕ) : ℝ :=
  Real.sqrt ((cutoffTotientWeight B : ℝ)/(cutoffDimension B : ℝ))

/-- Normalize the actual projection of the localized origin ket.
The inverse norm is well-defined and positive for every B ≥ 1. -/
noncomputable def cutoffState (B : ℕ) : Fin (cutoffDimension B) → ℂ :=
  (((cutoffKetWeight B)⁻¹ : ℝ) : ℂ) •
    (cutoffProjector B *ᵥ Pi.single (⟨0, cutoffDimension_pos B⟩ : Fin (cutoffDimension B)) 1)

section GroupBipartition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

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

end GroupBipartition

/-- Physical CRT coordinates of a subset of the prime factors. -/
abbrev GroupCoordinates (N : ℕ) (s : Finset N.primeFactors) :=
  (p : s) → Fin (primeRegisterDim N p.val)

/-- CRT equivalence to the two complementary groups of prime factors. -/
noncomputable def groupBipartitionEquiv (N : ℕ) (hN : 0 < N)
    (s : Finset N.primeFactors) :
    Fin N ≃ GroupCoordinates N s × GroupCoordinates N (Finset.univ \ s) :=
  (primeCRTEquiv N hN).trans (groupCoordinateEquiv (primeRegisterDim N) s)

noncomputable def primeKetWeight (p h k : ℕ) : ℝ :=
  Real.sqrt ((Nat.totient (p^k) : ℝ)/(p^h : ℕ))

noncomputable def primeUnitKet (p h k : ℕ) (x : Fin (p^h)) : Fin (p^h) → ℂ :=
  ((primeKetWeight p h k)⁻¹ : ℝ) • (primeSector p h k *ᵥ Pi.single x 1)

noncomputable def primeSectorVector (N : ℕ) (hN : 0 < N)
    (p : N.primeFactors) (i : Fin (N.factorization p+1)) (a : Fin N) :
    Fin (primeRegisterDim N p) → ℂ :=
  primeUnitKet (p : ℕ) (N.factorization p) i.val (primeCRTEquiv N hN a p)

noncomputable def cutoffPrimeSectorVector (B : ℕ) (p : (cutoffDimension B).primeFactors)
    (i : Fin ((cutoffDimension B).factorization p+1)) :
    Fin (primeRegisterDim (cutoffDimension B) p) → ℂ :=
  primeSectorVector (cutoffDimension B) (cutoffDimension_pos B) p i
    ⟨0, cutoffDimension_pos B⟩

end ProtectionSpec.Register

open Matrix ComplexOrder Filter ProtectionSpec.Register
open scoped Matrix Topology

namespace ProtectionSpec.Model
noncomputable section

section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
def compress (E : Matrix ι κ ℂ) (X : Matrix ι ι ℂ) := Eᴴ * X * E
end

/-! ## Observed periods and the finite marginal -/
section
variable {J : Type} [Fintype J] {B p q : ℕ} {r : J → ℕ}

abbrev Labels (B : ℕ) (J : Type) :=
  Fin (2*B+2) × Fin (2*B+2) × (J → Fin (2*B+2))

def period {B : ℕ} (p q : ℕ) (r : J → ℕ) (x : Labels B J) : ℕ :=
  p^x.1.val * (q^x.2.1.val * ∏ i, r i ^ (x.2.2 i).val)

def modulus (p q : ℕ) (r : J → ℕ) := p * (q * ∏ i, r i)

def mass (Q B : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 B, if i.Coprime Q then (i.totient : ℝ) else 0

def base (q : ℕ) (r : J → ℕ) : ℕ := q^2 * ∏ i, r i

def primes (p q : ℕ) (r : J → ℕ) : Option (Option J) → ℕ
  | none => p
  | some none => q
  | some (some i) => r i

def expAt (x : Labels B J) : Option (Option J) → ℕ
  | none => x.1.val
  | some none => x.2.1.val
  | some (some i) => (x.2.2 i).val

structure DistinctPrimes (p q : ℕ) (r : J → ℕ) : Prop where
  prime : ∀ i, (primes p q r i).Prime
  inj : Function.Injective (primes p q r)

end

namespace CRT
section
variable {B p q : ℕ} {J : Type} {r : J → ℕ}

abbrev Factors (B : ℕ) := (cutoffDimension B).primeFactors

abbrev Observed (B : ℕ) := Finset (Factors B)

abbrev Space (B : ℕ) (s : Observed B) := GroupCoordinates (cutoffDimension B) s

abbrev restSet (s : Observed B) : Observed B := Finset.univ \ s

variable {s : Observed B}

structure Chart (s : Observed B) (p q : ℕ) (r : J → ℕ) where
  idx : Option (Option J) ≃ s
  value : ∀ i, primes p q r i = ((idx i).val : ℕ)

def localVec (B : ℕ) (i : Factors B) (a : ℕ) :
    Fin (primeRegisterDim (cutoffDimension B) i) → ℂ :=
  if h : a < (cutoffDimension B).factorization i + 1 then
    cutoffPrimeSectorVector B i ⟨a,h⟩ else 0

def colVec (s : Observed B) (a : s → ℕ) (z : Space B s) : ℂ :=
  ∏ i : s, localVec B i.val (a i) (z i)

def coords (C : Chart s p q r) (x : Labels B J) (i : s) := expAt x (C.idx.symm i)

def frame (C : Chart s p q r) : Matrix (Space B s) (Labels B J) ℂ :=
  Matrix.of fun z x => colVec s (coords C x) z

def wave (s : Observed B) : Matrix (Space B s) (Space B (restSet s)) ℂ :=
  Matrix.of fun z w => cutoffState B
    ((groupBipartitionEquiv _ (cutoffDimension_pos B) s).symm (z,w))

def physical (s : Observed B) := wave s * (wave s)ᴴ

def residues (B Q : ℕ) := (Finset.Icc 1 B).filter (fun u => u.Coprime Q)

end

section
variable {B p q : ℕ} {J : Type} [Fintype J] [DecidableEq J] {r : J → ℕ}
variable {s : Observed B}

def periodCoherence (C : Chart s p q r) (x y : Labels B J) : ℝ :=
  let A := compress (frame C) (physical s)
  Real.sqrt (Complex.normSq (A x y) / ((A x x).re * (A y y).re))

end

/-! ## Channel, deterministic recovery and residual classes -/

def amplitude (B Q m u : ℕ) : ℝ :=
  if u ∈ residues (B / m) Q then
    Real.sqrt (u.totient : ℝ) / Real.sqrt (mass Q (B / m))
  else 0

section
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def kraus (B Q : ℕ) (m : ι → ℕ) (u : ℕ) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i => (amplitude B Q (m i) u : ℂ))

def channel (B Q : ℕ) (m : ι → ℕ) (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ u ∈ residues B Q, kraus B Q m u * X * (kraus B Q m u)ᴴ

def exactCode (B Q : ℕ) (m : ι → ℕ) (W : Matrix ι κ ℂ)
    (T : Finset τ) (D : τ → Matrix κ ι ℂ) : Prop :=
  Wᴴ * W = 1 ∧
  (∑ t ∈ T, (D t)ᴴ * D t) = 1 ∧
  ∀ X : Matrix κ κ ℂ,
    (∑ t ∈ T, D t * channel B Q m (W * X * Wᴴ) * (D t)ᴴ) = X

def classAt (B Q : ℕ) (m : ι → ℕ) (i : ι) : Finset ι :=
  Finset.univ.filter fun j => residues (B / m j) Q = residues (B / m i) Q

def recoverable (B Q : ℕ) (m : ι → ℕ) (k : ℕ) : Prop :=
  0 < k ∧ ∃ (W : Matrix ι (Fin k) ℂ) (τ : Type) (T : Finset τ)
    (D : τ → Matrix (Fin k) ι ℂ), exactCode B Q m W T D

def maxClass (B Q : ℕ) (m : ι → ℕ) : ℕ :=
  Finset.univ.sup fun i => (classAt B Q m i).card
end

variable {J : Type} [Fintype J] [DecidableEq J]
variable {B p q : ℕ} {r : J → ℕ}

/-- Only the period coordinates with positive population are used. -/
abbrev Occupied (B p q : ℕ) (r : J → ℕ) :=
  {x : Labels B J // period p q r x ≤ B}

def occupiedValue (B p q : ℕ) (r : J → ℕ) (x : Occupied B p q r) : ℕ :=
  period p q r x.val

def primeMaximum (B p q : ℕ) (r : J → ℕ) : ℕ :=
  maxClass B (modulus p q r) (occupiedValue B p q r)

def qubitError (d : ℕ) (L P Q : ℝ) : ℝ :=
  max (Real.log P + d * Real.log L + Real.log 2)
      (Real.log Q - d * Real.log (Real.log 2 / 2)) / Real.log 2

end CRT
end
end ProtectionSpec.Model

end

public section

namespace TruncatedSieveFluxProtectionComparator
open ProtectionSpec.Model ProtectionSpec.Model.CRT Filter
open scoped Matrix Topology

section
variable {J : Type} {B p q : ℕ} {r : J → ℕ} {s : Observed B}

/-- Both translations keep the index equivalence and its prime values. -/
private def toProofChart (C : Chart s p q r) : SieveThreshold.CRT.Chart s p q r :=
  ⟨C.idx, C.value⟩

private def fromProofChart (C : SieveThreshold.CRT.Chart s p q r) : Chart s p q r :=
  ⟨C.idx, C.value⟩

end

set_option maxHeartbeats 4800000 in
/-- The largest unit-coherence class gives the exact one-use optimum.
Both count bounds and the uniform whole-qubit error are included. -/
theorem optimal_prime_protection {J : Type} [Fintype J] [DecidableEq J]
    {p q : ℕ} {r : J → ℕ} (hd : DistinctPrimes p q r) :
    (∀ᶠ N : ℕ in atTop, ∃ s : Observed N, Nonempty (Chart s p q r)) ∧
    ∀ B : ℕ, 0 < B →
    Function.Injective (occupiedValue B p q r) ∧
    (∑ u ∈ residues B (modulus p q r),
      (kraus B (modulus p q r) (occupiedValue B p q r) u)ᴴ *
        kraus B (modulus p q r) (occupiedValue B p q r) u) = 1 ∧
    (∀ X : Matrix (Occupied B p q r) (Occupied B p q r) ℂ,
      Matrix.trace (channel B (modulus p q r) (occupiedValue B p q r) X) =
        Matrix.trace X) ∧
    (∀ (s : Observed B) (C : Chart s p q r) (i j : Occupied B p q r),
      (i ∈ classAt B (modulus p q r) (occupiedValue B p q r) j ↔
        periodCoherence C i.val j.val = 1) ∧
      ∀ X : Matrix (Occupied B p q r) (Occupied B p q r) ℂ,
        channel B (modulus p q r) (occupiedValue B p q r) X i j =
          (periodCoherence C i.val j.val : ℂ) * X i j) ∧
    0 < primeMaximum B p q r ∧
    (∃ i, primeMaximum B p q r =
      (classAt B (modulus p q r) (occupiedValue B p q r) i).card) ∧
    (∀ k : ℕ, recoverable B (modulus p q r) (occupiedValue B p q r) k ↔
      0 < k ∧ k ≤ primeMaximum B p q r) ∧
    (∀ n : ℕ, recoverable B (modulus p q r) (occupiedValue B p q r) (2 ^ n) ↔
      n ≤ Nat.log 2 (primeMaximum B p q r)) ∧
    primeMaximum B p q r ≤
      modulus p q r * (Nat.log 2 B + 1) ^ (Fintype.card J + 1) ∧
    (q ≤ B →
      (Real.log B / Real.log (↑(q * base q r) : ℝ)) ^ (Fintype.card J + 1) ≤
        ((p - 1 : ℕ) : ℝ) * (primeMaximum B p q r : ℝ) ∧
      |(Nat.log 2 (primeMaximum B p q r) : ℝ) -
        (Fintype.card J + 1 : ℕ) * Real.log (Real.log B) / Real.log 2| ≤
      qubitError (Fintype.card J + 1) (Real.log (↑(q * base q r) : ℝ))
        ((p - 1 : ℕ) : ℝ) (modulus p q r)) := by
  have hd' : SieveThreshold.DistinctPrimes p q r := ⟨hd.prime, hd.inj⟩
  obtain ⟨hex, h⟩ := SieveThreshold.CRT.Protection.optimal_prime_protection hd'
  constructor
  · filter_upwards [hex] with N hN
    obtain ⟨s, ⟨C⟩⟩ := hN
    exact ⟨s, ⟨fromProofChart C⟩⟩
  · intro B hB
    obtain ⟨hinj, hk, ht, hc, hrest⟩ := h B hB
    refine ⟨hinj, hk, ht, ?_, hrest⟩
    intro s C i j
    exact hc s (toProofChart C) i j

#print axioms optimal_prime_protection

end TruncatedSieveFluxProtectionComparator
