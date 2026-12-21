module

public import Mathlib
import all QuantumRegisterResearch
import all PrimeMarginalCRT

public section

namespace TruncatedSieveFluxMarginalComparator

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

noncomputable def primeSector (p h : ℕ) (k : ℕ) : RegisterMatrix (p^h) :=
  Nat.casesOn k (congruenceProjector (p^h) 1)
    (fun j => congruenceDifference (p^h) (p^j) (p^(j+1)))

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
@[expose] def cutoffTotientWeight (B : ℕ) : ℕ :=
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

/-- Membership in the complementary group of coordinates. -/
theorem groupComplement_mem (s : Finset ι) (p : ι) (h : p ∉ s) :
    p ∈ (Finset.univ \ s : Finset ι) :=
  Finset.mem_sdiff.mpr ⟨Finset.mem_univ p,h⟩

def groupCoordinateSplit (d : ι → ℕ) (s : Finset ι)
    (x : (p : ι) → Fin (d p)) :
    ((p : s) → Fin (d p.val)) ×
      ((p : (Finset.univ \ s : Finset ι)) → Fin (d p.val)) :=
  (fun p => x p.val, fun p => x p.val)

def groupCoordinateJoin (d : ι → ℕ) (s : Finset ι)
    (z : ((p : s) → Fin (d p.val)) ×
      ((p : (Finset.univ \ s : Finset ι)) → Fin (d p.val))) :
    (p : ι) → Fin (d p) :=
  fun p => if h : p ∈ s then z.1 ⟨p,h⟩
    else z.2 ⟨p,groupComplement_mem s p h⟩

theorem groupCoordinateJoin_split (d : ι → ℕ) (s : Finset ι) :
    Function.LeftInverse (groupCoordinateJoin d s) (groupCoordinateSplit d s) := by
  intro x
  funext p
  by_cases h : p ∈ s <;> simp [groupCoordinateJoin, groupCoordinateSplit, h]

theorem groupCoordinateSplit_join (d : ι → ℕ) (s : Finset ι) :
    Function.RightInverse (groupCoordinateJoin d s) (groupCoordinateSplit d s) := by
  intro z
  apply Prod.ext
  · funext p
    simp only [groupCoordinateJoin, groupCoordinateSplit, dite_eq_left p.property]
  · funext p
    have hp := (Finset.mem_sdiff.mp p.property).2
    simp only [groupCoordinateJoin, groupCoordinateSplit, dite_eq_right hp]

/-- Split the dependent physical coordinate tuple into any subset of
indices and its complement. -/
def groupCoordinateEquiv (d : ι → ℕ) (s : Finset ι) :
    ((p : ι) → Fin (d p)) ≃
      ((p : s) → Fin (d p.val)) ×
        ((p : (Finset.univ \ s : Finset ι)) → Fin (d p.val)) where
  toFun := groupCoordinateSplit d s
  invFun := groupCoordinateJoin d s
  left_inv := groupCoordinateJoin_split d s
  right_inv := groupCoordinateSplit_join d s

end GroupBipartition

/-- Physical CRT coordinates of a subset of the prime factors. -/
abbrev GroupCoordinates (N : ℕ) (s : Finset N.primeFactors) :=
  (p : s) → Fin (primeRegisterDim N p.val)

/-- CRT equivalence to the two complementary groups of prime factors. -/
noncomputable def groupBipartitionEquiv (N : ℕ) (hN : 0 < N)
    (s : Finset N.primeFactors) :
    Fin N ≃ GroupCoordinates N s × GroupCoordinates N (Finset.univ \ s) :=
  (primeCRTEquiv N hN).trans (groupCoordinateEquiv (primeRegisterDim N) s)

/-! ## Trace out the unobserved CRT factors -/

noncomputable section
variable {B : ℕ}

abbrev Factors (B : ℕ) := (cutoffDimension B).primeFactors
abbrev Observed (B : ℕ) := Finset (Factors B)
abbrev Space (B : ℕ) (s : Observed B) := GroupCoordinates (cutoffDimension B) s
abbrev restSet (s : Observed B) : Observed B := Finset.univ \ s
abbrev State (s : Observed B) := Matrix (Space B s) (Space B s) ℂ

variable {s : Observed B}

/-- Coefficient matrix of the actual cutoff state in the CRT coordinate split. -/
def wave (s : Observed B) : Matrix (Space B s) (Space B (restSet s)) ℂ :=
  Matrix.of fun z w => cutoffState B
    ((groupBipartitionEquiv _ (cutoffDimension_pos B) s).symm (z,w))

/-- The sum over complementary coordinates is matrix multiplication. -/
def physical (s : Observed B) := wave s * (wave s)ᴴ

/-- Swap row and column coordinates just on the chosen side. -/
def swapAt (a : s → Bool) (z w : Space B s) : Space B s :=
  fun i => if a i then w i else z i

def physicalPT (a : s → Bool) (σ : Matrix (Space B s) (Space B s) ℂ) :=
  Matrix.of fun z w => σ (swapAt a z w) (swapAt a w z)

def ppt (a : s → Bool) (σ : State s) :=
  σ.PosSemidef ∧ σ.trace = 1 ∧ (physicalPT a σ).PosSemidef

abbrev LocalFamily (s : Observed B) :=
  (i : s) → Fin (primeRegisterDim (cutoffDimension B) i.val) → ℂ

def productKet (s : Observed B) (v : LocalFamily s) (z : Space B s) := ∏ i : s, v i (z i)

/-- Trace-one sums of positive rank-one products. Positive weights can be
absorbed into one of the local vectors. All physical directions are allowed. -/
def fullSep (s : Observed B) (σ : State s) : Prop :=
  (∃ (ι : Type) (_inst : Fintype ι) (v : ι → LocalFamily s),
    σ = ∑ j, vecMulVec (productKet s (v j)) (star (productKet s (v j)))) ∧ σ.trace = 1

/-- Full trace norm of a Hermitian difference, without the half factor. -/
def traceNorm {X : State s} (h : X.IsHermitian) : ℝ := ∑ i, |h.eigenvalues i|

def physicalDistances (s : Observed B) (K : State s → Prop) : Set ℝ :=
  {z | ∃ σ, K σ ∧ ∃ hd : (physical s - σ).IsHermitian, z = traceNorm hd}

def volume (s : Observed B) := ∏ i : s, (i.val : ℕ)

def coefficient (s : Observed B) : ℝ :=
  (1 / Real.log ((volume s : ℝ)^3)) ^ (s.card - 1) * (1 / (volume s : ℝ)^4)

def lower (s : Observed B) :=
  coefficient s * (Real.log B) ^ (s.card - 1) / B

private theorem sector_eq :
    primeSector = TruncatedSieveFlux.QuantumRegister.primeSector := by
  funext p h k
  cases k <;> rfl

private theorem projector_eq :
    cutoffProjector = TruncatedSieveFlux.QuantumRegister.cutoffProjector := by
  unfold cutoffProjector TruncatedSieveFlux.QuantumRegister.cutoffProjector globalSector
  rw [sector_eq]
  rfl

private theorem physical_eq (s : Observed B) :
    physical s = SieveThreshold.CRT.physical s := by
  unfold physical wave cutoffState
  rw [projector_eq]
  rfl

private theorem distances_eq (s : Observed B) (K : State s → Prop) :
    physicalDistances s K = SieveThreshold.CRT.physicalDistances s K := by
  unfold physicalDistances
  rw [physical_eq]
  rfl

private theorem sep_eq (s : Observed B) (hne : Nonempty s) :
    fullSep s = SieveThreshold.CRT.fullSep s := by
  funext σ
  apply propext
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨ι, inst, v, rfl⟩
    let f : ι → State s := fun j => SieveThreshold.outer (productKet s (v j))
    change SieveThreshold.CRT.PhysicalCone s (∑ j, f j)
    have hz : SieveThreshold.CRT.PhysicalCone s 0 := by
      obtain ⟨i⟩ := hne
      have he : productKet s 0 = 0 := by
        funext z
        exact Finset.prod_eq_zero (Finset.mem_univ i) rfl
      have ht := SieveThreshold.CRT.PhysicalCone.term (s := s) 0
      change SieveThreshold.CRT.PhysicalCone s (SieveThreshold.outer (productKet s 0)) at ht
      have he0 : SieveThreshold.outer (productKet s 0) = (0 : State s) := by
        ext x y
        simp [SieveThreshold.outer, he, vecMulVec_apply]
      exact he0 ▸ ht
    classical
    suffices hall : ∀ t : Finset ι, SieveThreshold.CRT.PhysicalCone s (∑ j ∈ t, f j) from hall _
    intro t
    induction t using Finset.induction_on with
    | empty => exact (Finset.sum_empty (f := f)).symm ▸ hz
    | @insert j t hj ih =>
      erw [Finset.sum_insert hj]
      exact .add (.term (v j)) ih
  · intro h
    induction h with
    | term v => exact ⟨Unit, inferInstance, fun _ => v, by rw [Fintype.sum_unique]; rfl⟩
    | add _ _ h₁ h₂ =>
      obtain ⟨ι, _, v, rfl⟩ := h₁
      obtain ⟨κ, _, w, rfl⟩ := h₂
      refine ⟨ι ⊕ κ, inferInstance, Sum.elim v w, ?_⟩
      rw [Fintype.sum_sum_type]
      rfl

/-- The fixed physical marginal of the CRT cutoff state satisfies the same
uniform lower bound across every nontrivial split of the observed primes. -/
theorem physical_prime_marginal_bound (hB : 0 < B) (s : Observed B)
    (a : s → Bool) (ha : (∃ i, a i = true) ∧ (∃ j, a j = false)) :
    (physical s).PosSemidef ∧ (physical s).trace = 1 ∧
    0 < coefficient s ∧ 0 < lower s ∧
    lower s ≤ sInf (physicalDistances s (ppt a)) ∧
    sInf (physicalDistances s (ppt a)) ≤ sInf (physicalDistances s (fullSep s)) := by
  obtain ⟨⟨i, hi⟩, j, hj⟩ := ha
  have hcard : 2 ≤ s.card := by
    have hij : i ≠ j := by rintro rfl; simp [hi] at hj
    have hh := Fintype.one_lt_card_iff_nontrivial.mpr ⟨i,j,hij⟩
    change 1 < s.card
    simpa using hh
  have hc : coefficient s = SieveThreshold.CRT.coefficient s := by
    unfold coefficient SieveThreshold.CRT.coefficient SieveThreshold.uniformGain
    erw [show s.card - 2 + 1 = s.card - 1 by omega]
    rfl
  have hl : lower s = SieveThreshold.CRT.lower s := by
    unfold lower
    rw [hc]
    rfl
  rw [distances_eq s (ppt a), distances_eq s (fullSep s)]
  erw [sep_eq s ⟨i⟩, hc, hl, physical_eq s]
  exact SieveThreshold.CRT.physical_prime_marginal_bound hB s a ⟨⟨i,hi⟩,j,hj⟩

end
end TruncatedSieveFluxMarginalComparator
