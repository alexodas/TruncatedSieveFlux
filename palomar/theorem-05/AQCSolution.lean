module

public import Mathlib
import all SieveSupport
import all VarianceResearch
import all QuantumRegisterResearch
import all ArithmeticQuantumResearch

public section

namespace TruncatedSieveFluxAQCComparator

open Filter
open scoped Matrix Kronecker Topology

/-! ## Arithmetic coefficients -/

/-- The classical integer-valued Möbius function embedded in the reals. -/
noncomputable def moebiusReal (d : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius d : ℤ) : ℝ)

/-! ## Centered fractions and density -/

/-- The empirical mean of a single rational fractional-part summand. -/
noncomputable def modularFractionMean (d H : ℕ) : ℝ :=
  (∑ n ∈ Finset.range H, (((n % d : ℕ) : ℝ) / (d : ℝ))) / (H : ℝ)

/-- The local centered rational fractional part at a fixed divisor. -/
noncomputable def centeredModularFraction (M d H : ℕ) : ℝ :=
  (((M % d : ℕ) : ℝ) / (d : ℝ)) - modularFractionMean d H

/-- The d-th coefficient of the squarefree density. -/
noncomputable def squarefreeDensityTerm (q d : ℕ) : ℝ :=
  ∑ e ∈ q.divisors, moebiusReal d * moebiusReal e / (Nat.lcm (d ^ 2) e : ℝ)

/-- The density, defined by the convergent series of arithmetic coefficients. -/
noncomputable def squarefreeDensity (q : ℕ) : ℝ :=
  ∑' n : ℕ, squarefreeDensityTerm q (n+1)

/-! ## Physical finite registers -/

/-- Matrices acting on the N-dimensional residue register. -/
abbrev RegisterMatrix (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

/-- The physical cyclic translation, sending the basis vector at y to
the basis vector at finRotate N y. Mathlib's permutation matrices act
by precomposition, hence the inverse permutation here. -/
noncomputable def cyclicTranslation (N : ℕ) : RegisterMatrix N :=
  ((finRotate N)⁻¹).permMatrix ℂ

/-- Congruence averaging matrix. Its entry is d/N precisely for pairs
of residues with the same reduction modulo d. -/
noncomputable def congruenceProjector (N d : ℕ) : RegisterMatrix N :=
  fun x y => if x.val % d = y.val % d then (d : ℂ)/(N : ℂ) else 0

/-- Difference of nested orthogonal projectors. For consecutive prime
powers these are the candidate exact-period sectors. -/
noncomputable def congruenceDifference (N d e : ℕ) : RegisterMatrix N :=
  congruenceProjector N e - congruenceProjector N d

/-- Exact-period candidate sector on a prime-power register. The
spectral identification will be proved from the physical translation. -/
noncomputable def primeSector (p h : ℕ) (k : ℕ) : RegisterMatrix (p^h) :=
  Nat.casesOn k (congruenceProjector (p^h) 1)
    (fun j => congruenceDifference (p^h) (p^j) (p^(j+1)))

/-- Standard residue index of a natural number in a positive register. -/
def residueIndex (N : ℕ) (hN : 0 < N) (m : ℕ) : Fin N :=
  ⟨m % N, Nat.mod_lt m hN⟩

theorem residueIndex_val (N : ℕ) (hN : 0 < N) (m : ℕ) :
    (residueIndex N hN m).val = m % N := by
  unfold residueIndex
  rfl

/-- Hermitian inner product in the actual finite coordinate register. -/
def ketPair (N : ℕ) (u v : Fin N → ℂ) : ℂ :=
  ∑ i : Fin N, star (u i) * v i

/-- Positive amplitude of the projection of a localized coordinate
ket onto a prime-power sector. -/
noncomputable def primeKetWeight (p h k : ℕ) : ℝ :=
  Real.sqrt ((Nat.totient (p^k) : ℝ)/(p^h : ℕ))

/-- The actual projected ket divided by its positive norm. The
localized coordinate x is an input, not a sector coefficient. -/
noncomputable def primeUnitKet (p h k : ℕ) (x : Fin (p^h)) : Fin (p^h) → ℂ :=
  ((primeKetWeight p h k)⁻¹ : ℝ) • (primeSector p h k *ᵥ Pi.single x 1)

section FiniteCRT

variable {ι : Type*}

/-- Congruence modulo a product of pairwise coprime moduli is exactly
simultaneous congruence modulo all its factors. -/
theorem modEq_finset_prod (s : Finset ι) (n : ι → ℕ)
    (hc : Pairwise (fun i j => (n i).Coprime (n j))) (a b : ℕ) :
    a ≡ b [MOD ∏ i ∈ s, n i] ↔ ∀ i ∈ s, a ≡ b [MOD n i] := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact iff_of_true Nat.modEq_one (fun i hi => (Finset.notMem_empty i hi).elim)
  | @insert i s hi ih =>
    have hcop : (n i).Coprime (∏ j ∈ s, n j) :=
      Nat.coprime_prod_right_iff.mpr (fun j hj => hc (fun he => hi (he ▸ hj)))
    rw [Finset.prod_insert hi, ← Nat.modEq_and_modEq_iff_modEq_mul hcop, ih]
    exact (Finset.forall_mem_insert i s (fun j => a ≡ b [MOD n j])).symm

variable [Fintype ι]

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

/-- Hermitian part of the actual cyclic shift. -/
noncomputable def symmetricTranslation (N : ℕ) : RegisterMatrix N :=
  (1 / ((2 : ℕ) : ℂ) : ℂ) • (cyclicTranslation N + (cyclicTranslation N).conjTranspose)

/-- Sum of the physical sectors with exponent at least e. -/
noncomputable def primeThreshold (p h e : ℕ) : RegisterMatrix (p^h) :=
  ∑ j ∈ (Finset.range (h+1)).filter (fun j => e ≤ j), primeSector p h j

/-- The full physical local correlation operator, prior to compression. -/
noncomputable def primeCorrelationOperator (p h e : ℕ) : RegisterMatrix (p^h) :=
  primeThreshold p h e * symmetricTranslation (p^h)

/-- Physical rank-one operator |u><v| in the residue basis. -/
def ketOuter (N : ℕ) (u v : Fin N → ℂ) : RegisterMatrix N :=
  Matrix.of (fun i j => u i * star (v j))

/-- Physical local transition from sector e to the period-one ket,
after the Hermitian translation, at the actual localized coordinate x. -/
noncomputable def primeCoherenceOperator (p h e : ℕ) (x : Fin (p^h)) :
    RegisterMatrix (p^h) :=
  ketOuter (p^h) (primeUnitKet p h 0 x) (primeUnitKet p h e x) *
    symmetricTranslation (p^h)

/-- Pull a family of physical local operators back to the original
cyclic residue register via the actual prime CRT coordinates. -/
noncomputable def physicalTensorOperator (N : ℕ) (hN : 0 < N)
    (A : (p : N.primeFactors) → RegisterMatrix (primeRegisterDim N p)) :
    RegisterMatrix N :=
  (tensorMatrix (primeRegisterDim N) A).submatrix (primeCRTEquiv N hN) (primeCRTEquiv N hN)

/-- The selected local factors of the physical correlation observable.
Primes outside n act by the identity. -/
noncomputable def correlationLocalFactor (N n : ℕ) (p : N.primeFactors) :
    RegisterMatrix (primeRegisterDim N p) :=
  if n.factorization p = 0 then 1
  else primeCorrelationOperator (p : ℕ) (N.factorization p) (n.factorization p)

/-- Global correlation operator in the physical residue register. -/
noncomputable def globalCorrelationOperator (N : ℕ) (hN : 0 < N) (n : ℕ) :
    RegisterMatrix N :=
  physicalTensorOperator N hN (correlationLocalFactor N n)

/-- The selected transition factors, at the actual CRT reference
coordinate of the physical localized ket. -/
noncomputable def coherenceLocalFactor (N : ℕ) (hN : 0 < N) (n : ℕ)
    (a : Fin N) (p : N.primeFactors) : RegisterMatrix (primeRegisterDim N p) :=
  if n.factorization p = 0 then 1
  else primeCoherenceOperator (p : ℕ) (N.factorization p) (n.factorization p)
    (primeCRTEquiv N hN a p)

/-- Global transition operator in the physical residue register. -/
noncomputable def globalCoherenceTransition (N : ℕ) (hN : 0 < N)
    (n : ℕ) (a : Fin N) : RegisterMatrix N :=
  physicalTensorOperator N hN (coherenceLocalFactor N hN n a)

/-- Hermitian part of the global coherence transition. -/
noncomputable def globalCoherenceObservable (N : ℕ) (hN : 0 < N)
    (n : ℕ) (a : Fin N) : RegisterMatrix N :=
  (1 / ((2 : ℕ) : ℂ) : ℂ) • (globalCoherenceTransition N hN n a +
    (globalCoherenceTransition N hN n a).conjTranspose)

/-- The Hilbert-space norm of a physical coordinate vector, not the
supremum norm on the underlying function type. -/
noncomputable def registerNorm (N : ℕ) (v : Fin N → ℂ) : ℝ :=
  ‖(WithLp.toLp ((2 : ℕ) : ENNReal) v : WithLp ((2 : ℕ) : ENNReal) (Fin N → ℂ))‖

/-- A contraction on all physical vectors in their Euclidean norm. -/
def registerContraction (N : ℕ) (A : RegisterMatrix N) : Prop :=
  ∀ v, registerNorm N (A *ᵥ v) ≤ registerNorm N v

/-- Rank-one dephasing of a pure state in a specified orthonormal
basis b; the expression is defined for any finite family. -/
noncomputable def pureBasisDephase (N : ℕ) {ι : Type*} [Fintype ι]
    (b : ι → Fin N → ℂ) (v : Fin N → ℂ) : RegisterMatrix N :=
  ∑ i, (star (ketPair N (b i) v) * ketPair N (b i) v) • ketOuter N (b i) (b i)

/-- Pull a product of arbitrary local kets back to the physical
register. This construction is not limited to the period kets. -/
noncomputable def productRegisterKet (N : ℕ) (hN : 0 < N)
    (v : (p : N.primeFactors) → Fin (primeRegisterDim N p) → ℂ) : Fin N → ℂ :=
  fun x => ∏ p : N.primeFactors, v p (primeCRTEquiv N hN x p)

/-- A product of local Fourier eigenbases, expressed in the
original physical coordinates. -/
noncomputable def productFourierKet (N : ℕ) (hN : 0 < N)
    (b : (p : N.primeFactors) → Fin (primeRegisterDim N p) → Fin (primeRegisterDim N p) → ℂ)
    (i : (p : N.primeFactors) → Fin (primeRegisterDim N p)) : Fin N → ℂ :=
  productRegisterKet N hN (fun p => b p (i p))

section PrimeBipartition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual complementary coordinate indices of a chosen tensor factor. -/
abbrev ComplementIndex (p : ι) : Type _ := ↥(Finset.univ.erase p)

/-- Membership in the complement of a single coordinate. -/
theorem coordinateComplement_mem (p q : ι) (h : q ≠ p) :
    q ∈ Finset.univ.erase p :=
  Finset.mem_erase.mpr ⟨h, Finset.mem_univ q⟩

def coordinateSplit (d : ι → ℕ) (p : ι) (z : (q : ι) → Fin (d q)) :
    Fin (d p) × ((q : ComplementIndex p) → Fin (d q.val)) :=
  (z p, fun q => z q.val)

def coordinateJoin (d : ι → ℕ) (p : ι)
    (w : Fin (d p) × ((q : ComplementIndex p) → Fin (d q.val))) :
    (q : ι) → Fin (d q) :=
  fun q => if h : q = p then h.symm ▸ w.1
    else w.2 ⟨q, coordinateComplement_mem p q h⟩

theorem coordinateJoin_split (d : ι → ℕ) (p : ι) :
    Function.LeftInverse (coordinateJoin d p) (coordinateSplit d p) := by
  intro z
  funext q
  by_cases h : q = p
  · subst q
    simp only [coordinateJoin, coordinateSplit, dif_pos rfl]
  · simp only [coordinateJoin, coordinateSplit, dif_neg h]

theorem coordinateSplit_join (d : ι → ℕ) (p : ι) :
    Function.RightInverse (coordinateJoin d p) (coordinateSplit d p) := by
  intro w
  apply Prod.ext
  · change (if h : p = p then h.symm ▸ w.1
        else w.2 ⟨p, coordinateComplement_mem p p h⟩) = w.1
    rw [dif_pos (rfl : p = p)]
  · funext q
    have h := (Finset.mem_erase.mp q.property).1
    simp only [coordinateJoin, coordinateSplit, dif_neg h]

/-- Splitting a dependent tuple into one coordinate and all the remaining
coordinates. No arithmetic state or probability enters this equivalence. -/
noncomputable def coordinateBipartition (d : ι → ℕ) (p : ι) :
    ((q : ι) → Fin (d q)) ≃
      Fin (d p) × ((q : ComplementIndex p) → Fin (d q.val)) where
  toFun := coordinateSplit d p
  invFun := coordinateJoin d p
  left_inv := coordinateJoin_split d p
  right_inv := coordinateSplit_join d p

end PrimeBipartition

/-- CRT coordinates of the prime subsystem and its physical complement. -/
abbrev PrimeComplement (N : ℕ) (p : N.primeFactors) :=
  (q : ComplementIndex p) → Fin (primeRegisterDim N q.val)

/-- CRT equivalence from the residue register to a prime factor and its complement. -/
noncomputable def primeBipartitionEquiv (N : ℕ) (hN : 0 < N)
    (p : N.primeFactors) :
    Fin N ≃ Fin (primeRegisterDim N p) × PrimeComplement N p :=
  (primeCRTEquiv N hN).trans (coordinateBipartition (primeRegisterDim N) p)

section ReducedDensity

variable {β : Type*} [Fintype β]

/-- The partial trace of the physical rank-one matrix |u><v|, with
respect to a specified physical bipartition. The sum is over the
coordinate basis of the complementary register, not period labels. -/
noncomputable def partialTraceKetOuter (N M : ℕ) (e : Fin N ≃ Fin M × β)
    (u v : Fin N → ℂ) : RegisterMatrix M :=
  fun x y => ∑ z : β, u (e.symm (x,z)) * star (v (e.symm (y,z)))

end ReducedDensity

/-- The reduced state of a prime subsystem of the original coherent
cutoff register: trace out the complementary physical coordinates. -/
noncomputable def cutoffPrimeReducedState (B : ℕ) (p : (cutoffDimension B).primeFactors) :
    RegisterMatrix (primeRegisterDim (cutoffDimension B) p) :=
  partialTraceKetOuter (cutoffDimension B) (primeRegisterDim (cutoffDimension B) p)
    (primeBipartitionEquiv (cutoffDimension B) (cutoffDimension_pos B) p)
    (cutoffState B) (cutoffState B)

/-- The selected local sector vector indexed directly by the exponent. -/
noncomputable def primeSectorVector (N : ℕ) (hN : 0 < N)
    (p : N.primeFactors) (i : Fin (N.factorization p+1)) (a : Fin N) :
    Fin (primeRegisterDim N p) → ℂ :=
  primeUnitKet (p : ℕ) (N.factorization p) i.val (primeCRTEquiv N hN a p)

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

/-- The selected local sector family, at the physical origin. -/
noncomputable def cutoffPrimeSectorVector (B : ℕ) (p : (cutoffDimension B).primeFactors)
    (i : Fin ((cutoffDimension B).factorization p+1)) :
    Fin (primeRegisterDim (cutoffDimension B) p) → ℂ :=
  primeSectorVector (cutoffDimension B) (cutoffDimension_pos B) p i
    ⟨0, cutoffDimension_pos B⟩

/-- Real purity and linear entropy of the independently constructed
prime reduced physical density operator. -/
noncomputable def cutoffPrimePurity (B : ℕ) (p : (cutoffDimension B).primeFactors) : ℝ :=
  (Matrix.trace (cutoffPrimeReducedState B p * cutoffPrimeReducedState B p)).re

/-- The canonical complex primitive root for a cyclic register. -/
noncomputable def localFourierRoot (N : ℕ) : ℂ :=
  Complex.exp (((2 : ℕ) : ℂ) * (Real.pi : ℂ) * Complex.I / (N : ℂ))

/-- The normalized Fourier ket, with the positive exponential convention.
Its physical forward-shift eigenvalue is the inverse phase. -/
noncomputable def localFourierKet (N : ℕ) (i : Fin N) : Fin N → ℂ :=
  (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) • (fun x => (localFourierRoot N ^ i.val)^x.val)

/-- Complete product Fourier dephasing in the actual CRT factors. -/
noncomputable def canonicalProductFourierDephase (N : ℕ) (hN : 0 < N)
    (v : Fin N → ℂ) : RegisterMatrix N :=
  pureBasisDephase N (productFourierKet N hN (fun p => localFourierKet (primeRegisterDim N p))) v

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
  by_cases h : p ∈ s
  · simp only [groupCoordinateJoin, groupCoordinateSplit, dif_pos h]
  · simp only [groupCoordinateJoin, groupCoordinateSplit, dif_neg h]

theorem groupCoordinateSplit_join (d : ι → ℕ) (s : Finset ι) :
    Function.RightInverse (groupCoordinateJoin d s) (groupCoordinateSplit d s) := by
  intro z
  apply Prod.ext
  · funext p
    simp only [groupCoordinateJoin, groupCoordinateSplit, dif_pos p.property]
  · funext p
    have hp := (Finset.mem_sdiff.mp p.property).2
    simp only [groupCoordinateJoin, groupCoordinateSplit, dif_neg hp]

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

/-- Product factorization of the actual pure physical cutoff state
across a subset of its prime registers and the remaining registers.
The two group kets are arbitrary, not necessarily products internally. -/
def cutoffGroupSeparable (B : ℕ) (s : Finset (cutoffDimension B).primeFactors) : Prop :=
  ∃ (u : GroupCoordinates (cutoffDimension B) s → ℂ)
    (v : GroupCoordinates (cutoffDimension B) (Finset.univ \ s) → ℂ),
    ∀ x z, cutoffState B
      ((groupBipartitionEquiv (cutoffDimension B) (cutoffDimension_pos B) s).symm
        (x,z)) = u x * v z

/-! ## Classical windows and physical expectations -/

/-- The restricted summatory totient is defined independently of the
squarefree density and independently of its divisor expansion. -/
noncomputable def restrictedTotientSum (X q : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 X, if m.Coprime q then (m.totient : ℝ) else 0

/-- The window of denominators B < a ≤ B+H. -/
def localWindow (B H : ℕ) : Finset ℕ := Finset.Ioc B (B+H)

/-- The window signal centered with respect to the actual sampling period.
No asymptotic or arithmetic covariance formula is built into this signal. -/
noncomputable def localCenteredSignal (B H T m : ℕ) : ℝ :=
  ∑ a ∈ localWindow B H, moebiusReal a * centeredModularFraction m a T

/-- The empirical cross moment of two centered window signals, before
the normalization by the lengths of the two windows. -/
noncomputable def localCrossMoment (B H C K T : ℕ) : ℝ :=
  (∑ m ∈ Finset.range T,
    localCenteredSignal B H T m * localCenteredSignal C K T m) / (T : ℝ)

/-- The covariance of the two centered windows divided by the product of
their square-root lengths. Both window lengths are positive when used. -/
noncomputable def normalizedLocalCovariance (B H n T : ℕ) : ℝ :=
  localCrossMoment B H (n*B) (n*H) T /
    ((H : ℝ)*Real.sqrt (n : ℝ))

/-- The proposed limiting covariance coefficient, before Pearson division. -/
noncomputable def localCovarianceCoefficient (n : ℕ) : ℝ :=
  moebiusReal n * squarefreeDensity n /
    (((12 : ℕ) : ℝ)*(n : ℝ)*Real.sqrt (n : ℝ))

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

/-- A simple rate majorant for the mesoscopic regime. -/
noncomputable def localRate (B H : ℕ) : ℝ :=
  1/(B : ℝ)^2 + (H : ℝ)^2/(B : ℝ)^2 + Real.sqrt (B : ℝ)/(H : ℝ)

/-- An explicit finite modulus-dependent Pearson error constant. -/
noncomputable def classicalRateConstant (n : ℕ) : ℝ :=
  (((2 : ℕ) : ℝ)/localCovarianceCoefficient 1) *
    ((n : ℝ)*((n : ℝ)+1) + (n.divisors.card : ℝ) + 1 +
      ((4 : ℕ) : ℝ) * |localCovarianceCoefficient n| / localCovarianceCoefficient 1)

/-- Any positive common period suffices; this factorial provides a
canonical such period for every positive scale. -/
def localCommonPeriod (B H n : ℕ) : ℕ := (n*(B+H)).factorial

/-- The selected window uses the natural floor of B^(5/6). -/
noncomputable def optimalLocalWindow (B : ℕ) : ℕ :=
  ⌊(B : ℝ) ^ (((5 : ℕ) : ℝ)/((6 : ℕ) : ℝ))⌋₊

/-- The limiting coefficient of a restricted totient ratio.
The modulus q and the cutoff divisor a need not coincide. -/
noncomputable def restrictedTotientRatioLimit (q a : ℕ) : ℝ :=
  (squarefreeDensity q / squarefreeDensity 1) / (a : ℝ)^2

/-- Explicit coefficient of the logarithmic error in the ratio. -/
noncomputable def restrictedTotientRatioErrorConstant (q a : ℕ) : ℝ :=
  (((4 : ℕ) : ℝ)/squarefreeDensity 1) *
    ((q.divisors.card : ℝ)+|restrictedTotientRatioLimit q a|)

/-- Real expectations of the original physical correlation and coherence
observables on the independently constructed cutoff state. -/
noncomputable def physicalCorrelationExpectation (B n : ℕ) : ℝ :=
  (ketPair (cutoffDimension B) (cutoffState B)
    (globalCorrelationOperator (cutoffDimension B) (cutoffDimension_pos B) n *ᵥ
      cutoffState B)).re

/-- Real expectation of the physical coherence observable in the cutoff state. -/
noncomputable def physicalCoherenceExpectation (B n : ℕ) : ℝ :=
  (ketPair (cutoffDimension B) (cutoffState B)
    (globalCoherenceObservable (cutoffDimension B) (cutoffDimension_pos B) n
      ⟨0, cutoffDimension_pos B⟩ *ᵥ cutoffState B)).re

/-- A nonnegative explicit constant for the scaled quantum expectation's
logarithmic error bound. -/
noncomputable def physicalCorrelationRateConstant (n : ℕ) : ℝ :=
  Real.sqrt (n : ℝ) * |moebiusReal n| * restrictedTotientRatioErrorConstant n n

/-- View the actual prime-reduced purity as a function of natural cutoffs
and a fixed prime. The value at an absent prime is immaterial to the
limit; for every cutoff B at least p it is the actual physical purity. -/
noncomputable def physicalPrimePurity (B p : ℕ) : ℝ :=
  if h : p ∈ (cutoffDimension B).primeFactors then cutoffPrimePurity B ⟨p,h⟩ else 0

/-- The entropy function agrees with the original physical linear entropy
whenever the selected prime occurs in the register. -/
noncomputable def physicalPrimeLinearEntropy (B p : ℕ) : ℝ :=
  1 - physicalPrimePurity B p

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

/-! ## Exact bridges to the established research definitions

Each equation fixes the interpretation of a copied expression independently
of transparency and reducibility in the larger proof environment.
-/

section BridgeProofs

attribute [local reducible] cutoffDimension TruncatedSieveFlux.QuantumRegister.cutoffDimension

private theorem aqc_bridge_moebiusReal :
    @moebiusReal = @TruncatedSieveFlux.moebiusReal := by
  rfl

private theorem aqc_bridge_modularFractionMean :
    @modularFractionMean = @TruncatedSieveFlux.modularFractionMean := by
  rfl

private theorem aqc_bridge_centeredModularFraction :
    @centeredModularFraction = @TruncatedSieveFlux.centeredModularFraction := by
  delta centeredModularFraction TruncatedSieveFlux.centeredModularFraction
  try simp only [aqc_bridge_modularFractionMean]
  all_goals rfl

private theorem aqc_bridge_squarefreeDensityTerm :
    @squarefreeDensityTerm = @TruncatedSieveFlux.squarefreeDensityTerm := by
  delta squarefreeDensityTerm TruncatedSieveFlux.squarefreeDensityTerm
  try simp only [aqc_bridge_moebiusReal]
  all_goals rfl

private theorem aqc_bridge_squarefreeDensity :
    @squarefreeDensity = @TruncatedSieveFlux.squarefreeDensity := by
  delta squarefreeDensity TruncatedSieveFlux.squarefreeDensity
  try simp only [aqc_bridge_squarefreeDensityTerm]
  all_goals rfl

private theorem aqc_bridge_cyclicTranslation :
    @cyclicTranslation = @TruncatedSieveFlux.QuantumRegister.cyclicTranslation := by
  rfl

private theorem aqc_bridge_congruenceProjector :
    @congruenceProjector = @TruncatedSieveFlux.QuantumRegister.congruenceProjector := by
  rfl

private theorem aqc_bridge_congruenceDifference :
    @congruenceDifference = @TruncatedSieveFlux.QuantumRegister.congruenceDifference := by
  delta congruenceDifference TruncatedSieveFlux.QuantumRegister.congruenceDifference
  try simp only [aqc_bridge_congruenceProjector]
  all_goals rfl

private theorem aqc_bridge_primeSector :
    @primeSector = @TruncatedSieveFlux.QuantumRegister.primeSector := by
  funext p h k
  cases k <;> rfl

private theorem aqc_bridge_residueIndex :
    @residueIndex = @TruncatedSieveFlux.QuantumRegister.residueIndex := by
  rfl

private theorem aqc_bridge_ketPair :
    @ketPair = @TruncatedSieveFlux.QuantumRegister.ketPair := by
  rfl

private theorem aqc_bridge_primeKetWeight :
    @primeKetWeight = @TruncatedSieveFlux.QuantumRegister.primeKetWeight := by
  rfl

private theorem aqc_bridge_primeUnitKet :
    @primeUnitKet = @TruncatedSieveFlux.QuantumRegister.primeUnitKet := by
  delta primeUnitKet TruncatedSieveFlux.QuantumRegister.primeUnitKet
  try simp only [aqc_bridge_primeSector, aqc_bridge_primeKetWeight]
  all_goals rfl

private theorem aqc_bridge_finiteCRTCoordinates :
    @finiteCRTCoordinates = @TruncatedSieveFlux.QuantumRegister.finiteCRTCoordinates := by
  delta finiteCRTCoordinates TruncatedSieveFlux.QuantumRegister.finiteCRTCoordinates
  try simp only [aqc_bridge_residueIndex]
  all_goals rfl

private theorem aqc_bridge_finiteCRTEquiv :
    @finiteCRTEquiv = @TruncatedSieveFlux.QuantumRegister.finiteCRTEquiv := by
  funext ι inst n hn hc
  apply Equiv.ext
  intro x
  rfl

private theorem aqc_bridge_primeCRTEquiv :
    @primeCRTEquiv = @TruncatedSieveFlux.QuantumRegister.primeCRTEquiv := by
  funext N hN
  apply Equiv.ext
  intro x
  rfl

private theorem aqc_bridge_tensorMatrix :
    @tensorMatrix = @TruncatedSieveFlux.QuantumRegister.tensorMatrix := by
  rfl

private theorem aqc_bridge_sectorPeriod :
    @sectorPeriod = @TruncatedSieveFlux.QuantumRegister.sectorPeriod := by
  rfl

private theorem aqc_bridge_globalSector :
    @globalSector = @TruncatedSieveFlux.QuantumRegister.globalSector := by
  delta globalSector TruncatedSieveFlux.QuantumRegister.globalSector
  try simp only [aqc_bridge_primeSector, aqc_bridge_primeCRTEquiv, aqc_bridge_tensorMatrix]
  all_goals rfl

private theorem aqc_bridge_cutoffDimension :
    @cutoffDimension = @TruncatedSieveFlux.QuantumRegister.cutoffDimension := by
  rfl

private theorem aqc_bridge_cutoffSectorLabels :
    @cutoffSectorLabels = @TruncatedSieveFlux.QuantumRegister.cutoffSectorLabels := by
  delta cutoffSectorLabels TruncatedSieveFlux.QuantumRegister.cutoffSectorLabels
  try simp only [aqc_bridge_sectorPeriod, aqc_bridge_cutoffDimension]
  all_goals rfl

private theorem aqc_bridge_cutoffTotientWeight :
    @cutoffTotientWeight = @TruncatedSieveFlux.QuantumRegister.cutoffTotientWeight := by
  rfl

private theorem aqc_bridge_cutoffProjector :
    @cutoffProjector = @TruncatedSieveFlux.QuantumRegister.cutoffProjector := by
  delta cutoffProjector TruncatedSieveFlux.QuantumRegister.cutoffProjector
  try simp only [aqc_bridge_globalSector, aqc_bridge_cutoffDimension, aqc_bridge_cutoffSectorLabels]
  all_goals rfl

private theorem aqc_bridge_cutoffKetWeight :
    @cutoffKetWeight = @TruncatedSieveFlux.QuantumRegister.cutoffKetWeight := by
  delta cutoffKetWeight TruncatedSieveFlux.QuantumRegister.cutoffKetWeight
  try simp only [aqc_bridge_cutoffDimension, aqc_bridge_cutoffTotientWeight]
  all_goals rfl

private theorem aqc_bridge_cutoffState :
    @cutoffState = @TruncatedSieveFlux.QuantumRegister.cutoffState := by
  delta cutoffState TruncatedSieveFlux.QuantumRegister.cutoffState
  try simp only [aqc_bridge_cutoffDimension, aqc_bridge_cutoffProjector, aqc_bridge_cutoffKetWeight]
  all_goals rfl

private theorem aqc_bridge_symmetricTranslation :
    @symmetricTranslation = @TruncatedSieveFlux.QuantumRegister.symmetricTranslation := by
  delta symmetricTranslation TruncatedSieveFlux.QuantumRegister.symmetricTranslation
  try simp only [aqc_bridge_cyclicTranslation, Nat.cast_ofNat]
  all_goals rfl

private theorem aqc_bridge_primeThreshold :
    @primeThreshold = @TruncatedSieveFlux.QuantumRegister.primeThreshold := by
  delta primeThreshold TruncatedSieveFlux.QuantumRegister.primeThreshold
  try simp only [aqc_bridge_primeSector]
  all_goals rfl

private theorem aqc_bridge_primeCorrelationOperator :
    @primeCorrelationOperator = @TruncatedSieveFlux.QuantumRegister.primeCorrelationOperator := by
  delta primeCorrelationOperator TruncatedSieveFlux.QuantumRegister.primeCorrelationOperator
  try simp only [aqc_bridge_symmetricTranslation, aqc_bridge_primeThreshold]
  all_goals rfl

private theorem aqc_bridge_ketOuter :
    @ketOuter = @TruncatedSieveFlux.QuantumRegister.ketOuter := by
  rfl

private theorem aqc_bridge_primeCoherenceOperator :
    @primeCoherenceOperator = @TruncatedSieveFlux.QuantumRegister.primeCoherenceOperator := by
  delta primeCoherenceOperator TruncatedSieveFlux.QuantumRegister.primeCoherenceOperator
  try simp only [aqc_bridge_primeUnitKet, aqc_bridge_symmetricTranslation, aqc_bridge_ketOuter]
  all_goals rfl

private theorem aqc_bridge_physicalTensorOperator :
    @physicalTensorOperator = @TruncatedSieveFlux.QuantumRegister.physicalTensorOperator := by
  delta physicalTensorOperator TruncatedSieveFlux.QuantumRegister.physicalTensorOperator
  try simp only [aqc_bridge_primeCRTEquiv, aqc_bridge_tensorMatrix]
  all_goals rfl

private theorem aqc_bridge_correlationLocalFactor :
    @correlationLocalFactor = @TruncatedSieveFlux.QuantumRegister.correlationLocalFactor := by
  delta correlationLocalFactor TruncatedSieveFlux.QuantumRegister.correlationLocalFactor
  try simp only [aqc_bridge_primeCorrelationOperator]
  all_goals rfl

private theorem aqc_bridge_globalCorrelationOperator :
    @globalCorrelationOperator = @TruncatedSieveFlux.QuantumRegister.globalCorrelationOperator := by
  delta globalCorrelationOperator TruncatedSieveFlux.QuantumRegister.globalCorrelationOperator
  try simp only [aqc_bridge_physicalTensorOperator, aqc_bridge_correlationLocalFactor]
  all_goals rfl

private theorem aqc_bridge_coherenceLocalFactor :
    @coherenceLocalFactor = @TruncatedSieveFlux.QuantumRegister.coherenceLocalFactor := by
  delta coherenceLocalFactor TruncatedSieveFlux.QuantumRegister.coherenceLocalFactor
  try simp only [aqc_bridge_primeCRTEquiv, aqc_bridge_primeCoherenceOperator]
  all_goals rfl

private theorem aqc_bridge_globalCoherenceTransition :
    @globalCoherenceTransition = @TruncatedSieveFlux.QuantumRegister.globalCoherenceTransition := by
  delta globalCoherenceTransition TruncatedSieveFlux.QuantumRegister.globalCoherenceTransition
  try simp only [aqc_bridge_physicalTensorOperator, aqc_bridge_coherenceLocalFactor]
  all_goals rfl

private theorem aqc_bridge_globalCoherenceObservable :
    @globalCoherenceObservable = @TruncatedSieveFlux.QuantumRegister.globalCoherenceObservable := by
  delta globalCoherenceObservable TruncatedSieveFlux.QuantumRegister.globalCoherenceObservable
  try simp only [aqc_bridge_globalCoherenceTransition, Nat.cast_ofNat]
  all_goals rfl

private theorem aqc_bridge_registerNorm :
    @registerNorm = @TruncatedSieveFlux.QuantumRegister.registerNorm := by
  delta registerNorm TruncatedSieveFlux.QuantumRegister.registerNorm
  try simp only [Nat.cast_ofNat]
  all_goals rfl

private theorem aqc_bridge_registerContraction :
    @registerContraction = @TruncatedSieveFlux.QuantumRegister.registerContraction := by
  delta registerContraction TruncatedSieveFlux.QuantumRegister.registerContraction
  try simp only [aqc_bridge_registerNorm]
  all_goals rfl

private theorem aqc_bridge_pureBasisDephase :
    @pureBasisDephase = @TruncatedSieveFlux.QuantumRegister.pureBasisDephase := by
  delta pureBasisDephase TruncatedSieveFlux.QuantumRegister.pureBasisDephase
  try simp only [aqc_bridge_ketPair, aqc_bridge_ketOuter]
  all_goals rfl

private theorem aqc_bridge_productRegisterKet :
    @productRegisterKet = @TruncatedSieveFlux.QuantumRegister.productRegisterKet := by
  delta productRegisterKet TruncatedSieveFlux.QuantumRegister.productRegisterKet
  try simp only [aqc_bridge_primeCRTEquiv]
  all_goals rfl

private theorem aqc_bridge_productFourierKet :
    @productFourierKet = @TruncatedSieveFlux.QuantumRegister.productFourierKet := by
  delta productFourierKet TruncatedSieveFlux.QuantumRegister.productFourierKet
  try simp only [aqc_bridge_productRegisterKet]
  all_goals rfl

private theorem aqc_bridge_coordinateBipartition :
    @coordinateBipartition = @TruncatedSieveFlux.QuantumRegister.coordinateBipartition := by
  funext ι inst instEq d p
  apply Equiv.ext
  intro z
  rfl

private theorem aqc_bridge_primeBipartitionEquiv :
    @primeBipartitionEquiv = @TruncatedSieveFlux.QuantumRegister.primeBipartitionEquiv := by
  funext N hN p
  apply Equiv.ext
  intro z
  rfl

private theorem aqc_bridge_partialTraceKetOuter :
    @partialTraceKetOuter = @TruncatedSieveFlux.QuantumRegister.partialTraceKetOuter := by
  rfl

private theorem aqc_bridge_cutoffPrimeReducedState :
    @cutoffPrimeReducedState = @TruncatedSieveFlux.QuantumRegister.cutoffPrimeReducedState := by
  delta cutoffPrimeReducedState TruncatedSieveFlux.QuantumRegister.cutoffPrimeReducedState
  try simp only [aqc_bridge_cutoffDimension, aqc_bridge_cutoffState, aqc_bridge_primeBipartitionEquiv, aqc_bridge_partialTraceKetOuter]
  all_goals rfl

private theorem aqc_bridge_primeSectorVector :
    @primeSectorVector = @TruncatedSieveFlux.QuantumRegister.primeSectorVector := by
  delta primeSectorVector TruncatedSieveFlux.QuantumRegister.primeSectorVector
  try simp only [aqc_bridge_primeUnitKet, aqc_bridge_primeCRTEquiv]
  all_goals rfl

private theorem aqc_bridge_cutoffPrimeReducedEntry :
    @cutoffPrimeReducedEntry = @TruncatedSieveFlux.QuantumRegister.cutoffPrimeReducedEntry := by
  delta cutoffPrimeReducedEntry TruncatedSieveFlux.QuantumRegister.cutoffPrimeReducedEntry
  try simp only [aqc_bridge_ketPair, aqc_bridge_cutoffDimension, aqc_bridge_cutoffPrimeReducedState, aqc_bridge_primeSectorVector]
  all_goals rfl

private theorem aqc_bridge_cutoffPrimeSectorVector :
    @cutoffPrimeSectorVector = @TruncatedSieveFlux.QuantumRegister.cutoffPrimeSectorVector := by
  delta cutoffPrimeSectorVector TruncatedSieveFlux.QuantumRegister.cutoffPrimeSectorVector
  try simp only [aqc_bridge_cutoffDimension, aqc_bridge_primeSectorVector]
  all_goals rfl

private theorem aqc_bridge_cutoffPrimePurity :
    @cutoffPrimePurity = @TruncatedSieveFlux.QuantumRegister.cutoffPrimePurity := by
  delta cutoffPrimePurity TruncatedSieveFlux.QuantumRegister.cutoffPrimePurity
  try simp only [aqc_bridge_cutoffDimension, aqc_bridge_cutoffPrimeReducedState]
  all_goals rfl

private theorem aqc_bridge_localFourierRoot :
    @localFourierRoot = @TruncatedSieveFlux.QuantumRegister.localFourierRoot := by
  delta localFourierRoot TruncatedSieveFlux.QuantumRegister.localFourierRoot
  try simp only [Nat.cast_ofNat]
  all_goals rfl

private theorem aqc_bridge_localFourierKet :
    @localFourierKet = @TruncatedSieveFlux.QuantumRegister.localFourierKet := by
  delta localFourierKet TruncatedSieveFlux.QuantumRegister.localFourierKet
  try simp only [aqc_bridge_localFourierRoot]
  all_goals rfl

private theorem aqc_bridge_canonicalProductFourierDephase :
    @canonicalProductFourierDephase = @TruncatedSieveFlux.QuantumRegister.canonicalProductFourierDephase := by
  delta canonicalProductFourierDephase TruncatedSieveFlux.QuantumRegister.canonicalProductFourierDephase
  try simp only [aqc_bridge_pureBasisDephase, aqc_bridge_productFourierKet, aqc_bridge_localFourierKet]
  all_goals rfl

private theorem aqc_bridge_groupCoordinateEquiv :
    @groupCoordinateEquiv = @TruncatedSieveFlux.QuantumRegister.groupCoordinateEquiv := by
  funext ι inst instEq d s
  apply Equiv.ext
  intro z
  rfl

private theorem aqc_bridge_groupBipartitionEquiv :
    @groupBipartitionEquiv = @TruncatedSieveFlux.QuantumRegister.groupBipartitionEquiv := by
  funext N hN s
  apply Equiv.ext
  intro z
  rfl

private theorem aqc_bridge_cutoffGroupSeparable :
    @cutoffGroupSeparable = @TruncatedSieveFlux.QuantumRegister.cutoffGroupSeparable := by
  delta cutoffGroupSeparable TruncatedSieveFlux.QuantumRegister.cutoffGroupSeparable
  try simp only [aqc_bridge_cutoffDimension, aqc_bridge_cutoffState, aqc_bridge_groupBipartitionEquiv]
  all_goals rfl

private theorem aqc_bridge_restrictedTotientSum :
    @restrictedTotientSum = @TruncatedSieveFlux.ArithmeticQuantum.restrictedTotientSum := by
  rfl

private theorem aqc_bridge_localWindow :
    @localWindow = @TruncatedSieveFlux.ArithmeticQuantum.localWindow := by
  rfl

private theorem aqc_bridge_localCenteredSignal :
    @localCenteredSignal = @TruncatedSieveFlux.ArithmeticQuantum.localCenteredSignal := by
  delta localCenteredSignal TruncatedSieveFlux.ArithmeticQuantum.localCenteredSignal
  try simp only [aqc_bridge_moebiusReal, aqc_bridge_centeredModularFraction, aqc_bridge_localWindow]
  all_goals rfl

private theorem aqc_bridge_localCrossMoment :
    @localCrossMoment = @TruncatedSieveFlux.ArithmeticQuantum.localCrossMoment := by
  delta localCrossMoment TruncatedSieveFlux.ArithmeticQuantum.localCrossMoment
  try simp only [aqc_bridge_localCenteredSignal]
  all_goals rfl

private theorem aqc_bridge_normalizedLocalCovariance :
    @normalizedLocalCovariance = @TruncatedSieveFlux.ArithmeticQuantum.normalizedLocalCovariance := by
  delta normalizedLocalCovariance TruncatedSieveFlux.ArithmeticQuantum.normalizedLocalCovariance
  try simp only [aqc_bridge_localCrossMoment]
  all_goals rfl

private theorem aqc_bridge_localCovarianceCoefficient :
    @localCovarianceCoefficient = @TruncatedSieveFlux.ArithmeticQuantum.localCovarianceCoefficient := by
  delta localCovarianceCoefficient TruncatedSieveFlux.ArithmeticQuantum.localCovarianceCoefficient
  try simp only [aqc_bridge_moebiusReal, aqc_bridge_squarefreeDensity, Nat.cast_ofNat]
  all_goals rfl

private theorem aqc_bridge_localVariance :
    @localVariance = @TruncatedSieveFlux.ArithmeticQuantum.localVariance := by
  delta localVariance TruncatedSieveFlux.ArithmeticQuantum.localVariance
  try simp only [aqc_bridge_normalizedLocalCovariance]
  all_goals rfl

private theorem aqc_bridge_localCorrelation :
    @localCorrelation = @TruncatedSieveFlux.ArithmeticQuantum.localCorrelation := by
  delta localCorrelation TruncatedSieveFlux.ArithmeticQuantum.localCorrelation
  try simp only [aqc_bridge_normalizedLocalCovariance, aqc_bridge_localVariance]
  all_goals rfl

private theorem aqc_bridge_classicalCorrelationCoefficient :
    @classicalCorrelationCoefficient = @TruncatedSieveFlux.ArithmeticQuantum.classicalCorrelationCoefficient := by
  delta classicalCorrelationCoefficient TruncatedSieveFlux.ArithmeticQuantum.classicalCorrelationCoefficient
  try simp only [aqc_bridge_moebiusReal]
  all_goals rfl

private theorem aqc_bridge_localRate :
    @localRate = @TruncatedSieveFlux.ArithmeticQuantum.localRate := by
  rfl

private theorem aqc_bridge_classicalRateConstant :
    @classicalRateConstant = @TruncatedSieveFlux.ArithmeticQuantum.classicalRateConstant := by
  delta classicalRateConstant TruncatedSieveFlux.ArithmeticQuantum.classicalRateConstant
  try simp only [aqc_bridge_localCovarianceCoefficient, Nat.cast_ofNat]
  all_goals rfl

private theorem aqc_bridge_localCommonPeriod :
    @localCommonPeriod = @TruncatedSieveFlux.ArithmeticQuantum.localCommonPeriod := by
  rfl

private theorem aqc_bridge_optimalLocalWindow :
    @optimalLocalWindow = @TruncatedSieveFlux.ArithmeticQuantum.optimalLocalWindow := by
  delta optimalLocalWindow TruncatedSieveFlux.ArithmeticQuantum.optimalLocalWindow
  try simp only [Nat.cast_ofNat]
  all_goals rfl

private theorem aqc_bridge_restrictedTotientRatioLimit :
    @restrictedTotientRatioLimit = @TruncatedSieveFlux.ArithmeticQuantum.restrictedTotientRatioLimit := by
  delta restrictedTotientRatioLimit TruncatedSieveFlux.ArithmeticQuantum.restrictedTotientRatioLimit
  try simp only [aqc_bridge_squarefreeDensity]
  all_goals rfl

private theorem aqc_bridge_restrictedTotientRatioErrorConstant :
    @restrictedTotientRatioErrorConstant = @TruncatedSieveFlux.ArithmeticQuantum.restrictedTotientRatioErrorConstant := by
  delta restrictedTotientRatioErrorConstant TruncatedSieveFlux.ArithmeticQuantum.restrictedTotientRatioErrorConstant
  try simp only [aqc_bridge_squarefreeDensity, aqc_bridge_restrictedTotientRatioLimit, Nat.cast_ofNat]
  all_goals rfl

private theorem aqc_bridge_physicalCorrelationExpectation :
    @physicalCorrelationExpectation = @TruncatedSieveFlux.ArithmeticQuantum.physicalCorrelationExpectation := by
  delta physicalCorrelationExpectation TruncatedSieveFlux.ArithmeticQuantum.physicalCorrelationExpectation
  try simp only [aqc_bridge_ketPair, aqc_bridge_cutoffDimension, aqc_bridge_cutoffState, aqc_bridge_globalCorrelationOperator]
  all_goals rfl

private theorem aqc_bridge_physicalCoherenceExpectation :
    @physicalCoherenceExpectation = @TruncatedSieveFlux.ArithmeticQuantum.physicalCoherenceExpectation := by
  delta physicalCoherenceExpectation TruncatedSieveFlux.ArithmeticQuantum.physicalCoherenceExpectation
  try simp only [aqc_bridge_ketPair, aqc_bridge_cutoffDimension, aqc_bridge_cutoffState, aqc_bridge_globalCoherenceObservable]
  all_goals rfl

private theorem aqc_bridge_physicalCorrelationRateConstant :
    @physicalCorrelationRateConstant = @TruncatedSieveFlux.ArithmeticQuantum.physicalCorrelationRateConstant := by
  delta physicalCorrelationRateConstant TruncatedSieveFlux.ArithmeticQuantum.physicalCorrelationRateConstant
  try simp only [aqc_bridge_moebiusReal, aqc_bridge_restrictedTotientRatioErrorConstant]
  all_goals rfl

private theorem aqc_bridge_physicalPrimePurity :
    @physicalPrimePurity = @TruncatedSieveFlux.ArithmeticQuantum.physicalPrimePurity := by
  delta physicalPrimePurity TruncatedSieveFlux.ArithmeticQuantum.physicalPrimePurity
  try simp only [aqc_bridge_cutoffDimension, aqc_bridge_cutoffPrimePurity]
  all_goals rfl

private theorem aqc_bridge_physicalPrimeLinearEntropy :
    @physicalPrimeLinearEntropy = @TruncatedSieveFlux.ArithmeticQuantum.physicalPrimeLinearEntropy := by
  delta physicalPrimeLinearEntropy TruncatedSieveFlux.ArithmeticQuantum.physicalPrimeLinearEntropy
  try simp only [aqc_bridge_physicalPrimePurity]
  all_goals rfl

private theorem aqc_bridge_physicalPrimeReducedEntry :
    @physicalPrimeReducedEntry = @TruncatedSieveFlux.ArithmeticQuantum.physicalPrimeReducedEntry := by
  delta physicalPrimeReducedEntry TruncatedSieveFlux.ArithmeticQuantum.physicalPrimeReducedEntry
  try simp only [aqc_bridge_cutoffDimension, aqc_bridge_cutoffPrimeReducedEntry]
  all_goals rfl

end BridgeProofs

/-! ## Selected theorems -/

set_option maxHeartbeats 1000000 in
/-- Classical–quantum correlation correspondence, with finite physical realization,
optimal-window and general mesoscopic error bounds, and the arithmetic limit. -/
theorem classicalQuantumCorrelationTheorem (n : ℕ) (hn : 0 < n) :
    ((∀ B : ℕ, n ≤ B →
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
        (Real.sqrt (n : ℝ) * ∏ p ∈ n.primeFactors, ((p : ℝ)+1)))) ∧
    classicalCorrelationCoefficient 1 = 1 ∧
    (∀ H : ℕ → ℕ,
      (∀ᶠ B in atTop, 0 < H B) →
      Tendsto (fun B : ℕ => (H B : ℝ)/(B : ℝ)) atTop (𝓝 0) →
      Tendsto (fun B : ℕ => Real.sqrt (B : ℝ)/(H B : ℝ)) atTop (𝓝 0) →
      ∀ᶠ B : ℕ in atTop,
        0 < localVariance B (H B) (localCommonPeriod B (H B) n) ∧
        0 < localVariance (n*B) (n*H B) (localCommonPeriod B (H B) n) ∧
        |localCorrelation B (H B) n (localCommonPeriod B (H B) n) -
          Real.sqrt (n : ℝ)*physicalCorrelationExpectation B n| ≤
          classicalRateConstant n * localRate B (H B) +
            physicalCorrelationRateConstant n * ((7/2+Real.log B)/(B : ℝ))) := by
  simp only [aqc_bridge_ketPair, aqc_bridge_cutoffDimension, aqc_bridge_cutoffState,
    aqc_bridge_cutoffTotientWeight, aqc_bridge_restrictedTotientSum, aqc_bridge_globalCorrelationOperator,
    aqc_bridge_registerContraction, aqc_bridge_moebiusReal, aqc_bridge_localVariance,
    aqc_bridge_optimalLocalWindow, aqc_bridge_localCommonPeriod, aqc_bridge_localCorrelation,
    aqc_bridge_physicalCorrelationExpectation, aqc_bridge_classicalRateConstant, aqc_bridge_physicalCorrelationRateConstant,
    aqc_bridge_classicalCorrelationCoefficient, aqc_bridge_localRate]
  exact ⟨TruncatedSieveFlux.ArithmeticQuantum.classicalQuantumCorrelationTheorem n hn,
    TruncatedSieveFlux.ArithmeticQuantum.classicalCorrelationCoefficient_one,
    fun H hH hs hl =>
      TruncatedSieveFlux.ArithmeticQuantum.mesoscopicClassicalQuantumCorrelation_eventually_error_le
        H n hn hH hs hl⟩

set_option maxHeartbeats 1000000 in
open scoped ComplexOrder MatrixOrder in
/-- Arithmetic entanglement: reduced physical states, their limiting entries,
purity and linear entropy, and nonseparability across every proper split. -/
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
  simp only [aqc_bridge_physicalPrimePurity, aqc_bridge_physicalPrimeLinearEntropy, aqc_bridge_classicalCorrelationCoefficient,
    aqc_bridge_physicalPrimeReducedEntry, aqc_bridge_cutoffDimension, aqc_bridge_cutoffPrimeReducedState,
    aqc_bridge_cutoffPrimeReducedEntry, aqc_bridge_ketOuter, aqc_bridge_cutoffPrimeSectorVector,
    aqc_bridge_restrictedTotientSum, aqc_bridge_cutoffGroupSeparable]
  exact TruncatedSieveFlux.ArithmeticQuantum.arithmeticEntanglementTheorem

set_option maxHeartbeats 1000000 in
/-- Möbius quantum coherence: exact expectation, squarefree support and
its destruction by product Fourier dephasing, with correlation preserved. -/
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
  simp only [aqc_bridge_globalCoherenceObservable, aqc_bridge_cutoffDimension, aqc_bridge_registerContraction,
    aqc_bridge_physicalCoherenceExpectation, aqc_bridge_moebiusReal, aqc_bridge_restrictedTotientSum,
    aqc_bridge_physicalCorrelationExpectation, aqc_bridge_ketPair, aqc_bridge_cutoffState,
    aqc_bridge_canonicalProductFourierDephase, aqc_bridge_globalCorrelationOperator, aqc_bridge_classicalCorrelationCoefficient,
    aqc_bridge_ketOuter, aqc_bridge_productFourierKet, aqc_bridge_localFourierKet]
  exact TruncatedSieveFlux.ArithmeticQuantum.moebiusQuantumCoherenceTheorem n hn

end TruncatedSieveFluxAQCComparator
