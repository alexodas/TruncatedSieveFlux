module

public import Mathlib
import all QuantumRegisterResearch
import all PrimeMarginal
import all PrimeMarginalCRT

@[expose] public section

/-! Read the selected theorem at the end. Its definitions below reconstruct the state,
the observed coordinates, the geometry and the infinite-space convergence test. -/

namespace GeometrySpec.Register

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

end GeometrySpec.Register

open Matrix ComplexOrder Filter GeometrySpec.Register
open scoped Matrix Topology

namespace GeometrySpec.Model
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

def entry (B Q m n : ℕ) : ℝ :=
  Real.sqrt ((m.totient : ℝ) * n.totient) * mass Q (B / max m n) / mass 1 B

def marginal (B p q : ℕ) (r : J → ℕ) : Matrix (Labels B J) (Labels B J) ℂ :=
  Matrix.of fun x y => (entry B (modulus p q r) (period p q r x) (period p q r y) : ℂ)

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

def coherenceEndpoint {ι : Type} (K : ι → ι → ℝ) (A : ι → Prop) (e : ι) : Prop :=
  ∀ x y, A x → A y → x ≠ e → y ≠ e → K x e * K e y ≠ K x y

def coherenceBefore {ι : Type} (K : ι → ι → ℝ) (e x y : ι) : Prop :=
  x ≠ y ∧ K e x * K x y = K e y

def coherenceSelection {ι : Type} (K : ι → ι → ℝ) (active A : ι → Prop) : Prop :=
  (∀ x, A x → active x) ∧
  (∀ x y, A x → A y → x ≠ y → K x y ≠ 1) ∧
  (∀ x, active x → ∃ y, A y ∧ K x y = 1)

def radialCoordinate (B Q m : ℕ) : ℝ :=
  (Real.log (mass Q B) - Real.log (mass Q (B / m))) / 2

def additiveOnPhysicalChains {J : Type} [Fintype J] [DecidableEq J]
    (p q : ℕ) (r : J → ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ (B : ℕ) (_ : 0 < B) (s : Observed B) (C : Chart s p q r)
    (x y z : Labels B J), period p q r x ≤ period p q r y →
    period p q r y ≤ period p q r z → period p q r z ≤ B →
    f (periodCoherence C x z) = f (periodCoherence C x y) + f (periodCoherence C y z)

end

variable {J : Type} [Fintype J] [DecidableEq J]
/-! ## Zero extension and the limiting operator -/
open scoped Classical
variable {I : Type} [Fintype I]

def limitingEntry (Q m n : ℕ) : ℝ :=
  Real.sqrt ((m.totient : ℝ) * n.totient) *
    ((∏ p ∈ Q.primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) / ((max m n : ℕ) : ℝ)^2)

def fullPeriod (P : I → ℕ) (x : I → ℕ) := ∏ i, P i ^ x i

def labelExponents (B : ℕ) (K : Type) : Labels B K ↪ (Option (Option K) → ℕ) where
  toFun := expAt
  inj' := by
    intro x y he
    exact Prod.ext (Fin.ext (congrFun he none))
      (Prod.ext (Fin.ext (congrFun he (some none)))
        (funext fun i => Fin.ext (congrFun he (some (some i)))))

abbrev ExponentPair (K : Type) :=
  (Option (Option K) → ℕ) × (Option (Option K) → ℕ)

def extendLabels {B : ℕ} (A : Matrix (Labels B J) (Labels B J) ℂ)
    (z : ExponentPair J) : ℂ :=
  if h : z.1 ∈ Set.range (labelExponents B J) ∧ z.2 ∈ Set.range (labelExponents B J)
  then A (Classical.choose h.1) (Classical.choose h.2) else 0

abbrev ExponentHilbert (K : Type) := lp (fun _ : Option (Option K) → ℕ => ℂ) 2

def exponentVector (i : Option (Option J) → ℕ) : ExponentHilbert J :=
  lp.single 2 i 1

def kernelTerm (K : ExponentPair J → ℂ) (z : ExponentPair J) :
    ExponentHilbert J →L[ℂ] ExponentHilbert J :=
  K z • InnerProductSpace.rankOne ℂ (exponentVector z.1) (exponentVector z.2)

def kernelOperator (K : ExponentPair J → ℂ) : ExponentHilbert J →L[ℂ] ExponentHilbert J :=
  ∑' z, kernelTerm K z

def limitKernel (p q : ℕ) (r : J → ℕ) (z : ExponentPair J) : ℂ :=
  limitingEntry (modulus p q r) (fullPeriod (primes p q r) z.1)
    (fullPeriod (primes p q r) z.2)

/-! ## Nuclear costs and approximation by finite mixtures of product projectors -/
section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def nuclearCosts (T : H →L[ℂ] H) : Set ℝ :=
  {c | ∃ (I : Type) (a : I → ℂ) (u v : I → H),
    Summable (fun i => ‖a i • InnerProductSpace.rankOne ℂ (u i) (v i)‖) ∧
    T = ∑' i, a i • InnerProductSpace.rankOne ℂ (u i) (v i) ∧
    c = ∑' i, ‖a i • InnerProductSpace.rankOne ℂ (u i) (v i)‖}

def nuclearNorm (T : H →L[ℂ] H) : ℝ := sInf (nuclearCosts T)
end

def productProjectors (J : Type) [Fintype J] :
    Set (ExponentHilbert J →L[ℂ] ExponentHilbert J) :=
  {T | ∃ (v : ExponentHilbert J) (a : Option (Option J) → ℕ → ℂ),
    ‖v‖ = 1 ∧ (∀ i, HasSum (fun j => ‖a i j‖ ^ 2) 1) ∧
    (∀ x, v x = ∏ i, a i (x i)) ∧ T = InnerProductSpace.rankOne ℂ v v}

def fullySeparableLimit (L : ExponentHilbert J →L[ℂ] ExponentHilbert J) : Prop :=
  (nuclearCosts L).Nonempty ∧
  ∃ T : ℕ → (ExponentHilbert J →L[ℂ] ExponentHilbert J),
    (∀ B, T B ∈ convexHull ℝ (productProjectors J)) ∧
    (∀ B, (nuclearCosts (T B - L)).Nonempty) ∧
    Tendsto (fun B => nuclearNorm (T B - L)) atTop (𝓝 0)

def embeddedMarginal (B p q : ℕ) (r : J → ℕ) :=
  kernelOperator (extendLabels (marginal B p q r))

end CRT
end
end GeometrySpec.Model

end

public section

namespace TruncatedSieveFluxGeometryComparator
open GeometrySpec.Model GeometrySpec.Model.CRT Filter
open scoped Topology

section
variable {J : Type} {B p q : ℕ} {r : J → ℕ} {s : Observed B}

/-- Both translations keep the index equivalence and its prime values. -/
private def toProofChart (C : Chart s p q r) : SieveThreshold.CRT.Chart s p q r :=
  ⟨C.idx, C.value⟩

private def fromProofChart (C : SieveThreshold.CRT.Chart s p q r) : Chart s p q r :=
  ⟨C.idx, C.value⟩

end

set_option maxHeartbeats 3200000 in
/-- Finite order and rigidity, convergence of the physical marginal,
full separability of its limit and persistence of radial coherence.
The ten conclusions follow the order of the substantive result. -/
theorem radial_geometry_separable_limit {J : Type} [Fintype J] [DecidableEq J]
    {p q : ℕ} {r : J → ℕ} (hd : DistinctPrimes p q r) :
    (∀ᶠ B in atTop, ∃ (s : Observed B) (C : Chart s p q r),
    marginal B p q r = compress (frame C) (physical s)) ∧
    (∀ {B : ℕ} {s : Observed B} (C : Chart s p q r), 0 < B →
    ∀ x y z : Labels B J, period p q r x ≤ period p q r y →
      period p q r y ≤ period p q r z → period p q r z ≤ B →
      periodCoherence C x y * periodCoherence C y z = periodCoherence C x z) ∧
    (∀ {B : ℕ} {s : Observed B} (C : Chart s p q r), 0 < B →
    ∀ x y : Labels B J, period p q r x ≤ B → period p q r y ≤ B →
      (periodCoherence C x y = 1 ↔ residues (B / period p q r x) (modulus p q r) =
        residues (B / period p q r y) (modulus p q r))) ∧
    (∀ {B : ℕ} {s : Observed B} (C : Chart s p q r), 0 < B →
    ∀ A : Labels B J → Prop, coherenceSelection (periodCoherence C) (fun x => period p q r x ≤ B) A →
    (∃ e, A e ∧ coherenceEndpoint (periodCoherence C) A e) ∧
    ∀ e, A e → coherenceEndpoint (periodCoherence C) A e →
      (∀ x y, A x → A y → (coherenceBefore (periodCoherence C) e x y ↔
        period p q r x < period p q r y)) ∨
      (∀ x y, A x → A y → (coherenceBefore (periodCoherence C) e x y ↔
        period p q r y < period p q r x))) ∧
    (∀ f : ℝ → ℝ, ContinuousOn f (Set.Ioc 0 1) →
    (∀ u : ℝ, 0 < u → u ≤ 1 → 0 ≤ f u) →
    (∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ f u ≠ 0) → additiveOnPhysicalChains p q r f →
    ∃ c : ℝ, 0 < c ∧ (∀ u : ℝ, 0 < u → u ≤ 1 → f u = -c * Real.log u) ∧
      ∀ (B : ℕ) (s : Observed B) (C : Chart s p q r), 0 < B →
      ∀ x y : Labels B J, period p q r x ≤ B → period p q r y ≤ B →
      f (periodCoherence C x y) = c *
        |radialCoordinate B (modulus p q r) (period p q r x) -
         radialCoordinate B (modulus p q r) (period p q r y)|) ∧
    (∀ (m n : ℕ), 0 < m → m ≤ n → ∀ K : ℕ → ℝ,
    (∀ᶠ B in atTop, ∃ (s : Observed B) (C : Chart s p q r) (x y : Labels B J),
      period p q r x = m ∧ period p q r y = n ∧ K B = periodCoherence C x y) →
    Tendsto K atTop (𝓝 ((m : ℝ) / n)) ∧
    Tendsto (fun B => -Real.log (K B)) atTop (𝓝 (Real.log (n : ℝ) - Real.log (m : ℝ)))) ∧
    (∀ᶠ B in atTop, (nuclearCosts (embeddedMarginal B p q r)).Nonempty ∧
    (nuclearCosts (embeddedMarginal B p q r - kernelOperator (limitKernel p q r))).Nonempty) ∧
    (Tendsto (fun B => nuclearNorm
    (embeddedMarginal B p q r - kernelOperator (limitKernel p q r))) atTop (𝓝 0)) ∧
    (fullySeparableLimit (kernelOperator (limitKernel p q r))) ∧
    (∀ m n : ℕ, 0 < m → 0 < n →
    limitingEntry (modulus p q r) m n /
      Real.sqrt (limitingEntry (modulus p q r) m m * limitingEntry (modulus p q r) n n) =
        Real.exp (-|Real.log (m : ℝ) - Real.log (n : ℝ)|)) := by
  have hd' : SieveThreshold.DistinctPrimes p q r := ⟨hd.prime, hd.inj⟩
  have h := SieveThreshold.CRT.radial_geometry_separable_limit hd'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h.nuclear, h.convergence, h.separable, h.persistence⟩
  · filter_upwards [h.physical_model] with B hB
    obtain ⟨s, C, he⟩ := hB
    exact ⟨s, fromProofChart C, he⟩
  · intro B s C hB
    exact h.composition (toProofChart C) hB
  · intro B s C hB
    exact h.classes (toProofChart C) hB
  · intro B s C hB
    exact h.orientation (toProofChart C) hB
  · intro f hf hn hne ha
    have ha' : SieveThreshold.CRT.additiveOnPhysicalChains p q r f := by
      intro B hB s C
      exact ha B hB s (fromProofChart C)
    obtain ⟨c, hc, hlog, hr⟩ := h.rigidity f hf hn hne ha'
    refine ⟨c, hc, hlog, ?_⟩
    intro B s C
    exact hr B s (toProofChart C)
  · intro m n hm hmn K hK
    refine h.fixed_pair m n hm hmn K ?_
    filter_upwards [hK] with B hB
    obtain ⟨s, C, x, y, hx, hy, he⟩ := hB
    exact ⟨s, toProofChart C, x, y, hx, hy, he⟩

#print axioms radial_geometry_separable_limit

end TruncatedSieveFluxGeometryComparator
