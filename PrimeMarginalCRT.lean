module

public import PrimeMarginal
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.Order.Archimedean
public import ArithmeticQuantumResearch
public import QuantumRegisterResearch
import all ArithmeticQuantumResearch
import all QuantumRegisterResearch

/-!
# Entanglement of joint marginals of the physical CRT cutoff state

The main theorem is `SieveThreshold.CRT.physical_prime_marginal_bound`.
It fixes one observed group of prime registers, uses the coordinate partial
trace of `cutoffState`, and compares it to arbitrary physical PPT states.
Neither the state nor the set of fully separable competitors depends on
the split. A split-dependent choice of two primes occurs only in the proof.

The local frame consists of the normalized sector vectors at the physical
origin, extended by zero columns. Its compression need not preserve the
trace of a competitor. The pointwise bound `marginal_ppt_lower` allows
this trace loss.
-/

@[expose] public section
open Matrix ComplexOrder TruncatedSieveFlux.QuantumRegister
open scoped Matrix
namespace SieveThreshold
noncomputable section

/-! ## Contractivity of compression by a partial isometry -/

section
open Unitary
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def compress (E : Matrix ι κ ℂ) (X : Matrix ι ι ℂ) := Eᴴ * X * E

theorem envelope_trace_bound {X Y : Matrix ι ι ℂ} (h : X.IsHermitian)
    (hp : (Y+X).PosSemidef) (hm : (Y-X).PosSemidef) :
    traceNorm h ≤ (trace Y).re := by
  let U := (h.eigenvectorUnitary : Matrix ι ι ℂ)
  have he : Uᴴ * X * U = diagonal (fun i => (h.eigenvalues i : ℂ)) :=
    by
      have hc := h.conjStarAlgAut_star_eigenvectorUnitary
      rw [conjStarAlgAut_star_apply] at hc
      exact hc
  have ht : trace (Uᴴ * Y * U) = trace Y := by
    rw [trace_mul_cycle, show U * Uᴴ = 1 from coe_mul_star_self h.eigenvectorUnitary, one_mul]
  have ha := hp.conjTranspose_mul_mul_same U
  have hb := hm.conjTranspose_mul_mul_same U
  rw [Matrix.mul_add, Matrix.add_mul, he] at ha
  rw [Matrix.mul_sub, Matrix.sub_mul, he] at hb
  rw [← ht, trace, Complex.re_sum]
  apply Finset.sum_le_sum
  intro i _
  have a := (Complex.nonneg_iff.mp (ha.diag_nonneg (i:=i))).1
  have b := (Complex.nonneg_iff.mp (hb.diag_nonneg (i:=i))).1
  simp at a b
  rw [diag_apply, abs_le]
  constructor <;> linarith

omit [DecidableEq κ] in
theorem compression_trace {Y : Matrix ι ι ℂ} (hy : Y.PosSemidef)
    (E : Matrix ι κ ℂ) (hE : E * Eᴴ * E = E) :
    (trace (compress E Y)).re ≤ (trace Y).re := by
  let P := E * Eᴴ
  have hs : Pᴴ = P := by simp [P]
  have hi : P * P = P := by
    unfold P
    rw [← Matrix.mul_assoc, hE]
  have hn := (Complex.nonneg_iff.mp
    (hy.conjTranspose_mul_mul_same (1 - P)).trace_nonneg).1
  rw [conjTranspose_sub, conjTranspose_one, hs, trace_mul_cycle,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    hi, sub_self, sub_zero, Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re] at hn
  rw [compress, trace_mul_cycle]
  exact sub_nonneg.mp hn

theorem compression_contracts {X : Matrix ι ι ℂ} (hx : X.IsHermitian)
    (E : Matrix ι κ ℂ) (hE : E * Eᴴ * E = E) (hc : (compress E X).IsHermitian) :
    traceNorm hc ≤ traceNorm hx := by
  obtain ⟨Y,hy,hp,hm,ht⟩ := spectralEnvelope hx
  have ha := hp.conjTranspose_mul_mul_same E
  have hb := hm.conjTranspose_mul_mul_same E
  rw [Matrix.mul_add, Matrix.add_mul] at ha
  rw [Matrix.mul_sub, Matrix.sub_mul] at hb
  exact (envelope_trace_bound hc ha hb).trans ((compression_trace hy E hE).trans_eq ht)

end


namespace CRT

/-! ## Physical sector vectors and the padded frame -/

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

variable (C : Chart s p q r)

theorem Chart.distinct (C : Chart s p q r) : DistinctPrimes p q r where
  prime i := by rw [C.value]; exact Nat.prime_of_mem_primeFactors (C.idx i).val.property
  inj i j he := by
    rw [C.value, C.value] at he
    exact C.idx.injective (Subtype.ext (Subtype.ext he))

theorem Chart.coord (C : Chart s p q r) (i : s) :
    primes p q r (C.idx.symm i) = (i.val : ℕ) := by
  rw [C.value, C.idx.apply_symm_apply]

def localVec (B : ℕ) (i : Factors B) (a : ℕ) :
    Fin (primeRegisterDim (cutoffDimension B) i) → ℂ :=
  if h : a < (cutoffDimension B).factorization i + 1 then
    cutoffPrimeSectorVector B i ⟨a,h⟩ else 0

def colVec (s : Observed B) (a : s → ℕ) (z : Space B s) : ℂ :=
  ∏ i : s, localVec B i.val (a i) (z i)

def InRange (s : Observed B) (a : s → ℕ) :=
  ∀ i : s, a i < (cutoffDimension B).factorization i.val + 1

theorem col_zero {a : s → ℕ} (h : ¬ InRange s a) (z : Space B s) :
    colVec s a z = 0 := by
  unfold InRange at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [localVec, hi])

theorem col_unit {a : s → ℕ} (h : InRange s a) :
    ∑ z, star (colVec s a z) * colVec s a z = 1 := by
  unfold colVec
  rw [tensorKet_pair]
  apply Finset.prod_eq_one
  intro i _
  simp [localVec, h i, cutoffPrimeSectorVector_pair]

theorem col_orth {a b : s → ℕ} (h : a ≠ b) :
    ∑ z, star (colVec s a z) * colVec s b z = 0 := by
  classical
  unfold colVec
  rw [tensorKet_pair]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  by_cases ha : a i < (cutoffDimension B).factorization i.val + 1
  · by_cases hb : b i < (cutoffDimension B).factorization i.val + 1
    · simp [localVec, ha, hb, cutoffPrimeSectorVector_pair, Fin.ext_iff, hi]
    · simp [localVec, hb, ketPair_apply]
  · simp [localVec, ha, ketPair_apply]

def coords (C : Chart s p q r) (x : Labels B J) (i : s) := expAt x (C.idx.symm i)

theorem coords_inj (C : Chart s p q r) : Function.Injective (coords C) := by
  intro x y he
  have hh (i : Option (Option J)) : expAt x i = expAt y i := by
    simpa [coords] using congrFun he (C.idx i)
  exact Prod.ext (Fin.ext (hh none)) (Prod.ext (Fin.ext (hh (some none)))
    (funext fun i => Fin.ext (hh (some (some i)))))

def frame (C : Chart s p q r) : Matrix (Space B s) (Labels B J) ℂ :=
  Matrix.of fun z x => colVec s (coords C x) z

theorem frame_orth (C : Chart s p q r) {x y : Labels B J} (h : x ≠ y) :
    ((frame C)ᴴ * frame C) x y = 0 := by
  simpa only [Matrix.mul_apply, conjTranspose_apply, frame, of_apply] using col_orth ((coords_inj C).ne h)

theorem frame_unit (C : Chart s p q r) (x : Labels B J) (h : InRange s (coords C x)) :
    ((frame C)ᴴ * frame C) x x = 1 := by
  simpa only [Matrix.mul_apply, conjTranspose_apply, frame, of_apply] using col_unit h

theorem frame_partial_isometry [Fintype J] [DecidableEq J] (C : Chart s p q r) :
    frame C * (frame C)ᴴ * frame C = frame C := by
  classical
  rw [Matrix.mul_assoc]
  ext z x : 1
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · by_cases h : InRange s (coords C x)
    · rw [frame_unit C x h, mul_one]
    · simp [frame, col_zero h]
  · intro y _ h
    rw [frame_orth C h, mul_zero]
  · simp

end

/-! ## The CRT wavefunction and orthogonal residual states -/

section
variable {B p q : ℕ} {J : Type} [Fintype J] {r : J → ℕ}
variable {s : Observed B} (C : Chart s p q r)

def valuation (s : Observed B) (d : ℕ) (i : s) := d.factorization i.val

def env (s : Observed B) (d : ℕ) := colVec (restSet s) (valuation (restSet s) d)

/-- Coefficient matrix of the actual cutoff state in the CRT coordinate split. -/
def wave (s : Observed B) : Matrix (Space B s) (Space B (restSet s)) ℂ :=
  Matrix.of fun z w => cutoffState B
    ((groupBipartitionEquiv _ (cutoffDimension_pos B) s).symm (z,w))

def physical (s : Observed B) := wave s * (wave s)ᴴ

theorem physical_trace (s : Observed B) (hB : 0 < B) : (physical s).trace = 1 := by
  let e := groupBipartitionEquiv _ (cutoffDimension_pos B) s
  rw [← cutoffState_normalized B hB, ketPair_apply, ← Equiv.sum_comp e.symm,
    Fintype.sum_prod_type]
  simp only [physical, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, wave, of_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

theorem val_range (s : Observed B) {d : ℕ} (hd : 0 < d) (hdB : d ≤ B) :
    InRange s (valuation s d) := by
  intro i
  exact Nat.lt_succ_of_le (((Nat.factorization_le_iff_dvd hd.ne'
    (cutoffDimension_pos B).ne').mpr (dvd_cutoffDimension B d hd hdB)) i.val)

theorem val_tensor (s : Observed B) (d : Finset.Icc 1 B) (z : Space B s) :
    (∏ i : s, localSectorKet _ (cutoffDimension_pos B) i.val
      ((cutoffSectorEquiv B).symm d).val ⟨0,cutoffDimension_pos B⟩ (z i)) =
      colVec s (valuation s d) z := by
  unfold colVec
  apply Finset.prod_congr rfl
  intro i _
  have hv := val_range s (Finset.mem_Icc.mp d.property).1 (Finset.mem_Icc.mp d.property).2 i
  rw [localVec, dite_eq_left hv]
  change cutoffPrimeSectorVector B i.val (((cutoffSectorEquiv B).symm d).val i.val) (z i) = _
  congr 2
  exact Fin.ext (cutoffSectorEquiv_symm_factorization B d i.val)

theorem wave_expansion (s : Observed B) (hB : 0 < B)
    (z : Space B s) (w : Space B (restSet s)) :
    wave s z w = ∑ d ∈ Finset.Icc 1 B, (cutoffPeriodAmplitude B d : ℂ) *
      (colVec s (valuation s d) z * env s d w) := by
  rw [wave, of_apply, cutoffState_tensor_expansion_period B hB, Finset.sum_apply,
    ← Finset.sum_coe_sort (Finset.Icc 1 B)]
  apply Finset.sum_congr rfl
  intro d _
  rw [Pi.smul_apply, smul_eq_mul, globalProductKet_group_apply, val_tensor s d,
    val_tensor (restSet s) d]
  rfl

include C

theorem observed_val (x : Labels B J) {u : ℕ} (hu : 0 < u)
    (hc : u.Coprime (modulus p q r)) :
    valuation s (period p q r x * u) = coords C x := by
  funext i
  unfold valuation coords
  rw [← C.coord i, recover_exponents C.distinct x hu hc]

theorem outside_val (x : Labels B J) {u : ℕ} (hu : 0 < u) :
    valuation (restSet s) (period p q r x * u) = valuation (restSet s) u := by
  classical
  funext i
  unfold valuation
  rw [Nat.factorization_mul (period_pos C.distinct x).ne' hu.ne', Finsupp.add_apply,
    product_period, Nat.factorization_prod_apply
      (fun j _ => (pow_pos (C.distinct.prime j).pos _).ne'), Finset.sum_eq_zero, zero_add]
  intro j _
  have hn : (i.val : ℕ) ≠ primes p q r j := by
    rw [C.value]
    intro he
    exact (Finset.mem_sdiff.mp i.property).2 ((Subtype.ext he : i.val = (C.idx j).val).symm ▸
      (C.idx j).property)
  rw [(C.distinct.prime j).factorization_pow]
  simp [hn]

theorem env_orth {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hub : u ≤ B) (hvb : v ≤ B)
    (hc : u.Coprime (modulus p q r)) (hd : v.Coprime (modulus p q r)) (hne : u ≠ v) :
    ∑ w, star (env s u w) * env s v w = 0 := by
  apply col_orth
  intro he
  apply hne
  let a : Finset.Icc 1 B := ⟨u, Finset.mem_Icc.mpr ⟨hu,hub⟩⟩
  let b : Finset.Icc 1 B := ⟨v, Finset.mem_Icc.mpr ⟨hv,hvb⟩⟩
  suffices hh : (cutoffSectorEquiv B).symm a = (cutoffSectorEquiv B).symm b from
    congrArg Subtype.val ((cutoffSectorEquiv B).symm.injective hh)
  apply Subtype.ext
  funext i
  apply Fin.ext
  rw [cutoffSectorEquiv_symm_factorization, cutoffSectorEquiv_symm_factorization]
  change u.factorization i = v.factorization i
  by_cases hi : i ∈ s
  · rw [← C.coord ⟨i,hi⟩, (residual_coprime C.distinct hu).mp hc,
      (residual_coprime C.distinct hv).mp hd]
  · exact congrFun he ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩⟩

end

/-! ## Projection of the physical wavefunction -/

section
variable {B p q : ℕ} {J : Type} [Fintype J] {r : J → ℕ}
variable {s : Observed B} (C : Chart s p q r)

def residues (B Q : ℕ) := (Finset.Icc 1 B).filter (fun u => u.Coprime Q)

theorem weight_eq (B : ℕ) : mass 1 B = (cutoffTotientWeight B : ℝ) := by
  simp [mass, cutoffTotientWeight_eq_sum]

theorem project_wave (C : Chart s p q r) (hB : 0 < B) (x : Labels B J)
    (w : Space B (restSet s)) :
    ((frame C)ᴴ * wave s) x w =
      ∑ u ∈ residues B (modulus p q r), residueKet B p q r u x * env s u w := by
  classical
  let keep (d : ℕ) := valuation s d = coords C x
  let _ : DecidablePred keep := Classical.decPred _
  let M := period p q r x
  let S := (residues B (modulus p q r)).filter (fun u => M * u ≤ B)
  have hh (u : ℕ) (hu : u ∈ S) :
      0 < u ∧ u.Coprime (modulus p q r) ∧ M * u ≤ B := by
    obtain ⟨hu₁,hu₂⟩ := Finset.mem_filter.mp hu
    exact ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hu₁).1).1,
      (Finset.mem_filter.mp hu₁).2,hu₂⟩
  have hm := period_pos C.distinct x
  calc
    _ = ∑ d ∈ (Finset.Icc 1 B).filter keep, (cutoffPeriodAmplitude B d : ℂ) * env s d w := by
      rw [Matrix.mul_apply, Finset.sum_filter]
      simp only [conjTranspose_apply, frame, of_apply, wave_expansion s hB, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      have ha := val_range s (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2
      have he (z : Space B s) :
          star (colVec s (coords C x) z) * ((cutoffPeriodAmplitude B d : ℂ) *
            (colVec s (valuation s d) z * env s d w)) =
          (star (colVec s (coords C x) z) * colVec s (valuation s d) z) *
            ((cutoffPeriodAmplitude B d : ℂ) * env s d w) := by ring
      simp only [he, ← Finset.sum_mul]
      split
      · next h =>
        rw [show coords C x = valuation s d from Eq.symm h, col_unit ha, one_mul]
      · next h =>
        rw [col_orth (show coords C x ≠ valuation s d from Ne.symm h), zero_mul]
    _ = ∑ u ∈ S, residueKet B p q r u x * env s u w := by
      symm
      apply Finset.sum_bij (fun u _ => M * u)
      · intro u hu
        obtain ⟨hu₀,hc,hle⟩ := hh u hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hm hu₀,hle⟩,
          observed_val C x hu₀ hc⟩
      · intro u _ v _ h
        exact Nat.eq_of_mul_eq_mul_left hm h
      · intro d hd
        obtain ⟨hmemb,hkeep⟩ := Finset.mem_filter.mp hd
        obtain ⟨h0,h1⟩ := Finset.mem_Icc.mp hmemb
        obtain ⟨y,u,hu,huB,hc,hprod⟩ := label_exists C.distinct h0 h1
        have hxy : y = x := coords_inj C
          ((observed_val C y hu hc).symm.trans (hprod.symm ▸ (show valuation s d = coords C x from hkeep)))
        subst y
        exact ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hu,huB⟩,hc⟩,hprod.le.trans h1⟩,hprod⟩
      · intro u hu
        obtain ⟨hu₀,hc,hle⟩ := hh u hu
        dsimp only [M, residueKet, amplitude, env]
        rw [ite_eq_left (And.intro hc hle), weight_eq, outside_val C x hu₀]
        rfl
    _ = _ := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro u hu hn
      have hf : ¬ period p q r x * u ≤ B := fun h => hn (Finset.mem_filter.mpr ⟨hu,h⟩)
      simp [residueKet, amplitude, hf]

end

/-! ## Partial trace and the reduced matrix in period coordinates -/

section
variable {B p q : ℕ} {J : Type} [Fintype J] {r : J → ℕ}
variable {s : Observed B} (C : Chart s p q r)

private theorem gram_sum {ι : Type} [Fintype ι] (S : Finset ℕ) (f : ℕ → ι → ℂ)
    (h : ∀ u ∈ S, ∀ v ∈ S, ∑ i, star (f v i) * f u i = if u = v then 1 else 0)
    (a b : ℕ → ℂ) :
    ∑ i, (∑ u ∈ S, a u * f u i) * star (∑ v ∈ S, b v * f v i) =
      ∑ u ∈ S, a u * star (b u) := by
  simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem u hu]
  · have hh := h u hu u hu
    rw [ite_eq_left rfl] at hh
    calc
      _ = (a u * star (b u)) * (∑ i, star (f u i) * f u i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by rw [hh, mul_one]
  · intro v hv hne
    have hh := h v hv u hu
    rw [ite_eq_right hne] at hh
    calc
      _ = (a v * star (b u)) * (∑ i, star (f u i) * f v i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by rw [hh, mul_zero]

theorem compressed_physical (C : Chart s p q r) (hB : 0 < B) :
    compress (frame C) (physical s) = reduced B p q r := by
  have he : compress (frame C) (physical s) =
      ((frame C)ᴴ * wave s) * ((frame C)ᴴ * wave s)ᴴ := by
    simp [compress, physical, Matrix.mul_assoc]
  have ho : ∀ u ∈ residues B (modulus p q r), ∀ v ∈ residues B (modulus p q r),
      ∑ w, star (env s v w) * env s u w = if u = v then 1 else 0 := by
    intro u hu v hv
    obtain ⟨hu₁,hu₂⟩ := Finset.mem_filter.mp hu
    obtain ⟨hv₁,hv₂⟩ := Finset.mem_filter.mp hv
    obtain ⟨h0,h1⟩ := Finset.mem_Icc.mp hu₁
    obtain ⟨h2,h3⟩ := Finset.mem_Icc.mp hv₁
    split
    · next h => subst v; exact col_unit (val_range _ h0 h1)
    · next h => exact env_orth C h2 h0 h3 h1 hv₂ hu₂ (Ne.symm h)
  rw [he]
  ext x y : 1
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, project_wave C hB, reduced, Matrix.sum_apply, outer,
    vecMulVec_apply, Pi.star_apply]
  rw [gram_sum _ _ ho (fun u => residueKet B p q r u x) (fun u => residueKet B p q r u y)]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro u hu hn
  have hf : ¬u.Coprime (modulus p q r) := fun h => hn (Finset.mem_filter.mpr ⟨hu,h⟩)
  simp [residueKet, amplitude, hf]

end

/-! ## Compression and partial transpose -/

section
variable {B p q : ℕ} {J : Type} [Fintype J] {r : J → ℕ}
variable {s : Observed B} (C : Chart s p q r)

def swapAt (a : s → Bool) (z w : Space B s) : Space B s :=
  fun i => if a i then w i else z i

def swapPair (a : s → Bool) : Space B s × Space B s ≃ Space B s × Space B s :=
  Function.Involutive.toPerm (fun t => (swapAt a t.1 t.2, swapAt a t.2 t.1)) (by
    rintro ⟨z,w⟩
    apply Prod.ext <;> funext i <;> cases hi : a i <;> simp [swapAt,hi])

def physicalPT (a : s → Bool) (σ : Matrix (Space B s) (Space B s) ℂ) :=
  Matrix.of fun z w => σ (swapAt a z w) (swapAt a w z)

def sideOf (C : Chart s p q r) (a : s → Bool) := fun j => a (C.idx (some (some j)))

def twist (a : s → Bool) (C : Chart s p q r) :
    Matrix (Space B s) (Labels B J) ℂ :=
  Matrix.of fun z x => ∏ i : s,
    if a i then star (localVec B i.val (coords C x i) (z i))
    else localVec B i.val (coords C x i) (z i)

omit [Fintype J] in
theorem coords_mix (C : Chart s p q r) (a : s → Bool)
    (hp : a (C.idx none) = true) (hq : a (C.idx (some none)) = false)
    (x y : Labels B J) (i : s) :
    coords C (mix (sideOf C a) x y) i =
      if a i then coords C y i else coords C x i := by
  obtain ⟨j,rfl⟩ := C.idx.surjective i
  rcases j with _|(_|j)
  · simp [coords, expAt, mix, hp]
  · simp [coords, expAt, mix, hq]
  · cases hh : a (C.idx (some (some j))) <;> simp [coords,expAt,mix,sideOf,hh]

theorem compression_sum {ι κ : Type} [Fintype ι] (A : Matrix ι κ ℂ)
    (σ : Matrix ι ι ℂ) (x y : κ) :
    compress A σ x y = ∑ z : ι × ι, star (A z.1 x) * A z.2 y * σ z.1 z.2 := by
  simp only [compress, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype J] in
theorem transpose_compress (C : Chart s p q r) (a : s → Bool)
    (hp : a (C.idx none) = true) (hq : a (C.idx (some none)) = false)
    (σ : Matrix (Space B s) (Space B s) ℂ) :
    partialTranspose (sideOf C a) (compress (frame C) σ) =
      compress (twist a C) (physicalPT a σ) := by
  ext x y : 1
  rw [partialTranspose, of_apply, compression_sum, compression_sum,
    ← Equiv.sum_comp (swapPair a)]
  apply Finset.sum_congr rfl
  rintro ⟨z,w⟩ _
  change star (frame C (swapAt a z w) (mix (sideOf C a) x y)) *
    frame C (swapAt a w z) (mix (sideOf C a) y x) * σ (swapAt a z w) (swapAt a w z) =
    star (twist a C z x) * twist a C w y * σ (swapAt a z w) (swapAt a w z)
  congr 1
  simp only [frame, twist, of_apply, colVec, star_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [coords_mix C a hp hq, coords_mix C a hp hq]
  cases hi : a i <;> simp [swapAt,hi,mul_comm]

end

/-! ## Uniformity over all splits in the same physical space -/

section
variable {B p q : ℕ} {J : Type} [Fintype J] {r : J → ℕ}
variable {s : Observed B} (C : Chart s p q r)

def volume (s : Observed B) := ∏ i : s, (i.val : ℕ)

def coefficient (s : Observed B) := uniformGain (volume s) (s.card - 2)

def lower (s : Observed B) :=
  coefficient s * (Real.log B) ^ (s.card - 1) / B

theorem chart_volume (C : Chart s p q r) : modulus p q r = volume s := by
  rw [product_modulus, volume, ← Equiv.prod_comp C.idx]
  exact Finset.prod_congr rfl fun i _ => C.value i

theorem chart_card (C : Chart s p q r) : s.card = Fintype.card J + 2 := by
  simpa [Fintype.card_option, Nat.add_assoc] using (Fintype.card_congr C.idx).symm

private theorem norm_eq {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : Matrix ι ι ℂ}
    (e : X = Y) (hx : X.IsHermitian) (hy : Y.IsHermitian) :
    traceNorm hx = traceNorm hy := by subst Y; rfl

theorem chart_bound [DecidableEq J] (C : Chart s p q r) (hB : 0 < B) (hpq : p < q)
    (a : s → Bool) (hp : a (C.idx none) = true) (hq : a (C.idx (some none)) = false)
    (σ : Matrix (Space B s) (Space B s) ℂ) (hs : σ.PosSemidef)
    (ht : (physicalPT a σ).PosSemidef) :
    0 < coefficient s ∧ lower s ≤
      traceNorm ((posSemidef_self_mul_conjTranspose (wave s)).1.sub hs.1) := by
  have hc := C.distinct
  have hp0 : p.Prime := hc.prime none
  have hq0 : q.Prime := hc.prime (some none)
  have hr : ∀ i, (r i).Prime := fun i => hc.prime (some (some i))
  have hqB : q ≤ B := by
    change primes p q r (some none) ≤ B
    rw [C.value]
    exact ((mem_cutoffDimension_primeFactors B _ hB).mp (C.idx (some none)).val.property).2
  obtain ⟨hu,hg⟩ := uniformGain_le hp0 hq0 hr
  have hh : coefficient s = uniformGain (modulus p q r) (Fintype.card J) := by
    simp [coefficient, chart_volume C, chart_card C]
  refine ⟨hh.symm ▸ hu, ?_⟩
  have hpos : (partialTranspose (sideOf C a) (compress (frame C) σ)).PosSemidef := by
    rw [transpose_compress C a hp hq]
    exact ht.conjTranspose_mul_mul_same _
  have hσ := (hs.conjTranspose_mul_mul_same (frame C)).1
  have hl := marginal_ppt_lower hp0 hq0 hpq hr hqB hσ hpos
  have hx : (physical s - σ).IsHermitian :=
    (posSemidef_self_mul_conjTranspose (wave s)).1.sub hs.1
  have he : compress (frame C) (physical s - σ) =
      marginal B p q r - compress (frame C) σ := by
    rw [← reduced_eq_marginal hc, ← compressed_physical C hB]
    unfold compress
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have hnorm := compression_contracts hx (frame C) (frame_partial_isometry C)
    (by rw [he]; exact (marginal_hermitian B p q r).sub hσ)
  have hhx := norm_eq he (by rw [he]; exact (marginal_hermitian B p q r).sub hσ)
    ((marginal_hermitian B p q r).sub hσ)
  refine le_trans ?_ ((hl.trans_eq hhx.symm).trans hnorm)
  have hn : s.card - 1 = Fintype.card J + 1 := by rw [chart_card C]; omega
  rw [lower, hh, hn]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hg
    (pow_nonneg (Real.log_natCast_nonneg _) _)) (by positivity)

theorem ordered_bound (hB : 0 < B) (a : s → Bool)
    (i j : s) (hij : (i.val : ℕ) < (j.val : ℕ)) (hi : a i = true) (hj : a j = false)
    (σ : Matrix (Space B s) (Space B s) ℂ) (hs : σ.PosSemidef)
    (ht : (physicalPT a σ).PosSemidef) :
    0 < coefficient s ∧ lower s ≤
      traceNorm ((posSemidef_self_mul_conjTranspose (wave s)).1.sub hs.1) := by
  classical
  have hne : j ≠ i := fun e => by subst j; simp_all
  let j' : {k : s // k ≠ i} := ⟨j,hne⟩
  let K := {k : {k : s // k ≠ i} // k ≠ j'}
  let e : Option (Option K) ≃ s :=
    (Equiv.optionCongr (Equiv.optionSubtypeNe j')).trans (Equiv.optionSubtypeNe i)
  let r' : K → ℕ := fun k => ((e (some (some k))).val : ℕ)
  let D : Chart s (i.val : ℕ) (j.val : ℕ) r' :=
    ⟨e, by intro x; rcases x with _|(_|k) <;> rfl⟩
  exact chart_bound D hB hij a hi hj σ hs ht

theorem physical_bound (hB : 0 < B) (a : s → Bool)
    (ha : (∃ i, a i = true) ∧ (∃ j, a j = false))
    (σ : Matrix (Space B s) (Space B s) ℂ) (hs : σ.PosSemidef)
    (ht : (physicalPT a σ).PosSemidef) :
    0 < coefficient s ∧ lower s ≤
      traceNorm ((posSemidef_self_mul_conjTranspose (wave s)).1.sub hs.1) := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := ha
  rcases lt_trichotomy (i.val : ℕ) (j.val : ℕ) with h|h|h
  · exact ordered_bound hB a i j h hi hj σ hs ht
  · have eq : i = j := Subtype.ext (Subtype.ext h)
    subst j
    simp_all
  · let b := fun k => !(a k)
    have hb (z w : Space B s) : swapAt b z w = swapAt a w z := by
      funext k
      cases hk : a k <;> simp [swapAt,b,hk]
    have he : physicalPT b σ = (physicalPT a σ)ᵀ := by
      ext z w : 1
      simp only [physicalPT, of_apply, transpose_apply, hb]
    exact ordered_bound hB b j i h (by simp [b,hj]) (by simp [b,hi]) σ hs
      (he.symm ▸ ht.transpose)

end

/-! ## Distances to physical PPT and fully separable states -/

section
variable {B p q : ℕ} {J : Type} [Fintype J] {r : J → ℕ}
variable {s : Observed B} (C : Chart s p q r)

abbrev State (s : Observed B) := Matrix (Space B s) (Space B s) ℂ

abbrev LocalFamily (s : Observed B) :=
  (i : s) → Fin (primeRegisterDim (cutoffDimension B) i.val) → ℂ

def productKet (s : Observed B) (v : LocalFamily s) (z : Space B s) := ∏ i : s, v i (z i)

/-- Arbitrary physical local vectors, including directions orthogonal to the
period sectors. A nonnegative coefficient can be absorbed in one factor. -/
inductive PhysicalCone (s : Observed B) : State s → Prop
  | term (v : LocalFamily s) : PhysicalCone s (outer (productKet s v))
  | add {X Y} : PhysicalCone s X → PhysicalCone s Y → PhysicalCone s (X+Y)

def fullSep (s : Observed B) (σ : State s) := PhysicalCone s σ ∧ σ.trace = 1

def ppt (a : s → Bool) (σ : State s) :=
  σ.PosSemidef ∧ σ.trace = 1 ∧ (physicalPT a σ).PosSemidef

theorem physical_cone_ppt (a : s → Bool) {σ : State s} (h : PhysicalCone s σ) :
    σ.PosSemidef ∧ (physicalPT a σ).PosSemidef := by
  induction h with
  | term v =>
    refine ⟨posSemidef_vecMulVec_self_star _, ?_⟩
    let u : LocalFamily s := fun i => if a i then star (v i) else v i
    have e : physicalPT a (outer (productKet s v)) = outer (productKet s u) := by
      ext z w : 1
      simp only [physicalPT, of_apply, outer, vecMulVec_apply, Pi.star_apply, productKet,
        star_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      cases hi : a i <;> simp [swapAt,u,hi,mul_comm]
    rw [e]
    exact posSemidef_vecMulVec_self_star _
  | add _ _ h₁ h₂ =>
    exact ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩

theorem physical_sep_exists (s : Observed B) : ∃ σ, fullSep s σ := by
  classical
  let z : Space B s := fun i => ⟨0,primeRegisterDim_pos _ i.val⟩
  let v : LocalFamily s := fun i j => if j = z i then 1 else 0
  have he (w : Space B s) : productKet s v w = if w = z then 1 else 0 := by
    split
    · next h => subst w; simp [productKet,v]
    · next h =>
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [v,hi])
  refine ⟨_,PhysicalCone.term v,?_⟩
  simp [trace, outer, vecMulVec_apply, he]

def physicalDistances (s : Observed B) (K : State s → Prop) : Set ℝ :=
  {z | ∃ σ, K σ ∧ ∃ hd : (physical s - σ).IsHermitian, z = traceNorm hd}

/-- The fixed physical marginal of the CRT cutoff state satisfies the same
uniform lower bound across every nontrivial split of the observed primes. -/
theorem physical_prime_marginal_bound (hB : 0 < B) (s : Observed B)
    (a : s → Bool) (ha : (∃ i, a i = true) ∧ (∃ j, a j = false)) :
    (physical s).PosSemidef ∧ (physical s).trace = 1 ∧
    0 < coefficient s ∧ 0 < lower s ∧
    lower s ≤ sInf (physicalDistances s (ppt a)) ∧
    sInf (physicalDistances s (ppt a)) ≤ sInf (physicalDistances s (fullSep s)) := by
  have hρ : (physical s).PosSemidef := posSemidef_self_mul_conjTranspose _
  have sub {σ : State s} (hs : fullSep s σ) : ppt a σ :=
    ⟨(physical_cone_ppt a hs.1).1, hs.2, (physical_cone_ppt a hs.1).2⟩
  obtain ⟨σ,hs⟩ := physical_sep_exists s
  have ht := sub hs
  have hne : (physicalDistances s (fullSep s)).Nonempty :=
    ⟨_,σ,hs,hρ.1.sub ht.1.1,rfl⟩
  have inc : physicalDistances s (fullSep s) ⊆ physicalDistances s (ppt a) := by
    rintro z ⟨τ,hτ,hh⟩
    exact ⟨τ,sub hτ,hh⟩
  have hc := (physical_bound hB a ha σ ht.1 ht.2.2).1
  have hpos : 0 < lower s := by
    obtain ⟨i,_⟩ := ha.1
    have hx := (mem_cutoffDimension_primeFactors B _ hB).mp i.val.property
    have hb : (1:ℝ) < B := by exact_mod_cast hx.1.one_lt.trans_le hx.2
    exact div_pos (mul_pos hc (pow_pos (Real.log_pos hb) _)) (by positivity)
  have hl : ∀ z ∈ physicalDistances s (ppt a), lower s ≤ z := by
    rintro z ⟨τ,hτ,hd,rfl⟩
    exact (physical_bound hB a ha τ hτ.1 hτ.2.2).2
  exact ⟨hρ, physical_trace s hB, hc, hpos,
    le_csInf (hne.mono inc) hl, csInf_le_csInf ⟨_,hl⟩ hne inc⟩

#print axioms compressed_physical
#print axioms transpose_compress
#print axioms physical_prime_marginal_bound

end

/-! ## Normalized coherence of the physical marginal in the period frame -/

section
variable {B p q : ℕ} {J : Type} [Fintype J] [DecidableEq J] {r : J → ℕ}
variable {s : Observed B}

/-- Normalize the squared modulus by the two populations before taking the
square root. The theorems below restrict both labels to the occupied support. -/
def periodCoherence (C : Chart s p q r) (x y : Labels B J) : ℝ :=
  let A := compress (frame C) (physical s)
  Real.sqrt (Complex.normSq (A x y) / ((A x x).re * (A y y).re))

theorem residual_mass_pos (Q : ℕ) {m : ℕ} (hm : 0 < m) (hmB : m ≤ B) :
    0 < mass Q (B / m) :=
  lt_of_lt_of_le zero_lt_one (mass_lower Q (Nat.div_pos hmB hm))

theorem period_population_pos (C : Chart s p q r) (hB : 0 < B)
    (x : Labels B J) (hx : period p q r x ≤ B) :
    0 < ((compress (frame C) (physical s)) x x).re := by
  rw [compressed_physical C hB, reduced_eq_marginal C.distinct]
  simp only [marginal, Matrix.of_apply, Complex.ofReal_re, diag_entry]
  have hm := period_pos C.distinct x
  exact div_pos (mul_pos (by exact_mod_cast Nat.totient_pos.mpr hm)
    (residual_mass_pos _ hm hx)) (lt_of_lt_of_le zero_lt_one (mass_lower 1 hB))

private theorem entry_ratio {Q m n : ℕ} (hB : 0 < B) (hm : 0 < m)
    (hmn : m ≤ n) (hnB : n ≤ B) :
    entry B Q m n ^ 2 / (entry B Q m m * entry B Q n n) =
      mass Q (B / n) / mass Q (B / m) := by
  have hn := lt_of_lt_of_le hm hmn
  have ha : 0 < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have hb : 0 < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have hd : 0 < mass 1 B := lt_of_lt_of_le zero_lt_one (mass_lower 1 hB)
  have hu := residual_mass_pos Q hm (hmn.trans hnB)
  have hv := residual_mass_pos Q hn hnB
  rw [diag_entry, diag_entry]
  unfold entry
  rw [max_eq_right hmn, div_pow, mul_pow, Real.sq_sqrt (mul_pos ha hb).le]
  field_simp <;> ring

/-- The residual weight ratio follows from the actual physical partial trace. -/
theorem periodCoherence_eq (C : Chart s p q r) (hB : 0 < B)
    (x y : Labels B J) (hxy : period p q r x ≤ period p q r y)
    (hy : period p q r y ≤ B) :
    periodCoherence C x y =
      Real.sqrt (mass (modulus p q r) (B / period p q r y) /
        mass (modulus p q r) (B / period p q r x)) := by
  unfold periodCoherence
  rw [compressed_physical C hB, reduced_eq_marginal C.distinct]
  simp only [marginal, Matrix.of_apply, Complex.normSq_apply, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  simpa only [pow_two] using congrArg Real.sqrt
    (entry_ratio (Q := modulus p q r) hB (period_pos C.distinct x) hxy hy)

/-- Ordered composition is exact at finite cutoff, including repeated labels. -/
theorem periodCoherence_mul (C : Chart s p q r) (hB : 0 < B)
    (x y z : Labels B J) (hxy : period p q r x ≤ period p q r y)
    (hyz : period p q r y ≤ period p q r z) (hz : period p q r z ≤ B) :
    periodCoherence C x y * periodCoherence C y z = periodCoherence C x z := by
  have hu := residual_mass_pos (modulus p q r) (period_pos C.distinct x)
    (hxy.trans (hyz.trans hz))
  have hv := residual_mass_pos (modulus p q r) (period_pos C.distinct y) (hyz.trans hz)
  rw [periodCoherence_eq C hB x y hxy (hyz.trans hz),
    periodCoherence_eq C hB y z hyz hz, periodCoherence_eq C hB x z (hxy.trans hyz) hz,
    ← Real.sqrt_mul (div_pos hv hu).le]
  congr 1
  field_simp <;> ring

#print axioms period_population_pos
#print axioms periodCoherence_eq
#print axioms periodCoherence_mul

/-! ## Indistinguishability at finite cutoff -/

private theorem mass_sum_residues (Q a : ℕ) :
    mass Q a = ∑ u ∈ residues a Q, (u.totient : ℝ) := by
  simp only [residues, Finset.sum_filter, mass]

private theorem residues_mono (Q : ℕ) {a b : ℕ} (hab : a ≤ b) :
    residues a Q ⊆ residues b Q := by
  intro u hu
  obtain ⟨hi, hc⟩ := Finset.mem_filter.mp hu
  obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl, hr.trans hab⟩, hc⟩

/-- All residual weights are strictly positive. Equal total weight of two
nested supports therefore forces equality of the actual supports. -/
theorem mass_eq_iff_residues_eq (Q a b : ℕ) :
    mass Q a = mass Q b ↔ residues a Q = residues b Q := by
  rw [mass_sum_residues, mass_sum_residues]
  have aux : ∀ i j : ℕ, i ≤ j →
      (∑ u ∈ residues i Q, (u.totient : ℝ)) =
        (∑ u ∈ residues j Q, (u.totient : ℝ)) →
      residues i Q = residues j Q := by
    intro i j hij he
    have hs := residues_mono Q hij
    apply Finset.ext
    intro u
    refine ⟨fun hu => hs hu, ?_⟩
    intro hu
    by_contra hn
    have hp : 0 < u := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
    have ht : 0 < (u.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp
    have hsub : insert u (residues i Q) ⊆ residues j Q :=
      Finset.insert_subset_iff.mpr ⟨hu, hs⟩
    have hle : (∑ v ∈ insert u (residues i Q), (v.totient : ℝ)) ≤
        ∑ v ∈ residues j Q, (v.totient : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    rw [Finset.sum_insert hn, he] at hle
    exact (lt_add_of_pos_left _ ht).not_ge hle
  constructor
  · intro he
    rcases le_total a b with h | h
    · exact aux a b h he
    · exact (aux b a h he.symm).symm
  · intro he
    rw [he]

theorem periodCoherence_symm (C : Chart s p q r) (hB : 0 < B)
    (x y : Labels B J) : periodCoherence C x y = periodCoherence C y x := by
  unfold periodCoherence
  rw [compressed_physical C hB, reduced_eq_marginal C.distinct]
  simp only [marginal, Matrix.of_apply, entry, max_comm, mul_comm]

private theorem ordered_coherence_one (C : Chart s p q r) (hB : 0 < B)
    (x y : Labels B J) (hxy : period p q r x ≤ period p q r y)
    (hy : period p q r y ≤ B) :
    periodCoherence C x y = 1 ↔
      residues (B / period p q r x) (modulus p q r) =
      residues (B / period p q r y) (modulus p q r) := by
  have hu := residual_mass_pos (modulus p q r) (period_pos C.distinct x) (hxy.trans hy)
  have hv := residual_mass_pos (modulus p q r) (period_pos C.distinct y) hy
  rw [periodCoherence_eq C hB x y hxy hy, ← mass_eq_iff_residues_eq]
  constructor
  · intro he
    have ht := Real.sq_sqrt (div_pos hv hu).le
    rw [he, one_pow] at ht
    exact ((div_eq_one_iff_eq hu.ne').mp ht.symm).symm
  · intro he
    rw [← he, div_self hu.ne', Real.sqrt_one]

/-- The classes to identify before recovering the path can be read from
the measured coherences alone, without a prior order on the labels. -/
theorem periodCoherence_one_iff (C : Chart s p q r) (hB : 0 < B)
    (x y : Labels B J) (hx : period p q r x ≤ B) (hy : period p q r y ≤ B) :
    periodCoherence C x y = 1 ↔
      residues (B / period p q r x) (modulus p q r) =
      residues (B / period p q r y) (modulus p q r) := by
  rcases le_total (period p q r x) (period p q r y) with h | h
  · exact ordered_coherence_one C hB x y h hy
  · rw [periodCoherence_symm C hB x y, ordered_coherence_one C hB y x h hx]
    exact eq_comm

#print axioms mass_eq_iff_residues_eq
#print axioms periodCoherence_symm
#print axioms periodCoherence_one_iff

/-! ## Recovering neighbors from coherence without choosing a length scale -/

private theorem ordered_coherence_pos (C : Chart s p q r) (hB : 0 < B)
    (x y : Labels B J) (hxy : period p q r x ≤ period p q r y)
    (hy : period p q r y ≤ B) : 0 < periodCoherence C x y := by
  rw [periodCoherence_eq C hB x y hxy hy]
  exact Real.sqrt_pos.2 (div_pos
    (residual_mass_pos _ (period_pos C.distinct y) hy)
    (residual_mass_pos _ (period_pos C.distinct x) (hxy.trans hy)))

/-- Two possible middle points force a repeated coherence class. -/
private theorem repeated_class {a b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (h : a * b = c) (k : a * c = b) : a = 1 := by
  apply mul_right_cancel₀ (add_pos hb hc).ne'
  rw [mul_add, h, k, one_mul, add_comm c b]

/-- Orient just the two endpoints for the proof. A third occupied label
outside both endpoint classes factors their coherence exactly when it lies
strictly between their periods. The test itself uses only three entries. -/
theorem periodCoherence_between_iff (C : Chart s p q r) (hB : 0 < B)
    (x y z : Labels B J) (hxz : period p q r x ≤ period p q r z)
    (hy : period p q r y ≤ B) (hz : period p q r z ≤ B)
    (hxy : periodCoherence C x y ≠ 1) (hyz : periodCoherence C y z ≠ 1) :
    periodCoherence C x y * periodCoherence C y z = periodCoherence C x z ↔
      period p q r x < period p q r y ∧ period p q r y < period p q r z := by
  constructor
  · intro he
    have hp := ordered_coherence_pos C hB x z hxz hz
    constructor
    · by_contra! h
      have hk := periodCoherence_mul C hB y x z h hxz hz
      rw [periodCoherence_symm C hB y x] at hk
      exact hxy (repeated_class (ordered_coherence_pos C hB y z (h.trans hxz) hz) hp he hk)
    · by_contra! h
      have hk := periodCoherence_mul C hB x z y hxz h hy
      rw [periodCoherence_symm C hB z y, mul_comm] at hk
      rw [mul_comm] at he
      exact hyz (repeated_class (ordered_coherence_pos C hB x y (hxz.trans h) hy) hp he hk)
  · rintro ⟨hl, hr⟩
    exact periodCoherence_mul C hB x y z hl.le hr.le hz

/-- On a supplied set of occupied labels, this predicate needs only K.
Ignore all representatives of either endpoint class in the search. -/
def coherenceNeighbors {ι : Type} (K : ι → ι → ℝ) (active : ι → Prop) (x z : ι) : Prop :=
  K x z ≠ 1 ∧ ∀ y, active y → K x y ≠ 1 → K y z ≠ 1 → K x y * K y z ≠ K x z

/-- Coherence alone detects consecutive distinct classes. The right side
uses arithmetic data only, including the actual residual supports. -/
theorem coherenceNeighbors_iff (C : Chart s p q r) (hB : 0 < B)
    (x z : Labels B J) (hxz : period p q r x ≤ period p q r z)
    (hz : period p q r z ≤ B) :
    let U := fun t : Labels B J => residues (B / period p q r t) (modulus p q r)
    coherenceNeighbors (periodCoherence C) (fun t => period p q r t ≤ B) x z ↔
      U x ≠ U z ∧ ∀ y, period p q r x < period p q r y →
        period p q r y < period p q r z → U x = U y ∨ U y = U z := by
  dsimp only [coherenceNeighbors]
  have hx := hxz.trans hz
  have hclass := periodCoherence_one_iff C hB x z hx hz
  constructor
  · rintro ⟨hne, hn⟩
    refine ⟨fun he => hne (hclass.mpr he), ?_⟩
    intro y hl hr
    have hy := hr.le.trans hz
    by_cases h : periodCoherence C x y = 1
    · exact Or.inl ((periodCoherence_one_iff C hB x y hx hy).mp h)
    · right
      apply (periodCoherence_one_iff C hB y z hy hz).mp
      by_contra k
      exact hn y hy h k (periodCoherence_mul C hB x y z hl.le hr.le hz)
  · rintro ⟨hne, hn⟩
    refine ⟨fun he => hne (hclass.mp he), ?_⟩
    intro y hy hxy hyz he
    obtain ⟨hl, hr⟩ := (periodCoherence_between_iff C hB x y z hxz hy hz hxy hyz).mp he
    rcases hn y hl hr with h | h
    · exact hxy ((periodCoherence_one_iff C hB x y hx hy).mpr h)
    · exact hyz ((periodCoherence_one_iff C hB y z hy hz).mpr h)

#print axioms periodCoherence_between_iff
#print axioms coherenceNeighbors_iff

/-! ## Recovering the entire order on representatives -/

/-- No pair of other points has e as a middle point. -/
def coherenceEndpoint {ι : Type} (K : ι → ι → ℝ) (A : ι → Prop) (e : ι) : Prop :=
  ∀ x y, A x → A y → x ≠ e → y ≠ e → K x e * K e y ≠ K x y

/-- Compare two points from a chosen endpoint using only the kernel. -/
def coherenceBefore {ι : Type} (K : ι → ι → ℝ) (e x y : ι) : Prop :=
  x ≠ y ∧ K e x * K x y = K e y

variable (C : Chart s p q r) (hB : 0 < B)
variable (A : Labels B J → Prop)
variable (fit : ∀ x, A x → period p q r x ≤ B)
variable (sep : ∀ x y, A x → A y → x ≠ y → periodCoherence C x y ≠ 1)

include hB fit sep in
/-- On any selection of distinct occupied classes, the kernel identifies
exactly the two extreme periods (one point for a singleton). -/
theorem coherenceEndpoint_iff (e : Labels B J) (he : A e) :
    coherenceEndpoint (periodCoherence C) A e ↔
      (∀ x, A x → period p q r e ≤ period p q r x) ∨
      (∀ x, A x → period p q r x ≤ period p q r e) := by
  constructor
  · intro hend
    by_cases h : ∀ x, A x → period p q r e ≤ period p q r x
    · exact Or.inl h
    right
    intro y hy
    by_contra! hey
    apply h
    intro x hx
    by_contra! hxe
    have nx : x ≠ e := fun h' => hxe.ne (congrArg (period p q r) h')
    have ny : y ≠ e := fun h' => hey.ne (congrArg (period p q r) h'.symm)
    exact hend x y hx hy nx ny (periodCoherence_mul C hB x e y hxe.le hey.le (fit y hy))
  · intro hext
    have aux : ∀ x y, A x → A y → x ≠ e → y ≠ e →
        period p q r x ≤ period p q r y →
        periodCoherence C x e * periodCoherence C e y ≠ periodCoherence C x y := by
      intro x y hx hy nx ny hxy hprod
      obtain ⟨hl, hr⟩ := (periodCoherence_between_iff C hB x e y hxy (fit e he)
        (fit y hy) (sep x e hx he nx) (sep e y he hy (Ne.symm ny))).mp hprod
      rcases hext with h | h
      · exact (not_lt_of_ge (h x hx)) hl
      · exact (not_lt_of_ge (h y hy)) hr
    intro x y hx hy nx ny hprod
    rcases le_total (period p q r x) (period p q r y) with h | h
    · exact aux x y hx hy nx ny h hprod
    · apply aux y x hy hx ny nx h
      rw [periodCoherence_symm C hB y e, periodCoherence_symm C hB e x,
        periodCoherence_symm C hB y x, mul_comm]
      exact hprod

include hB fit sep in
/-- One orientation works simultaneously for every pair. No numerical
periods enter the endpoint or comparison tests. -/
theorem coherence_order_up_to_reversal (e : Labels B J) (he : A e)
    (hend : coherenceEndpoint (periodCoherence C) A e) :
    (∀ x y, A x → A y → (coherenceBefore (periodCoherence C) e x y ↔
      period p q r x < period p q r y)) ∨
    (∀ x y, A x → A y → (coherenceBefore (periodCoherence C) e x y ↔
      period p q r y < period p q r x)) := by
  have incompatible : ∀ x y, A x → A y →
      coherenceBefore (periodCoherence C) e x y →
      periodCoherence C e y * periodCoherence C y x = periodCoherence C e x → False := by
    rintro x y hx hy ⟨hne, h₁⟩ h₂
    have hp : ∀ t, A t → 0 < periodCoherence C e t := by
      intro t ht
      rcases le_total (period p q r e) (period p q r t) with h | h
      · exact ordered_coherence_pos C hB e t h (fit t ht)
      · rw [periodCoherence_symm C hB e t]
        exact ordered_coherence_pos C hB t e h (fit e he)
    rw [mul_comm] at h₁
    rw [periodCoherence_symm C hB y x, mul_comm] at h₂
    exact sep x y hx hy hne (repeated_class (hp x hx) (hp y hy) h₁ h₂)
  rcases (coherenceEndpoint_iff C hB A fit sep e he).mp hend with h | h
  · left
    intro x y hx hy
    constructor
    · intro hb
      by_contra! hyx
      exact incompatible x y hx hy hb (periodCoherence_mul C hB e y x (h y hy) hyx (fit x hx))
    · intro hxy
      exact ⟨fun h' => hxy.ne (congrArg (period p q r) h'),
        periodCoherence_mul C hB e x y (h x hx) hxy.le (fit y hy)⟩
  · right
    have rev : ∀ x y, A x → period p q r y ≤ period p q r x →
        periodCoherence C e x * periodCoherence C x y = periodCoherence C e y := by
      intro x y hx hyx
      rw [periodCoherence_symm C hB e x, periodCoherence_symm C hB x y,
        periodCoherence_symm C hB e y, mul_comm]
      exact periodCoherence_mul C hB y x e hyx (h x hx) (fit e he)
    intro x y hx hy
    constructor
    · intro hb
      by_contra! hxy
      exact incompatible x y hx hy hb (rev y x hy hxy)
    · intro hyx
      exact ⟨fun h' => hyx.ne (congrArg (period p q r) h'.symm), rev x y hx hyx.le⟩

#print axioms coherenceEndpoint_iff
#print axioms coherence_order_up_to_reversal

/-! ## Removing the representative and endpoint assumptions -/

/-- A selection described entirely by the occupied labels and the kernel. -/
def coherenceSelection {ι : Type} (K : ι → ι → ℝ) (active A : ι → Prop) : Prop :=
  (∀ x, A x → active x) ∧
  (∀ x y, A x → A y → x ≠ y → K x y ≠ 1) ∧
  (∀ x, active x → ∃ y, A y ∧ K x y = 1)

include hB in
theorem occupied_period_exists : ∃ x : Labels B J, period p q r x ≤ B := by
  let z : Fin (2*B+2) := ⟨0, by omega⟩
  refine ⟨(z, z, fun _ => z), ?_⟩
  simpa [period, z] using (show 1 ≤ B from hB)

include hB in
/-- Select once per unit-coherence neighborhood. Equal neighborhoods are
given the same representative, independently of any choice of orientation. -/
theorem coherenceSelection_exists :
    ∃ R, coherenceSelection (periodCoherence C) (fun x => period p q r x ≤ B) R := by
  classical
  let I := Labels B J
  let active : I → Prop := fun x => period p q r x ≤ B
  let K := periodCoherence C
  let fiber : I → Set I := fun x => {y | active y ∧ K x y = 1}
  obtain ⟨z, _⟩ := occupied_period_exists (p := p) (q := q) (r := r) hB
  let pick : Set I → I := fun S => if h : S.Nonempty then Classical.choose h else z
  have same (x y : I) (hx : active x) (hy : active y) (hk : K x y = 1) :
      fiber x = fiber y := by
    have hu := (periodCoherence_one_iff C hB x y hx hy).mp hk
    apply Set.ext
    intro t
    change (active t ∧ periodCoherence C x t = 1) ↔
      (active t ∧ periodCoherence C y t = 1)
    by_cases ht : active t
    · rw [periodCoherence_one_iff C hB x t hx ht, periodCoherence_one_iff C hB y t hy ht, hu]
    · simp [ht]
  let R : I → Prop := fun x => active x ∧ pick (fiber x) = x
  refine ⟨R, fun _ hx => hx.1, ?_, ?_⟩
  · intro x y hx hy hne hk
    exact hne (hx.2.symm.trans ((congrArg pick (same x y hx.1 hy.1 hk)).trans hy.2))
  · intro x hx
    have hn : (fiber x).Nonempty :=
      ⟨x, hx, (periodCoherence_one_iff C hB x x hx hx).mpr rfl⟩
    have hp : pick (fiber x) ∈ fiber x := by
      unfold pick
      rw [dif_pos hn]
      exact Classical.choose_spec hn
    obtain ⟨hy, hk⟩ := (show active (pick (fiber x)) ∧ K x (pick (fiber x)) = 1 from hp)
    exact ⟨pick (fiber x), ⟨hy, congrArg pick (same x _ hx hy hk).symm⟩, hk⟩

include hB in
/-- Every complete selection has an endpoint, and every detected endpoint
recovers one consistent orientation on the entire selection. -/
theorem coherence_reconstruction
    (hs : coherenceSelection (periodCoherence C) (fun x => period p q r x ≤ B) A) :
    (∃ e, A e ∧ coherenceEndpoint (periodCoherence C) A e) ∧
    ∀ e, A e → coherenceEndpoint (periodCoherence C) A e →
      (∀ x y, A x → A y → (coherenceBefore (periodCoherence C) e x y ↔
        period p q r x < period p q r y)) ∨
      (∀ x y, A x → A y → (coherenceBefore (periodCoherence C) e x y ↔
        period p q r y < period p q r x)) := by
  classical
  obtain ⟨hf, hd, hc⟩ := hs
  constructor
  · obtain ⟨z, hz⟩ := occupied_period_exists (p := p) (q := q) (r := r) hB
    obtain ⟨y, hy, _⟩ := hc z hz
    let S := Finset.univ.filter A
    have hn : S.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
    obtain ⟨e, he, hm⟩ := Finset.exists_min_image S (period p q r) hn
    have ha : A e := (Finset.mem_filter.mp he).2
    refine ⟨e, ha, (coherenceEndpoint_iff C hB A hf hd e ha).mpr (Or.inl ?_)⟩
    intro x hx
    exact hm x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  · intro e he hend
    exact coherence_order_up_to_reversal C hB A hf hd e he hend

#print axioms coherenceSelection_exists
#print axioms coherence_reconstruction

end

/-! ## Rigidity of an additive length scale -/

/-- Positivity on the half-line supplies monotonicity. No regularity is
needed once additivity is available on the whole half-line. -/
private theorem nonneg_additive_ray (g : ℝ → ℝ)
    (hn : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x)
    (ha : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → g (x + y) = g x + g y)
    (x : ℝ) (hx : 0 ≤ x) : g x = x * g 1 := by
  have hz : g 0 = 0 := by
    have h := ha 0 0 le_rfl le_rfl
    rw [add_zero] at h
    linarith
  have mono {a b : ℝ} (h : 0 ≤ a) (hab : a ≤ b) : g a ≤ g b := by
    have he := ha a (b-a) h (sub_nonneg.mpr hab)
    rw [show a + (b-a) = b by ring] at he
    linarith [hn (b-a) (sub_nonneg.mpr hab)]
  have scale (u : ℝ) (hu : 0 ≤ u) (n : ℕ) : g (n * u) = n * g u := by
    induction n with
    | zero => simp [hz]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ha _ _ (by positivity) hu, ih]
      ring
  have hnat (n : ℕ) : g n = n * g 1 := by simpa using scale 1 zero_le_one n
  have hc := hn 1 zero_le_one
  have bound (n : ℕ) : (n : ℝ) * |g x - x * g 1| ≤ g 1 := by
    let m := ⌊(n : ℝ) * x⌋₊
    have hl : (m : ℝ) ≤ n * x := Nat.floor_le (by positivity)
    have hu : (n : ℝ) * x ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have h₁ := mono (by positivity) hl
    have h₂ := mono (by positivity) hu
    rw [hnat m, scale x hx] at h₁
    rw [scale x hx, ha _ _ (by positivity) zero_le_one, hnat m] at h₂
    have h₃ := mul_le_mul_of_nonneg_right hl hc
    have h₄ := mul_le_mul_of_nonneg_right hu hc
    rw [← abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), ← abs_mul]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  by_contra h
  have hp := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨n, hn'⟩ := exists_nat_gt (g 1 / |g x - x * g 1|)
  exact (not_lt_of_ge (bound n)) ((div_lt_iff₀ hp).mp hn')

/-- Universal version. Extending a law tested only on arithmetic chains
to all positive factors at most one is a separate density problem. -/
theorem coherence_length_rigidity (f : ℝ → ℝ)
    (hn : ∀ u : ℝ, 0 < u → u ≤ 1 → 0 ≤ f u)
    (ha : ∀ u v : ℝ, 0 < u → u ≤ 1 → 0 < v → v ≤ 1 →
      f (u * v) = f u + f v)
    (hne : ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ f u ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : ℝ, 0 < u → u ≤ 1 → f u = -c * Real.log u := by
  let g : ℝ → ℝ := fun t => f (Real.exp (-t))
  have small (t : ℝ) (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have gn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t :=
    fun t ht => hn _ (Real.exp_pos _) (small t ht)
  have ga : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → g (t+s) = g t + g s := by
    intro t s ht hs
    unfold g
    rw [show -(t+s) = -t + -s by ring, Real.exp_add]
    exact ha _ _ (Real.exp_pos _) (small t ht) (Real.exp_pos _) (small s hs)
  have form (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) : f u = -(g 1) * Real.log u := by
    have he := nonneg_additive_ray g gn ga (-Real.log u)
      (neg_nonneg.mpr (Real.log_nonpos hu.le hu1))
    change f (Real.exp (- -Real.log u)) = -Real.log u * g 1 at he
    rw [neg_neg, Real.exp_log hu] at he
    rw [he]
    ring
  refine ⟨g 1, ?_, form⟩
  obtain ⟨u, hu, hu1, hne'⟩ := hne
  apply lt_of_le_of_ne (gn 1 zero_le_one)
  intro he
  apply hne'
  rw [form u hu hu1, ← he, neg_zero, zero_mul]

#print axioms coherence_length_rigidity

/-! ## Exact finite-cutoff geometry in the physical period frame -/

section
variable {B p q : ℕ} {J : Type} [Fintype J] [DecidableEq J] {r : J → ℕ}
variable {s : Observed B}

/-- Center the logarithmic weight coordinate at period one. -/
def radialCoordinate (B Q m : ℕ) : ℝ :=
  (Real.log (mass Q B) - Real.log (mass Q (B / m))) / 2

private theorem residual_mass_antitone (Q : ℕ) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    mass Q (B / n) ≤ mass Q (B / m) := by
  rw [mass_sum_residues, mass_sum_residues]
  have hdiv : B / n ≤ B / m := (Nat.le_div_iff_mul_le hm).mpr
    ((Nat.mul_le_mul_left (B / n) hmn).trans (Nat.div_mul_le_self B n))
  exact Finset.sum_le_sum_of_subset_of_nonneg (residues_mono Q hdiv)
    (by intros; positivity)

private theorem ordered_radial_distance (C : Chart s p q r) (hB : 0 < B)
    (x y : Labels B J) (hxy : period p q r x ≤ period p q r y)
    (hy : period p q r y ≤ B) :
    -Real.log (periodCoherence C x y) =
      |radialCoordinate B (modulus p q r) (period p q r x) -
       radialCoordinate B (modulus p q r) (period p q r y)| := by
  have hu := residual_mass_pos (modulus p q r) (period_pos C.distinct x) (hxy.trans hy)
  have hv := residual_mass_pos (modulus p q r) (period_pos C.distinct y) hy
  have hle := Real.log_le_log hv
    (residual_mass_antitone (B := B) (modulus p q r) (period_pos C.distinct x) hxy)
  rw [periodCoherence_eq C hB x y hxy hy, Real.log_sqrt (div_pos hv hu).le,
    Real.log_div hv.ne' hu.ne']
  unfold radialCoordinate
  rw [abs_of_nonpos]
  · ring
  · linarith

/-- On occupied labels the distance is an absolute coordinate difference,
including the case of two distinct labels with identical residual supports. -/
theorem periodCoherence_distance (C : Chart s p q r) (hB : 0 < B)
    (x y : Labels B J) (hx : period p q r x ≤ B) (hy : period p q r y ≤ B) :
    -Real.log (periodCoherence C x y) =
      |radialCoordinate B (modulus p q r) (period p q r x) -
       radialCoordinate B (modulus p q r) (period p q r y)| := by
  rcases le_total (period p q r x) (period p q r y) with h | h
  · exact ordered_radial_distance C hB x y h hy
  · rw [periodCoherence_symm C hB x y, ordered_radial_distance C hB y x h hx, abs_sub_comm]

theorem periodCoherence_range (C : Chart s p q r) (hB : 0 < B)
    (x y : Labels B J) (hx : period p q r x ≤ B) (hy : period p q r y ≤ B) :
    0 < periodCoherence C x y ∧ periodCoherence C x y ≤ 1 := by
  have hp : 0 < periodCoherence C x y := by
    rcases le_total (period p q r x) (period p q r y) with h | h
    · exact ordered_coherence_pos C hB x y h hy
    · rw [periodCoherence_symm C hB x y]
      exact ordered_coherence_pos C hB y x h hx
  refine ⟨hp, ?_⟩
  have hl : 0 ≤ -Real.log (periodCoherence C x y) := by
    rw [periodCoherence_distance C hB x y hx hy]
    exact abs_nonneg _
  by_contra! h
  exact (not_lt_of_ge (neg_nonneg.mp hl)) (Real.log_pos h)

/-- The unit of length works across all cutoffs, charts and pairs.
Here the additivity hypothesis still ranges over all factors. -/
theorem universal_length_on_periods (f : ℝ → ℝ)
    (hn : ∀ u : ℝ, 0 < u → u ≤ 1 → 0 ≤ f u)
    (ha : ∀ u v : ℝ, 0 < u → u ≤ 1 → 0 < v → v ≤ 1 →
      f (u * v) = f u + f v)
    (hne : ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ f u ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ {D a b : ℕ} {I : Type} [Fintype I] [DecidableEq I]
      {w : I → ℕ} {t : Observed D} (C : Chart t a b w), 0 < D →
      ∀ x y : Labels D I, period a b w x ≤ D → period a b w y ≤ D →
      f (periodCoherence C x y) = c *
        |radialCoordinate D (modulus a b w) (period a b w x) -
         radialCoordinate D (modulus a b w) (period a b w y)| := by
  obtain ⟨c, hc, hform⟩ := coherence_length_rigidity f hn ha hne
  refine ⟨c, hc, ?_⟩
  intro D a b I instF instD w t C hD x y hx hy
  obtain ⟨hp, hu⟩ := periodCoherence_range C hD x y hx hy
  rw [hform _ hp hu, ← periodCoherence_distance C hD x y hx hy]
  ring

#print axioms periodCoherence_distance
#print axioms periodCoherence_range
#print axioms universal_length_on_periods
end

/-! ## Fixed periods as the cutoff grows -/

section
open Filter
open scoped Topology
open TruncatedSieveFlux.ArithmeticQuantum

/-- Cancel the common density only after checking that it is positive. -/
theorem residual_mass_ratio_tendsto (Q m n : ℕ) (hQ : 0 < Q)
    (hm : 0 < m) (hn : 0 < n) :
    Tendsto (fun B : ℕ => mass Q (B / n) / mass Q (B / m))
      atTop (𝓝 (((m : ℝ) / n)^2)) := by
  let c : ℝ := ∏ p ∈ Q.primeFactors, ((p : ℝ) / ((p : ℝ) + 1))
  have hc : 0 < c := by
    apply Finset.prod_pos
    intro p hp
    have hp0 : 0 < p := (Nat.mem_primeFactors.mp hp).1.pos
    positivity
  have normLimit (a : ℕ) (ha : 0 < a) :
      Tendsto (fun B : ℕ => mass Q (B / a) / mass 1 B)
        atTop (𝓝 (c / (a : ℝ)^2)) := by
    have h := restrictedTotientSum_ratio_tendsto Q a hQ ha
    rw [restrictedTotientRatioLimit_eq_prime_product Q a hQ] at h
    simpa only [mass, restrictedTotientSum, c] using h
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := (normLimit n hn).div (normLimit m hm)
    (show c / (m : ℝ)^2 ≠ 0 by positivity)
  have he : c / (n : ℝ)^2 / (c / (m : ℝ)^2) = ((m : ℝ) / n)^2 := by
    field_simp <;> ring
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop m] with B hB
  have hd : 0 < mass 1 B := lt_of_lt_of_le zero_lt_one (mass_lower 1 (hm.trans_le hB))
  have hd' := residual_mass_pos Q hm hB
  change mass Q (B / n) / mass 1 B / (mass Q (B / m) / mass 1 B) =
    mass Q (B / n) / mass Q (B / m)
  field_simp <;> ring

/-- The arithmetic expression is total even before the periods fit.
Only its eventual values enter the physical limit. -/
theorem residual_coherence_tendsto (Q m n : ℕ) (hQ : 0 < Q)
    (hm : 0 < m) (hn : 0 < n) :
    Tendsto (fun B : ℕ => Real.sqrt (mass Q (B / n) / mass Q (B / m)))
      atTop (𝓝 ((m : ℝ) / n)) := by
  have h := (residual_mass_ratio_tendsto Q m n hQ hm hn).sqrt
  rw [Real.sqrt_sq (show 0 ≤ (m : ℝ) / n by positivity)] at h
  exact h

/-- A fixed pair may be represented in different physical spaces as B grows.
No global choice of a chart at small cutoffs is required. -/
theorem physical_coherence_distance_tendsto {J : Type} [Fintype J] [DecidableEq J]
    (p q : ℕ) (r : J → ℕ) (m n : ℕ) (hQ : 0 < modulus p q r)
    (hm : 0 < m) (hmn : m ≤ n) (K : ℕ → ℝ)
    (hK : ∀ᶠ B in atTop, ∃ (s : Observed B) (C : Chart s p q r)
      (x y : Labels B J), period p q r x = m ∧ period p q r y = n ∧
        K B = periodCoherence C x y) :
    Tendsto K atTop (𝓝 ((m : ℝ) / n)) ∧
    Tendsto (fun B => -Real.log (K B)) atTop
      (𝓝 (Real.log (n : ℝ) - Real.log (m : ℝ))) := by
  have hn := hm.trans_le hmn
  have hk : Tendsto K atTop (𝓝 ((m : ℝ) / n)) := by
    apply (residual_coherence_tendsto _ m n hQ hm hn).congr'
    filter_upwards [hK, eventually_ge_atTop n] with B h hB
    obtain ⟨s, C, x, y, hx, hy, he⟩ := h
    have hxy : period p q r x ≤ period p q r y := by rw [hx, hy]; exact hmn
    have hyB : period p q r y ≤ B := hy.le.trans hB
    rw [he, periodCoherence_eq C (hn.trans_le hB) x y hxy hyB, hx, hy]
  refine ⟨hk, ?_⟩
  have hl := (hk.log (show (m : ℝ) / n ≠ 0 by positivity)).neg
  rw [Real.log_div (by positivity : (m : ℝ) ≠ 0) (by positivity : (n : ℝ) ≠ 0),
    neg_sub] at hl
  exact hl

#print axioms residual_mass_ratio_tendsto
#print axioms residual_coherence_tendsto
#print axioms physical_coherence_distance_tendsto
end

/-! ## From additivity on physical chains to additivity on limiting ratios -/

section
open Filter
open scoped Topology

/-- Continuity is needed only on the physical interval, including its
right endpoint. The sequences may be arbitrary at finitely many indices. -/
theorem coherence_additive_limit (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Ioc 0 1))
    (U V : ℕ → ℝ) (u v : ℝ)
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) (hv : v ∈ Set.Ioc (0 : ℝ) 1)
    (tu : Tendsto U atTop (𝓝 u)) (tv : Tendsto V atTop (𝓝 v))
    (he : ∀ᶠ i in atTop, U i ∈ Set.Ioc (0 : ℝ) 1 ∧ V i ∈ Set.Ioc (0 : ℝ) 1 ∧
      f (U i * V i) = f (U i) + f (V i)) :
    f (u * v) = f u + f v := by
  have prod {a b : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hb : b ∈ Set.Ioc (0 : ℝ) 1) :
      a * b ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨mul_pos ha.1 hb.1, (mul_le_of_le_one_right ha.1.le hb.2).trans ha.2⟩
  have pass (W : ℕ → ℝ) (w : ℝ) (hw : w ∈ Set.Ioc (0 : ℝ) 1)
      (tw : Tendsto W atTop (𝓝 w)) (ew : ∀ᶠ i in atTop, W i ∈ Set.Ioc (0 : ℝ) 1) :
      Tendsto (fun i => f (W i)) atTop (𝓝 (f w)) := by
    have ht : Tendsto W atTop (𝓝[Set.Ioc (0 : ℝ) 1] w) :=
      tendsto_nhdsWithin_iff.mpr ⟨tw, ew⟩
    exact (hf w hw).tendsto.comp ht
  have h₁ := pass U u hu tu (he.mono fun _ h => h.1)
  have h₂ := pass V v hv tv (he.mono fun _ h => h.2.1)
  have h₃ := pass (fun i => U i * V i) (u*v) (prod hu hv) (tu.mul tv)
    (he.mono fun _ h => prod h.1 h.2.1)
  have hs : Tendsto (fun i => f (U i * V i)) atTop (𝓝 (f u + f v)) := by
    apply (h₁.add h₂).congr'
    filter_upwards [he] with i hi
    exact hi.2.2.symm
  exact tendsto_nhds_unique h₃ hs

/-- The arithmetic hypothesis tests only actual ordered triples. -/
def additiveOnPhysicalChains {J : Type} [Fintype J] [DecidableEq J]
    (p q : ℕ) (r : J → ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ (B : ℕ) (_ : 0 < B) (s : Observed B) (C : Chart s p q r)
    (x y z : Labels B J), period p q r x ≤ period p q r y →
    period p q r y ≤ period p q r z → period p q r z ≤ B →
    f (periodCoherence C x z) = f (periodCoherence C x y) + f (periodCoherence C y z)

theorem physical_chain_ratio_additivity {J : Type} [Fintype J] [DecidableEq J]
    (p q : ℕ) (r : J → ℕ) (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Ioc 0 1))
    (ha : additiveOnPhysicalChains p q r f) (hQ : 0 < modulus p q r)
    (m n k : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hnk : n ≤ k)
    (hrep : ∀ᶠ B in atTop, ∃ (s : Observed B) (_ : Chart s p q r)
        (x y z : Labels B J), period p q r x = m ∧ period p q r y = n ∧
        period p q r z = k) :
    f (((m : ℝ) / n) * ((n : ℝ) / k)) = f ((m : ℝ) / n) + f ((n : ℝ) / k) := by
  have hn := hm.trans_le hmn
  have hk := hn.trans_le hnk
  have mem (a b : ℕ) (h : 0 < a) (hab : a ≤ b) :
      (a : ℝ) / b ∈ Set.Ioc (0 : ℝ) 1 := by
    have hb : 0 < (b : ℝ) := by exact_mod_cast h.trans_le hab
    refine ⟨by positivity, (div_le_one hb).mpr ?_⟩
    exact_mod_cast hab
  refine coherence_additive_limit f hf _ _ _ _ (mem m n hm hmn) (mem n k hn hnk)
    (residual_coherence_tendsto _ m n hQ hm hn)
    (residual_coherence_tendsto _ n k hQ hn hk) ?_
  filter_upwards [hrep, eventually_ge_atTop k] with B h hB
  obtain ⟨s, C, x, y, z, hx, hy, hz⟩ := h
  have hb := hk.trans_le hB
  have hxy : period p q r x ≤ period p q r y := by rw [hx, hy]; exact hmn
  have hyz : period p q r y ≤ period p q r z := by rw [hy, hz]; exact hnk
  have hzB := hz.le.trans hB
  have hyB := hyz.trans hzB
  have he := ha B hb s C x y z hxy hyz hzB
  rw [← periodCoherence_mul C hb x y z hxy hyz hzB] at he
  have h₁ := periodCoherence_range C hb x y (hxy.trans hyB) hyB
  have h₂ := periodCoherence_range C hb y z hyB hzB
  have eq₁ := periodCoherence_eq C hb x y hxy hyB
  have eq₂ := periodCoherence_eq C hb y z hyz hzB
  rw [hx, hy] at eq₁
  rw [hy, hz] at eq₂
  try dsimp only
  rw [← eq₁, ← eq₂]
  exact ⟨h₁, h₂, he⟩

#print axioms coherence_additive_limit
#print axioms physical_chain_ratio_additivity
end

/-! ## Realizing simultaneous ratio tests with two observed primes -/

section
open Filter
variable {J : Type} [Fintype J] [DecidableEq J] {p q : ℕ} {r : J → ℕ}

/-- The chosen finite family occurs among the physical factors for all
sufficiently large cutoffs. The chart retains all the other observed primes. -/
theorem eventual_observed_chart (h : DistinctPrimes p q r) :
    ∀ᶠ B : ℕ in atTop, ∃ s : Observed B, Nonempty (Chart s p q r) := by
  classical
  let M := Finset.univ.sup (primes p q r)
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop (1 : ℕ)] with B hM hB
  have fit (i : Option (Option J)) : primes p q r i ≤ B :=
    le_trans (Finset.le_sup (f := primes p q r) (Finset.mem_univ i)) hM
  let f : Option (Option J) → Factors B := fun i =>
    ⟨primes p q r i, (mem_cutoffDimension_primeFactors B _ hB).mpr ⟨h.prime i, fit i⟩⟩
  let s : Observed B := Finset.univ.image f
  let g : Option (Option J) → s := fun i =>
    ⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · intro i j he
      apply h.inj
      exact congrArg (fun x : s => (x.val : ℕ)) he
    · intro x
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (show x.val ∈ Finset.univ.image f from x.property)
      exact ⟨i, Subtype.ext hi⟩
  exact ⟨s, ⟨⟨Equiv.ofBijective g hg, fun _ => rfl⟩⟩⟩

/-- Only the first two exponents need to vary. -/
def twoPrimePeriod (p q m : ℕ) : Prop :=
  ∃ i j : ℕ, m = p^i * q^j

theorem twoPrimePeriod.mul {a b : ℕ} (ha : twoPrimePeriod p q a)
    (hb : twoPrimePeriod p q b) : twoPrimePeriod p q (a*b) := by
  obtain ⟨i,j,rfl⟩ := ha
  obtain ⟨k,l,rfl⟩ := hb
  exact ⟨i+k, j+l, by rw [pow_add, pow_add]; ring⟩

theorem eventually_twoPrime_label (r : J → ℕ) {m : ℕ} (hm : twoPrimePeriod p q m) :
    ∀ᶠ B : ℕ in atTop, ∃ x : Labels B J, period p q r x = m := by
  obtain ⟨i,j,rfl⟩ := hm
  filter_upwards [eventually_ge_atTop i, eventually_ge_atTop j] with B hi hj
  refine ⟨(⟨i, by omega⟩, ⟨j, by omega⟩, fun _ => ⟨0, by omega⟩), ?_⟩
  simp [period]

/-- Joint realization is essential. The two adjacent ratios share the
middle period b*c in the same chart at the same cutoff. -/
theorem twoPrime_ratio_additivity (h : DistinctPrimes p q r)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Ioc 0 1))
    (ha : additiveOnPhysicalChains p q r f)
    {a b c d : ℕ} (ha' : twoPrimePeriod p q a) (hb' : twoPrimePeriod p q b)
    (hc' : twoPrimePeriod p q c) (hd' : twoPrimePeriod p q d)
    (hab : a ≤ b) (hcd : c ≤ d) :
    f (((a : ℝ) / b) * ((c : ℝ) / d)) = f ((a : ℝ) / b) + f ((c : ℝ) / d) := by
  have hp : 0 < p := (h.prime none).pos
  have hq : 0 < q := (h.prime (some none)).pos
  have pos (u : ℕ) (hu : twoPrimePeriod p q u) : 0 < u := by
    obtain ⟨i,j,rfl⟩ := hu
    exact Nat.mul_pos (pow_pos hp _) (pow_pos hq _)
  have hQ : 0 < modulus p q r := by
    rw [product_modulus]
    exact Finset.prod_pos fun i _ => (h.prime i).pos
  have hb : (0 : ℝ) < b := by exact_mod_cast pos b hb'
  have hc : (0 : ℝ) < c := by exact_mod_cast pos c hc'
  have hd : (0 : ℝ) < d := by exact_mod_cast pos d hd'
  have h₁ : ((a*c : ℕ) : ℝ) / ((b*c : ℕ) : ℝ) = (a : ℝ) / b := by
    push_cast
    field_simp <;> ring
  have h₂ : ((b*c : ℕ) : ℝ) / ((b*d : ℕ) : ℝ) = (c : ℝ) / d := by
    push_cast
    field_simp <;> ring
  rw [← h₁, ← h₂]
  apply physical_chain_ratio_additivity p q r f hf ha hQ (a*c) (b*c) (b*d)
    (pos _ (ha'.mul hc')) (Nat.mul_le_mul_right c hab) (Nat.mul_le_mul_left b hcd)
  filter_upwards [eventual_observed_chart h, eventually_twoPrime_label r (ha'.mul hc'),
    eventually_twoPrime_label r (hb'.mul hc'), eventually_twoPrime_label r (hb'.mul hd')]
    with B hs hx hy hz
  obtain ⟨s, ⟨C⟩⟩ := hs
  obtain ⟨x, ex⟩ := hx
  obtain ⟨y, ey⟩ := hy
  obtain ⟨z, ez⟩ := hz
  exact ⟨s, C, x, y, z, ex, ey, ez⟩

#print axioms eventual_observed_chart
#print axioms eventually_twoPrime_label
#print axioms twoPrime_ratio_additivity
end

/-! ## Density of two-prime ratios -/

section
variable {p q : ℕ}

private theorem twoPrime_pos (hp : p.Prime) (hq : q.Prime) {m : ℕ}
    (hm : twoPrimePeriod p q m) : 0 < (m : ℝ) := by
  obtain ⟨i,j,rfl⟩ := hm
  exact_mod_cast Nat.mul_pos (pow_pos hp.pos i) (pow_pos hq.pos j)

/-- Logarithms of ratios of two-prime periods form an additive subgroup. -/
def periodLogGroup (hp : p.Prime) (hq : q.Prime) : AddSubgroup ℝ where
  carrier := {t | ∃ a b : ℕ, twoPrimePeriod p q a ∧ twoPrimePeriod p q b ∧
    Real.log (a : ℝ) - Real.log (b : ℝ) = t}
  zero_mem' := by
    have one : twoPrimePeriod p q 1 := ⟨0, 0, by simp⟩
    exact ⟨1, 1, one, one, sub_self _⟩
  neg_mem' := by
    rintro t ⟨a,b,ha,hb,rfl⟩
    exact ⟨b,a,hb,ha,(neg_sub _ _).symm⟩
  add_mem' := by
    rintro t u ⟨a,b,ha,hb,rfl⟩ ⟨c,d,hc,hd,rfl⟩
    refine ⟨a*c, b*d, ha.mul hc, hb.mul hd, ?_⟩
    rw [Nat.cast_mul, Nat.cast_mul,
      Real.log_mul (twoPrime_pos hp hq ha).ne' (twoPrime_pos hp hq hc).ne',
      Real.log_mul (twoPrime_pos hp hq hb).ne' (twoPrime_pos hp hq hd).ne']
    ring

private theorem positive_multiple {x t : ℝ} (hx : 0 < x)
    (h : x ∈ AddSubgroup.zmultiples t) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) * |t| = x := by
  obtain ⟨i, hi⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  rw [zsmul_eq_mul] at hi
  have he : (i.natAbs : ℝ) * |t| = x := by
    have hab : (i.natAbs : ℝ) = |(i : ℝ)| := by
      have hcast := congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs i)
      simpa only [Int.cast_natCast, Int.cast_abs] using hcast
    rw [hab, ← abs_mul, hi, abs_of_pos hx]
  refine ⟨i.natAbs, Nat.pos_of_ne_zero ?_, he⟩
  intro hz
  rw [hz, Nat.cast_zero, zero_mul] at he
  exact hx.ne he

theorem periodLogGroup_dense (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Dense (periodLogGroup hp hq : Set ℝ) := by
  rcases (periodLogGroup hp hq).dense_or_cyclic with hd | ⟨t, ht⟩
  · exact hd
  rw [← AddSubgroup.zmultiples_eq_closure] at ht
  have mem (a : ℕ) (ha : twoPrimePeriod p q a) :
      Real.log (a : ℝ) ∈ AddSubgroup.zmultiples t := by
    rw [← ht]
    exact ⟨a, 1, ha, ⟨0, 0, by simp⟩, by simp⟩
  obtain ⟨i, hi, ei⟩ := positive_multiple
    (Real.log_pos (show (1 : ℝ) < p by exact_mod_cast hp.one_lt))
    (mem p ⟨1, 0, by simp⟩)
  obtain ⟨j, hj, ej⟩ := positive_multiple
    (Real.log_pos (show (1 : ℝ) < q by exact_mod_cast hq.one_lt))
    (mem q ⟨0, 1, by simp⟩)
  have he : Real.log ((p : ℝ)^j) = Real.log ((q : ℝ)^i) := by
    rw [Real.log_pow, Real.log_pow, ← ei, ← ej]
    ring
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have he' := congrArg Real.exp he
  rw [Real.exp_log (pow_pos hp0 j), Real.exp_log (pow_pos hq0 i)] at he'
  have heq : p^j = q^i := by exact_mod_cast he'
  have hdvd : p ∣ q^i := by
    rw [← heq]
    exact dvd_pow_self p hj.ne'
  exact (hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdvd))).elim

/-- In particular, ratios can approach the endpoint one from below. -/
theorem twoPrime_ratio_between (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1) :
    ∃ a b : ℕ, twoPrimePeriod p q a ∧ twoPrimePeriod p q b ∧ a ≤ b ∧
      x < (a : ℝ) / b ∧ (a : ℝ) / b < y := by
  obtain ⟨t, ht, hl, hr⟩ := (periodLogGroup_dense hp hq hne).exists_between
    (Real.log_lt_log hx hxy)
  obtain ⟨a,b,ha,hb,he⟩ := ht
  have ha0 := twoPrime_pos hp hq ha
  have hb0 := twoPrime_pos hp hq hb
  have eq : Real.log ((a : ℝ) / b) = t := by
    rw [Real.log_div ha0.ne' hb0.ne', he]
  have low := Real.exp_lt_exp.mpr hl
  have high := Real.exp_lt_exp.mpr hr
  rw [← eq, Real.exp_log hx, Real.exp_log (div_pos ha0 hb0)] at low
  rw [← eq, Real.exp_log (div_pos ha0 hb0), Real.exp_log (hx.trans hxy)] at high
  have hab : (a : ℝ) ≤ b := (div_le_one hb0).mp (high.le.trans hy)
  exact ⟨a,b,ha,hb,by exact_mod_cast hab,low,high⟩

#print axioms periodLogGroup_dense
#print axioms twoPrime_ratio_between
end

/-! ## Rigidity from physical tests alone -/

section
open Filter
open scoped Topology
variable {J : Type} [Fintype J] [DecidableEq J] {p q : ℕ} {r : J → ℕ}

/-- An admissible factor together with its arithmetic witnesses. -/
def ratioTestSet (p q : ℕ) : Set ℝ :=
  {u | u ∈ Set.Ioc (0 : ℝ) 1 ∧ ∃ a b : ℕ, twoPrimePeriod p q a ∧
    twoPrimePeriod p q b ∧ a ≤ b ∧ u = (a : ℝ) / b}

theorem ratioTestSet_approx (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ U : ℕ → ℝ, (∀ i, U i ∈ ratioTestSet p q) ∧ Tendsto U atTop (𝓝 u) := by
  suffices hh : u ∈ closure (ratioTestSet p q) from mem_closure_iff_seq_limit.mp hh
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hpos : 0 < u := hu.1
  have hl : 0 < max (u / 2) (u - ε) :=
    lt_of_lt_of_le (half_pos hpos) (le_max_left _ _)
  have hr : max (u / 2) (u - ε) < u :=
    max_lt_iff.mpr ⟨half_lt_self hpos, sub_lt_self _ hε⟩
  obtain ⟨a,b,ha,hb,hab,lo,hi⟩ := twoPrime_ratio_between hp hq hne hl hr hu.2
  have hnear := lt_of_le_of_lt (le_max_right (u / 2) (u - ε)) lo
  refine ⟨(a : ℝ) / b, ⟨⟨hl.trans lo, hi.le.trans hu.2⟩, a,b,ha,hb,hab,rfl⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Two approximating sequences use the same pair of primes. At each
index the joint representation theorem supplies the physical ratio law. -/
theorem physical_additivity_extends (h : DistinctPrimes p q r)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Ioc 0 1))
    (ha : additiveOnPhysicalChains p q r f) :
    ∀ u v : ℝ, 0 < u → u ≤ 1 → 0 < v → v ≤ 1 → f (u*v) = f u + f v := by
  have hp : p.Prime := h.prime none
  have hq : q.Prime := h.prime (some none)
  have hne : p ≠ q := by
    intro he
    have hi : primes p q r none = primes p q r (some none) := he
    have hbad := h.inj hi
    cases hbad
  intro u v hu hu1 hv hv1
  obtain ⟨U, hU, tu⟩ := ratioTestSet_approx hp hq hne (u := u) ⟨hu,hu1⟩
  obtain ⟨V, hV, tv⟩ := ratioTestSet_approx hp hq hne (u := v) ⟨hv,hv1⟩
  refine coherence_additive_limit f hf U V u v ⟨hu,hu1⟩ ⟨hv,hv1⟩ tu tv ?_
  apply Filter.Eventually.of_forall
  intro i
  obtain ⟨hui,a,b,ha',hb',hab,eu⟩ := hU i
  obtain ⟨hvi,c,d,hc',hd',hcd,ev⟩ := hV i
  refine ⟨hui, hvi, ?_⟩
  rw [eu, ev]
  exact twoPrime_ratio_additivity h f hf ha ha' hb' hc' hd' hab hcd

/-- A common continuous nonnegative length that is nonzero somewhere
and additive on ordered physical triples must be logarithmic. -/
theorem physical_length_rigidity (h : DistinctPrimes p q r)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Ioc 0 1))
    (hn : ∀ u : ℝ, 0 < u → u ≤ 1 → 0 ≤ f u)
    (hne : ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ f u ≠ 0)
    (ha : additiveOnPhysicalChains p q r f) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : ℝ, 0 < u → u ≤ 1 → f u = -c * Real.log u :=
  coherence_length_rigidity f hn (physical_additivity_extends h f hf ha) hne

/-- The same length unit applies to every occupied pair at every cutoff. -/
theorem physical_radial_geometry (h : DistinctPrimes p q r)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Ioc 0 1))
    (hn : ∀ u : ℝ, 0 < u → u ≤ 1 → 0 ≤ f u)
    (hne : ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ f u ≠ 0)
    (ha : additiveOnPhysicalChains p q r f) :
    ∃ c : ℝ, 0 < c ∧ ∀ (B : ℕ) (s : Observed B) (C : Chart s p q r),
      0 < B → ∀ x y : Labels B J, period p q r x ≤ B → period p q r y ≤ B →
      f (periodCoherence C x y) = c *
        |radialCoordinate B (modulus p q r) (period p q r x) -
         radialCoordinate B (modulus p q r) (period p q r y)| := by
  obtain ⟨c, hc, hform⟩ := physical_length_rigidity h f hf hn hne ha
  refine ⟨c, hc, ?_⟩
  intro B s C hB x y hx hy
  obtain ⟨hp, hu⟩ := periodCoherence_range C hB x y hx hy
  rw [hform _ hp hu, ← periodCoherence_distance C hB x y hx hy]
  ring

#print axioms ratioTestSet_approx
#print axioms physical_additivity_extends
#print axioms physical_length_rigidity
#print axioms physical_radial_geometry
end

/-! ## The limiting matrix in period coordinates -/

section
open Filter TruncatedSieveFlux TruncatedSieveFlux.ArithmeticQuantum
open scoped Topology

/-- Scalar kernel on positive periods. The observed register space uses
only periods supported on the primes dividing Q. -/
def limitingEntry (Q m n : ℕ) : ℝ :=
  Real.sqrt ((m.totient : ℝ) * n.totient) *
    ((∏ p ∈ Q.primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) / ((max m n : ℕ) : ℝ)^2)

theorem entry_tendsto_limitingEntry (Q m n : ℕ) (hQ : 0 < Q) (hm : 0 < m) :
    Tendsto (fun B : ℕ => entry B Q m n) atTop (𝓝 (limitingEntry Q m n)) := by
  have ht := restrictedTotientSum_ratio_tendsto Q (max m n) hQ (hm.trans_le (le_max_left _ _))
  rw [restrictedTotientRatioLimit_eq_prime_product Q _ hQ] at ht
  have hc : Tendsto (fun _ : ℕ => Real.sqrt ((m.totient : ℝ) * n.totient)) atTop
      (𝓝 (Real.sqrt ((m.totient : ℝ) * n.totient))) := tendsto_const_nhds
  simpa only [entry, limitingEntry, mass, restrictedTotientSum, mul_div_assoc] using hc.mul ht

/-- Matrix elements are taken in the physical period frame, with the
chart and labels allowed to vary with the cutoff. -/
theorem physical_entry_tendsto {J : Type} [Fintype J] [DecidableEq J]
    (p q : ℕ) (r : J → ℕ) (m n : ℕ) (hQ : 0 < modulus p q r) (hm : 0 < m)
    (a : ℕ → ℂ)
    (ha : ∀ᶠ B in atTop, ∃ (s : Observed B) (C : Chart s p q r)
      (x y : Labels B J), period p q r x = m ∧ period p q r y = n ∧
        a B = compress (frame C) (physical s) x y) :
    Tendsto a atTop (𝓝 (limitingEntry (modulus p q r) m n : ℂ)) := by
  have ht := entry_tendsto_limitingEntry _ m n hQ hm
  have hc : Tendsto (fun B => (entry B (modulus p q r) m n : ℂ)) atTop
      (𝓝 (limitingEntry (modulus p q r) m n : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp ht
  apply hc.congr'
  filter_upwards [ha, eventually_gt_atTop (0 : ℕ)] with B h hB
  obtain ⟨s,C,x,y,hx,hy,he⟩ := h
  rw [he, compressed_physical C hB, reduced_eq_marginal C.distinct]
  simp only [marginal, Matrix.of_apply, hx, hy]

/-- One cutoff threshold works simultaneously for the whole matrix. -/
theorem entry_uniform_envelope :
    ∀ᶠ B : ℕ in atTop, ∀ Q m n : ℕ, 0 < m →
      |entry B Q m n| ≤ (4 / squarefreeDensity 1) / (max m n : ℕ) := by
  filter_upwards [restrictedTotientSum_ratio_eventually_le] with B hB
  intro Q m n hm
  have hk : 0 < max m n := hm.trans_le (le_max_left _ _)
  have hk' : (0 : ℝ) < (max m n : ℕ) := by exact_mod_cast hk
  have h₁ : (m.totient : ℝ) ≤ (max m n : ℕ) := by
    exact_mod_cast (Nat.totient_le m).trans (le_max_left m n)
  have h₂ : (n.totient : ℝ) ≤ (max m n : ℕ) := by
    exact_mod_cast (Nat.totient_le n).trans (le_max_right m n)
  have hs : Real.sqrt ((m.totient : ℝ) * n.totient) ≤ (max m n : ℕ) := by
    have h := Real.sqrt_le_sqrt (mul_le_mul h₁ h₂ (by positivity) hk'.le)
    rw [Real.sqrt_mul_self hk'.le] at h
    exact h
  have hr := hB Q (max m n) hk
  change 0 ≤ mass Q (B / max m n) / mass 1 B ∧
    mass Q (B / max m n) / mass 1 B ≤ (4 / squarefreeDensity 1) /
      ((max m n : ℕ) : ℝ)^2 at hr
  rw [entry, mul_div_assoc, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hr.1)]
  refine (mul_le_mul hs hr.2 hr.1 hk'.le).trans ?_
  have hd := density_one_pos
  apply le_of_eq
  field_simp <;> ring

#print axioms entry_tendsto_limitingEntry
#print axioms physical_entry_tendsto
#print axioms entry_uniform_envelope
end

/-! ## Summing the entry errors on a common exponent space -/

section
open Filter TruncatedSieveFlux TruncatedSieveFlux.ArithmeticQuantum
open scoped Topology
variable {I : Type} [Fintype I]

/-- Fixed exponent space, with no cutoff on the individual registers. -/
def fullPeriod (P : I → ℕ) (x : I → ℕ) := ∏ i, P i ^ x i

theorem fullPeriod_pos (P : I → ℕ) (hp : ∀ i, 1 < P i) (x : I → ℕ) :
    0 < fullPeriod P x :=
  Finset.prod_pos fun i _ => pow_pos (lt_trans Nat.zero_lt_one (hp i)) _

private theorem sqrt_nat_power (a k : ℕ) :
    Real.sqrt ((a : ℝ)^k) = Real.sqrt (a : ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

/-- A finite collection of exponent tuples lies inside the product of
its coordinate projections. Each coordinate sum is geometric. -/
theorem fullPeriod_summable (P : I → ℕ) (hp : ∀ i, 1 < P i) :
    Summable (fun x : I → ℕ => (Real.sqrt (fullPeriod P x : ℝ))⁻¹) := by
  classical
  let w : I → ℕ → ℝ := fun i k => (Real.sqrt (P i : ℝ))⁻¹ ^ k
  have hw (i : I) (k : ℕ) : 0 ≤ w i k := by unfold w; positivity
  have hs (i : I) : Summable (w i) := by
    have h : (1 : ℝ) < P i := by exact_mod_cast hp i
    have hr : 1 < Real.sqrt (P i : ℝ) := by
      simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) h
    exact summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr)
  have he (x : I → ℕ) :
      (Real.sqrt (fullPeriod P x : ℝ))⁻¹ = ∏ i, w i (x i) := by
    unfold fullPeriod
    rw [Nat.cast_prod, Real.sqrt_prod _ (by intros; positivity)]
    simp only [Nat.cast_pow, sqrt_nat_power, w, inv_pow, Finset.prod_inv_distrib]
  simp_rw [he]
  refine summable_of_sum_le (c := ∏ i, ∑' k, w i k)
    (fun x => Finset.prod_nonneg fun i _ => hw i (x i)) ?_
  intro S
  let t : I → Finset ℕ := fun i => S.image (fun x => x i)
  have sub : S ⊆ Fintype.piFinset t := by
    intro x hx
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_image.mpr ⟨x,hx,rfl⟩
  calc
    _ ≤ ∑ x ∈ Fintype.piFinset t, ∏ i, w i (x i) :=
      Finset.sum_le_sum_of_subset_of_nonneg sub
        (fun x _ _ => Finset.prod_nonneg fun i _ => hw i (x i))
    _ = ∏ i, ∑ k ∈ t i, w i k := (Finset.prod_univ_sum t w).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun k _ => hw i k)
      (fun i _ => (hs i).sum_le_tsum (t i) (fun k _ => hw i k))

private theorem envelope_factor (c : ℝ) (hc : 0 ≤ c) (m n : ℕ)
    (hm : 0 < m) (hn : 0 < n) :
    c / (max m n : ℕ) ≤ c * ((Real.sqrt (m : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk : (0 : ℝ) < (max m n : ℕ) := by exact_mod_cast hm.trans_le (le_max_left m n)
  have h₁ : (m : ℝ) ≤ (max m n : ℕ) := by exact_mod_cast le_max_left m n
  have h₂ : (n : ℝ) ≤ (max m n : ℕ) := by exact_mod_cast le_max_right m n
  have h := Real.sqrt_le_sqrt (mul_le_mul h₁ h₂ hn'.le hk.le)
  rw [Real.sqrt_mul hm'.le, Real.sqrt_mul_self hk.le] at h
  have hd := div_le_div_of_nonneg_left hc (show 0 < Real.sqrt (m : ℝ) * Real.sqrt (n : ℝ) by positivity) h
  refine hd.trans (le_of_eq ?_)
  have ha := Real.sqrt_pos.2 hm'
  have hb := Real.sqrt_pos.2 hn'
  field_simp

/-- Absolute convergence of the matrix error on all exponent pairs at once.
This concerns the period kernel, before passage to an operator norm. -/
theorem fullPeriod_limit_and_error (P : I → ℕ) (hp : ∀ i, 1 < P i)
    (Q : ℕ) (hQ : 0 < Q) :
    Summable (fun z : (I → ℕ) × (I → ℕ) =>
      |limitingEntry Q (fullPeriod P z.1) (fullPeriod P z.2)|) ∧
    (∀ᶠ B in atTop, Summable (fun z : (I → ℕ) × (I → ℕ) =>
      |entry B Q (fullPeriod P z.1) (fullPeriod P z.2) -
       limitingEntry Q (fullPeriod P z.1) (fullPeriod P z.2)|)) ∧
    Tendsto (fun B : ℕ => ∑' z : (I → ℕ) × (I → ℕ),
      |entry B Q (fullPeriod P z.1) (fullPeriod P z.2) -
       limitingEntry Q (fullPeriod P z.1) (fullPeriod P z.2)|) atTop (𝓝 0) := by
  let c : ℝ := 4 / squarefreeDensity 1
  have hc : 0 ≤ c := by unfold c; have := density_one_pos; positivity
  let w := fun x : I → ℕ => (Real.sqrt (fullPeriod P x : ℝ))⁻¹
  have hw : 0 ≤ w := by intro x; unfold w; positivity
  have hs : Summable w := fullPeriod_summable P hp
  let M := fun z : (I → ℕ) × (I → ℕ) => c * (w z.1 * w z.2)
  have hM : Summable M := (hs.mul_of_nonneg hs hw hw).mul_left c
  let A := fun (B : ℕ) (z : (I → ℕ) × (I → ℕ)) =>
    entry B Q (fullPeriod P z.1) (fullPeriod P z.2)
  let L := fun z : (I → ℕ) × (I → ℕ) =>
    limitingEntry Q (fullPeriod P z.1) (fullPeriod P z.2)
  have ht (z) : Tendsto (fun B => A B z) atTop (𝓝 (L z)) :=
    entry_tendsto_limitingEntry Q _ _ hQ (fullPeriod_pos P hp z.1)
  have hb : ∀ᶠ B in atTop, ∀ z, |A B z| ≤ M z := by
    filter_upwards [entry_uniform_envelope] with B hB
    intro z
    have hm := fullPeriod_pos P hp z.1
    have hn := fullPeriod_pos P hp z.2
    exact (hB Q _ (fullPeriod P z.2) hm).trans (envelope_factor c hc _ _ hm hn)
  have hl (z) : |L z| ≤ M z :=
    le_of_tendsto (ht z).abs (hb.mono fun _ h => h z)
  have hd : ∀ᶠ B in atTop, ∀ z, ‖|A B z - L z|‖ ≤ M z + M z := by
    filter_upwards [hb] with B hB
    intro z
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (add_le_add (hB z) (hl z))
  have hv (z) : Tendsto (fun B => |A B z - L z|) atTop (𝓝 (0 : ℝ)) := by
    simpa using ((ht z).sub_const (L z)).abs
  have hr := tendsto_tsum_of_dominated_convergence
    (f := fun B z => |A B z - L z|) (g := fun _ => (0 : ℝ)) (hM.add hM) hv hd
  have hL : Summable (fun z => |L z|) := by
    refine Summable.of_norm_bounded hM ?_
    intro z
    rw [Real.norm_eq_abs, abs_abs]
    exact hl z
  refine ⟨hL, ?_, by simpa only [tsum_zero] using hr⟩
  filter_upwards [hd] with B hB
  exact Summable.of_norm_bounded (hM.add hM) hB

theorem fullPeriod_error_control (P : I → ℕ) (hp : ∀ i, 1 < P i)
    (Q : ℕ) (hQ : 0 < Q) :
    (∀ᶠ B in atTop, Summable (fun z : (I → ℕ) × (I → ℕ) =>
      |entry B Q (fullPeriod P z.1) (fullPeriod P z.2) -
       limitingEntry Q (fullPeriod P z.1) (fullPeriod P z.2)|)) ∧
    Tendsto (fun B : ℕ => ∑' z : (I → ℕ) × (I → ℕ),
      |entry B Q (fullPeriod P z.1) (fullPeriod P z.2) -
       limitingEntry Q (fullPeriod P z.1) (fullPeriod P z.2)|) atTop (𝓝 0) :=
  (fullPeriod_limit_and_error P hp Q hQ).2

theorem fullPeriod_error_tendsto (P : I → ℕ) (hp : ∀ i, 1 < P i)
    (Q : ℕ) (hQ : 0 < Q) :
    Tendsto (fun B : ℕ => ∑' z : (I → ℕ) × (I → ℕ),
      |entry B Q (fullPeriod P z.1) (fullPeriod P z.2) -
       limitingEntry Q (fullPeriod P z.1) (fullPeriod P z.2)|) atTop (𝓝 0) :=
  (fullPeriod_error_control P hp Q hQ).2

#print axioms fullPeriod_summable
#print axioms fullPeriod_error_tendsto
end

section
open Unitary
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The constant is independent of the size of the finite section. -/
theorem traceNorm_le_entry_sum {X : Matrix ι ι ℂ} (h : X.IsHermitian) :
    traceNorm h ≤ ∑ j, ∑ k, ‖X j k‖ := by
  let U := (h.eigenvectorUnitary : Matrix ι ι ℂ)
  have he : Uᴴ * X * U = diagonal (fun i => (h.eigenvalues i : ℂ)) := by
    have hc := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [conjStarAlgAut_star_apply] at hc
    exact hc
  have row (j : ι) : ∑ i, ‖U j i‖ ^ 2 = 1 := by
    have hu : U * Uᴴ = 1 := coe_mul_star_self h.eigenvectorUnitary
    have hr := congrArg (fun M : Matrix ι ι ℂ => (M j j).re) hu
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.re_sum, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
      Matrix.one_apply_eq, Complex.one_re] using hr
  have overlap (j k : ι) : ∑ i, ‖U j i‖ * ‖U k i‖ ≤ 1 := by
    calc
      _ ≤ ∑ i, (‖U j i‖ ^ 2 + ‖U k i‖ ^ 2) / 2 := by
        apply Finset.sum_le_sum
        intro i _
        nlinarith [sq_nonneg (‖U j i‖ - ‖U k i‖)]
      _ = 1 := by rw [← Finset.sum_div, Finset.sum_add_distrib, row, row]; norm_num
  let f := fun (i k j : ι) => ‖X j k‖ * (‖U j i‖ * ‖U k i‖)
  have bound (i : ι) : |h.eigenvalues i| ≤ ∑ k, ∑ j, f i k j := by
    have hd : ‖(Uᴴ * X * U) i i‖ = |h.eigenvalues i| := by
      rw [he, Matrix.diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs]
    rw [← hd, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro k _
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro j _
    simp only [f, Matrix.conjTranspose_apply, norm_mul, norm_star]
    exact le_of_eq (by ring)
  unfold traceNorm
  refine (Finset.sum_le_sum (fun i _ => bound i)).trans ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  simp only [f, ← Finset.mul_sum]
  exact mul_le_of_le_one_right (norm_nonneg _) (overlap j k)

#print axioms traceNorm_le_entry_sum
end

section
open Filter TruncatedSieveFlux TruncatedSieveFlux.ArithmeticQuantum
open scoped Topology
variable {I : Type} [Fintype I]

/-- The finite index set and its embedding may both change at every cutoff. -/
theorem fullPeriod_section_traceNorm_tendsto
    (P : I → ℕ) (hp : ∀ i, 1 < P i) (Q : ℕ) (hQ : 0 < Q)
    {J : ℕ → Type} [∀ B, Fintype (J B)] [∀ B, DecidableEq (J B)]
    (e : ∀ B, J B ↪ (I → ℕ))
    (X : ∀ B, Matrix (J B) (J B) ℂ) (h : ∀ B, (X B).IsHermitian)
    (hx : ∀ᶠ B in atTop, ∀ i j, ‖X B i j‖ ≤
      |entry B Q (fullPeriod P (e B i)) (fullPeriod P (e B j)) -
       limitingEntry Q (fullPeriod P (e B i)) (fullPeriod P (e B j))|) :
    Tendsto (fun B => traceNorm (h B)) atTop (𝓝 0) := by
  classical
  obtain ⟨hs, ht⟩ := fullPeriod_error_control P hp Q hQ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ht ?_ ?_
  · filter_upwards with B
    change 0 ≤ traceNorm (h B)
    unfold traceNorm
    exact Finset.sum_nonneg fun i _ => abs_nonneg _
  filter_upwards [hs, hx] with B hB hX
  let f := fun z : (I → ℕ) × (I → ℕ) =>
    |entry B Q (fullPeriod P z.1) (fullPeriod P z.2) -
     limitingEntry Q (fullPeriod P z.1) (fullPeriod P z.2)|
  let g := fun z : J B × J B => (e B z.1, e B z.2)
  have hg : Function.Injective g := by
    intro x y he
    exact Prod.ext ((e B).injective (congrArg Prod.fst he))
      ((e B).injective (congrArg Prod.snd he))
  let t : Finset (J B × J B) := Finset.univ
  refine (traceNorm_le_entry_sum (h B)).trans ?_
  have hb : ∑ z ∈ t.image g, f z ≤ ∑' z, f z :=
    hB.sum_le_tsum _ (fun z _ => abs_nonneg _)
  rw [Finset.sum_image hg.injOn] at hb
  unfold t at hb
  rw [Fintype.sum_prod_type] at hb
  refine le_trans ?_ hb
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hX i j

#print axioms fullPeriod_section_traceNorm_tendsto
end

section
open Filter TruncatedSieveFlux TruncatedSieveFlux.ArithmeticQuantum
open scoped Topology
variable {J : Type} [Fintype J] [DecidableEq J]

/-- Forget the bounds on the exponents without identifying distinct labels. -/
def labelExponents (B : ℕ) (K : Type) : Labels B K ↪ (Option (Option K) → ℕ) where
  toFun := expAt
  inj' := by
    intro x y he
    exact Prod.ext (Fin.ext (congrFun he none))
      (Prod.ext (Fin.ext (congrFun he (some none)))
        (funext fun i => Fin.ext (congrFun he (some (some i)))))

/-- Restriction of the limiting kernel to the current box, without renormalization. -/
def limitingSection (B p q : ℕ) (r : J → ℕ) : Matrix (Labels B J) (Labels B J) ℂ :=
  Matrix.of fun x y =>
    (limitingEntry (modulus p q r) (period p q r x) (period p q r y) : ℂ)

theorem limitingSection_hermitian (B p q : ℕ) (r : J → ℕ) :
    (limitingSection B p q r).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  simp [limitingSection, limitingEntry, mul_comm, max_comm]

/-- Compare the compressed physical marginal with the growing box of the limit.
The chart is needed only once the cutoff contains the observed primes. -/
theorem physical_section_traceNorm_tendsto {p q : ℕ} {r : J → ℕ}
    (hd : DistinctPrimes p q r)
    (A : ∀ B : ℕ, Matrix (Labels B J) (Labels B J) ℂ)
    (ha : ∀ B, (A B).IsHermitian)
    (hc : ∀ᶠ B in atTop, ∃ (s : Observed B) (C : Chart s p q r),
      A B = compress (frame C) (physical s)) :
    Tendsto (fun B => traceNorm ((ha B).sub (limitingSection_hermitian B p q r)))
      atTop (𝓝 0) := by
  have hQ : 0 < modulus p q r := by
    rw [product_modulus]
    exact Finset.prod_pos fun i _ => (hd.prime i).pos
  refine fullPeriod_section_traceNorm_tendsto (primes p q r)
    (fun i => (hd.prime i).one_lt) (modulus p q r) hQ
    (J := fun B => Labels B J) (fun B => labelExponents B J)
    (fun B => A B - limitingSection B p q r)
    (fun B => (ha B).sub (limitingSection_hermitian B p q r)) ?_
  filter_upwards [hc, eventually_gt_atTop (0 : ℕ)] with B hC hB
  obtain ⟨s, C, he⟩ := hC
  intro x y
  have ep (z : Labels B J) :
      fullPeriod (primes p q r) (labelExponents B J z) = period p q r z := by
    rw [product_period]
    rfl
  rw [ep x, ep y, he, compressed_physical C hB, reduced_eq_marginal C.distinct]
  simp only [Matrix.sub_apply, marginal, limitingSection, Matrix.of_apply,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, le_refl]

#print axioms physical_section_traceNorm_tendsto
end

section
open Filter TruncatedSieveFlux TruncatedSieveFlux.ArithmeticQuantum
open scoped Topology Classical
variable {J : Type} [Fintype J]

/-- Every fixed exponent vector fits in the physical label box eventually. -/
theorem eventually_labelExponents (x : Option (Option J) → ℕ) :
    ∀ᶠ B in atTop, x ∈ Set.range (labelExponents B J) := by
  filter_upwards [eventually_ge_atTop (Finset.univ.sup x)] with B hB
  have ht (i : Option (Option J)) : x i < 2 * B + 2 := by
    have hi : x i ≤ B := le_trans (Finset.le_sup (f := x) (Finset.mem_univ i)) hB
    omega
  let y : Labels B J := (⟨x none, ht none⟩, ⟨x (some none), ht (some none)⟩,
    fun j => ⟨x (some (some j)), ht (some (some j))⟩)
  refine ⟨y, ?_⟩
  funext i
  cases i with
  | none => rfl
  | some k => cases k <;> rfl

/-- Count a pair once if either index is missing, including cross terms. -/
def omittedEntry (B p q : ℕ) (r : J → ℕ)
    (z : (Option (Option J) → ℕ) × (Option (Option J) → ℕ)) : ℝ :=
  if z.1 ∈ Set.range (labelExponents B J) ∧ z.2 ∈ Set.range (labelExponents B J)
  then 0 else |limitingEntry (modulus p q r) (fullPeriod (primes p q r) z.1)
    (fullPeriod (primes p q r) z.2)|

theorem omittedEntry_control {p q : ℕ} {r : J → ℕ} (hd : DistinctPrimes p q r) :
    (∀ B, Summable (omittedEntry B p q r)) ∧
    Tendsto (fun B => ∑' z, omittedEntry B p q r z) atTop (𝓝 0) := by
  have hQ : 0 < modulus p q r := by
    rw [product_modulus]
    exact Finset.prod_pos fun i _ => (hd.prime i).pos
  let L := fun z : (Option (Option J) → ℕ) × (Option (Option J) → ℕ) =>
    |limitingEntry (modulus p q r) (fullPeriod (primes p q r) z.1)
      (fullPeriod (primes p q r) z.2)|
  have hs : Summable L := (fullPeriod_limit_and_error (primes p q r)
    (fun i => (hd.prime i).one_lt) (modulus p q r) hQ).1
  have hb (B z) : ‖omittedEntry B p q r z‖ ≤ L z := by
    unfold omittedEntry L
    split
    · rw [norm_zero]
      exact abs_nonneg _
    · rw [Real.norm_eq_abs, abs_abs]
  have hv (z) : Tendsto (fun B => omittedEntry B p q r z) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_labelExponents z.1, eventually_labelExponents z.2]
      with B hx hy
    simp [omittedEntry, hx, hy]
  refine ⟨fun B => Summable.of_norm_bounded hs (hb B), ?_⟩
  have hr := tendsto_tsum_of_dominated_convergence
    (f := fun B => omittedEntry B p q r) (g := fun _ => (0 : ℝ))
    hs hv (Eventually.of_forall hb)
  simpa only [tsum_zero] using hr

#print axioms omittedEntry_control
end

section
open Filter TruncatedSieveFlux TruncatedSieveFlux.ArithmeticQuantum
open scoped Topology Classical
variable {J : Type} [Fintype J] [DecidableEq J]

abbrev ExponentPair (K : Type) :=
  (Option (Option K) → ℕ) × (Option (Option K) → ℕ)

/-- Extend a matrix by zero outside the image of its two label indices. -/
def extendLabels {B : ℕ} (A : Matrix (Labels B J) (Labels B J) ℂ)
    (z : ExponentPair J) : ℂ :=
  if h : z.1 ∈ Set.range (labelExponents B J) ∧ z.2 ∈ Set.range (labelExponents B J)
  then A (Classical.choose h.1) (Classical.choose h.2) else 0

def extendedError {B : ℕ} (p q : ℕ) (r : J → ℕ)
    (A : Matrix (Labels B J) (Labels B J) ℂ) (z : ExponentPair J) : ℝ :=
  ‖extendLabels A z - (limitingEntry (modulus p q r)
    (fullPeriod (primes p q r) z.1) (fullPeriod (primes p q r) z.2) : ℂ)‖

/-- Absolute entry error on a single countable index space, including the tail. -/
theorem physical_extended_error_control {p q : ℕ} {r : J → ℕ}
    (hd : DistinctPrimes p q r)
    (A : ∀ B : ℕ, Matrix (Labels B J) (Labels B J) ℂ)
    (hc : ∀ᶠ B in atTop, ∃ (s : Observed B) (C : Chart s p q r),
      A B = compress (frame C) (physical s)) :
    (∀ᶠ B in atTop, Summable (extendedError p q r (A B))) ∧
    Tendsto (fun B => ∑' z, extendedError p q r (A B) z) atTop (𝓝 0) := by
  have hQ : 0 < modulus p q r := by
    rw [product_modulus]
    exact Finset.prod_pos fun i _ => (hd.prime i).pos
  let E := fun (B : ℕ) (z : ExponentPair J) =>
    |entry B (modulus p q r) (fullPeriod (primes p q r) z.1)
      (fullPeriod (primes p q r) z.2) -
      limitingEntry (modulus p q r) (fullPeriod (primes p q r) z.1)
        (fullPeriod (primes p q r) z.2)|
  have hE : (∀ᶠ B in atTop, Summable (E B)) ∧
      Tendsto (fun B => ∑' z, E B z) atTop (𝓝 0) :=
    fullPeriod_error_control (primes p q r) (fun i => (hd.prime i).one_lt) _ hQ
  obtain ⟨hs, ht⟩ := omittedEntry_control hd
  have hb : ∀ᶠ B in atTop, ∀ z, extendedError p q r (A B) z ≤
      E B z + omittedEntry B p q r z := by
    filter_upwards [hc, eventually_gt_atTop (0 : ℕ)] with B hC hB
    obtain ⟨s, C, he⟩ := hC
    intro z
    unfold extendedError extendLabels omittedEntry
    by_cases hz : z.1 ∈ Set.range (labelExponents B J) ∧ z.2 ∈ Set.range (labelExponents B J)
    · have ep (x : Option (Option J) → ℕ) (hx : x ∈ Set.range (labelExponents B J)) :
          period p q r (Classical.choose hx) = fullPeriod (primes p q r) x := by
        have eq : labelExponents B J (Classical.choose hx) = x := Classical.choose_spec hx
        rw [product_period]
        exact congrArg (fullPeriod (primes p q r)) eq
      rw [dif_pos hz, if_pos hz, add_zero, he, compressed_physical C hB,
        reduced_eq_marginal C.distinct]
      unfold marginal
      rw [Matrix.of_apply, ep _ hz.1, ep _ hz.2]
      simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, E, le_refl]
    · rw [dif_neg hz, if_neg hz, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact le_add_of_nonneg_left (abs_nonneg _)
  have he : ∀ᶠ B in atTop, Summable (extendedError p q r (A B)) := by
    filter_upwards [hE.1, hb] with B hS h
    exact Summable.of_nonneg_of_le (fun z => norm_nonneg _) h (hS.add (hs B))
  refine ⟨he, ?_⟩
  have hu := hE.2.add ht
  rw [zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards with B
    exact tsum_nonneg fun z => norm_nonneg _
  filter_upwards [he, hE.1, hb] with B hA hS h
  change _ ≤ (∑' z, E B z) + ∑' z, omittedEntry B p q r z
  rw [← hS.tsum_add (hs B)]
  exact hA.tsum_le_tsum h (hS.add (hs B))

#print axioms physical_extended_error_control
end

section
open Filter TruncatedSieveFlux TruncatedSieveFlux.ArithmeticQuantum
open scoped Topology Classical
variable {J : Type} [Fintype J] [DecidableEq J] {B n : ℕ}

/-- A finite principal section can include indices beyond the physical cutoff. -/
def errorSection (p q : ℕ) (r : J → ℕ) (A : Matrix (Labels B J) (Labels B J) ℂ)
    (e : Fin n ↪ (Option (Option J) → ℕ)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => extendLabels A (e i, e j) -
    (limitingEntry (modulus p q r) (fullPeriod (primes p q r) (e i))
      (fullPeriod (primes p q r) (e j)) : ℂ)

theorem errorSection_hermitian (p q : ℕ) (r : J → ℕ)
    {A : Matrix (Labels B J) (Labels B J) ℂ} (ha : A.IsHermitian)
    (e : Fin n ↪ (Option (Option J) → ℕ)) :
    (errorSection p q r A e).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  have he : star (extendLabels A (e j, e i)) = extendLabels A (e i, e j) := by
    by_cases hi : e i ∈ Set.range (labelExponents B J)
    · by_cases hj : e j ∈ Set.range (labelExponents B J)
      · have hh := congrArg (fun M : Matrix (Labels B J) (Labels B J) ℂ =>
          M (Classical.choose hi) (Classical.choose hj)) ha.eq
        simpa [extendLabels, hi, hj, Matrix.conjTranspose_apply] using hh
      · simp [extendLabels, hj]
    · simp [extendLabels, hi]
  simp only [errorSection, Matrix.of_apply, star_sub, he]
  simp [limitingEntry, mul_comm, max_comm]

/-- Supremum over all finite coordinate sections. Bounds below establish
boundedness whenever the absolute entry error is summable. -/
def sectionTraceSup (p q : ℕ) (r : J → ℕ)
    {A : Matrix (Labels B J) (Labels B J) ℂ} (ha : A.IsHermitian) : ℝ :=
  sSup (insert 0 {t : ℝ | ∃ (m : ℕ) (e : Fin m ↪ (Option (Option J) → ℕ)),
    t = traceNorm (errorSection_hermitian p q r ha e)})

theorem sectionTraceSup_bounds (p q : ℕ) (r : J → ℕ)
    {A : Matrix (Labels B J) (Labels B J) ℂ} (ha : A.IsHermitian)
    (hs : Summable (extendedError p q r A)) :
    0 ≤ sectionTraceSup p q r ha ∧
    sectionTraceSup p q r ha ≤ ∑' z, extendedError p q r A z := by
  let S := insert 0 {t : ℝ | ∃ (m : ℕ) (e : Fin m ↪ (Option (Option J) → ℕ)),
    t = traceNorm (errorSection_hermitian p q r ha e)}
  have hz : (0 : ℝ) ∈ S := Set.mem_insert _ _
  have hu : ∀ t ∈ S, t ≤ ∑' z, extendedError p q r A z := by
    intro t ht
    rcases Set.mem_insert_iff.mp ht with h | ⟨m, e, h⟩
    · rw [h]
      exact tsum_nonneg fun z => norm_nonneg _
    rw [h]
    refine (traceNorm_le_entry_sum (errorSection_hermitian p q r ha e)).trans ?_
    let g := fun z : Fin m × Fin m => (e z.1, e z.2)
    have hg : Function.Injective g := by
      intro x y he
      exact Prod.ext (e.injective (congrArg Prod.fst he))
        (e.injective (congrArg Prod.snd he))
    have hb := hs.sum_le_tsum (Finset.univ.image g) (fun z _ => norm_nonneg _)
    rw [Finset.sum_image hg.injOn, Fintype.sum_prod_type] at hb
    exact hb
  have hbd : BddAbove S := ⟨_, hu⟩
  have hne : S.Nonempty := ⟨0, hz⟩
  exact ⟨le_csSup hbd hz, csSup_le hne hu⟩

theorem physical_sectionTraceSup_tendsto {p q : ℕ} {r : J → ℕ}
    (hd : DistinctPrimes p q r)
    (A : ∀ B : ℕ, Matrix (Labels B J) (Labels B J) ℂ)
    (ha : ∀ B, (A B).IsHermitian)
    (hc : ∀ᶠ B in atTop, ∃ (s : Observed B) (C : Chart s p q r),
      A B = compress (frame C) (physical s)) :
    Tendsto (fun B => sectionTraceSup p q r (ha B)) atTop (𝓝 0) := by
  obtain ⟨hs, ht⟩ := physical_extended_error_control hd A hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [hs] with B hB
    exact (sectionTraceSup_bounds p q r (ha B) hB).1
  filter_upwards [hs] with B hB
  exact (sectionTraceSup_bounds p q r (ha B) hB).2

#print axioms physical_sectionTraceSup_tendsto
end

section
open Filter TruncatedSieveFlux TruncatedSieveFlux.ArithmeticQuantum
open scoped Topology Classical
variable {J : Type} [Fintype J] [DecidableEq J]

/-- The same Hilbert space at every cutoff. -/
abbrev ExponentHilbert (K : Type) := lp (fun _ : Option (Option K) → ℕ => ℂ) 2

def exponentVector (i : Option (Option J) → ℕ) : ExponentHilbert J :=
  lp.single 2 i 1

theorem exponentVector_norm (i : Option (Option J) → ℕ) : ‖exponentVector i‖ = 1 := by
  unfold exponentVector
  rw [lp.norm_single (by norm_num), norm_one]

/-- Synthesis from the matrix units of the exponent basis. -/
def kernelTerm (K : ExponentPair J → ℂ) (z : ExponentPair J) :
    ExponentHilbert J →L[ℂ] ExponentHilbert J :=
  K z • InnerProductSpace.rankOne ℂ (exponentVector z.1) (exponentVector z.2)

theorem kernelTerm_norm (K : ExponentPair J → ℂ) (z : ExponentPair J) :
    ‖kernelTerm K z‖ = ‖K z‖ := by
  rw [kernelTerm, norm_smul, InnerProductSpace.norm_rankOne,
    exponentVector_norm, exponentVector_norm, one_mul, mul_one]

def kernelOperator (K : ExponentPair J → ℂ) : ExponentHilbert J →L[ℂ] ExponentHilbert J :=
  ∑' z, kernelTerm K z

def limitKernel (p q : ℕ) (r : J → ℕ) (z : ExponentPair J) : ℂ :=
  limitingEntry (modulus p q r) (fullPeriod (primes p q r) z.1)
    (fullPeriod (primes p q r) z.2)

/-- The absolute cost of the rank-one decomposition tends to zero.
Both operator series converge absolutely for all sufficiently large cutoffs. -/
theorem physical_rankOne_control {p q : ℕ} {r : J → ℕ}
    (hd : DistinctPrimes p q r)
    (A : ∀ B : ℕ, Matrix (Labels B J) (Labels B J) ℂ)
    (hc : ∀ᶠ B in atTop, ∃ (s : Observed B) (C : Chart s p q r),
      A B = compress (frame C) (physical s)) :
    Summable (fun z => ‖kernelTerm (limitKernel p q r) z‖) ∧
    (∀ᶠ B in atTop, Summable (fun z => ‖kernelTerm (extendLabels (A B)) z‖)) ∧
    Tendsto (fun B => ∑' z, ‖kernelTerm (extendLabels (A B) - limitKernel p q r) z‖)
      atTop (𝓝 0) ∧
    Tendsto (fun B => kernelOperator (extendLabels (A B))) atTop
      (𝓝 (kernelOperator (limitKernel p q r))) := by
  have hQ : 0 < modulus p q r := by
    rw [product_modulus]
    exact Finset.prod_pos fun i _ => (hd.prime i).pos
  have hl : Summable (fun z => ‖kernelTerm (limitKernel p q r) z‖) := by
    simp only [kernelTerm_norm, limitKernel, Complex.norm_real, Real.norm_eq_abs]
    exact (fullPeriod_limit_and_error (primes p q r) (fun i => (hd.prime i).one_lt) _ hQ).1
  obtain ⟨hs, ht⟩ := physical_extended_error_control hd A hc
  let D := fun B => extendLabels (A B) - limitKernel p q r
  have hn (B z) : ‖kernelTerm (D B) z‖ = extendedError p q r (A B) z := by
    rw [kernelTerm_norm]
    rfl
  have hdif (B z) : kernelTerm (D B) z =
      kernelTerm (extendLabels (A B)) z - kernelTerm (limitKernel p q r) z := by
    simp only [D, kernelTerm, Pi.sub_apply, sub_smul]
  have hA : ∀ᶠ B in atTop, Summable (fun z => ‖kernelTerm (extendLabels (A B)) z‖) := by
    filter_upwards [hs] with B hB
    refine Summable.of_nonneg_of_le (fun z => norm_nonneg _) ?_ (hB.add hl)
    intro z
    rw [← hn B z, hdif]
    simpa only [sub_add_cancel] using norm_add_le
      (kernelTerm (extendLabels (A B)) z - kernelTerm (limitKernel p q r) z)
      (kernelTerm (limitKernel p q r) z)
  refine ⟨hl, hA, ?_, ?_⟩
  · change Tendsto (fun B => ∑' z, ‖kernelTerm (D B) z‖) atTop (𝓝 0)
    simp only [hn]
    exact ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun _ => norm_nonneg _
  filter_upwards [hs, hA] with B hB hAB
  unfold kernelOperator
  rw [← hAB.of_norm.tsum_sub hl.of_norm]
  have hds : Summable (fun z => ‖kernelTerm (D B) z‖) := by
    simp only [hn]
    exact hB
  simp only [← hdif]
  simpa only [hn] using norm_tsum_le_tsum_norm hds

#print axioms physical_rankOne_control
end

section
open Filter TruncatedSieveFlux TruncatedSieveFlux.ArithmeticQuantum
open scoped Topology Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Costs of all absolutely summable rank-one representations, with no
prescribed basis. Nonemptiness witnesses nuclearity. -/
def nuclearCosts (T : H →L[ℂ] H) : Set ℝ :=
  {c | ∃ (I : Type) (a : I → ℂ) (u v : I → H),
    Summable (fun i => ‖a i • InnerProductSpace.rankOne ℂ (u i) (v i)‖) ∧
    T = ∑' i, a i • InnerProductSpace.rankOne ℂ (u i) (v i) ∧
    c = ∑' i, ‖a i • InnerProductSpace.rankOne ℂ (u i) (v i)‖}

/-- Nuclear definition of the Hilbert-space trace norm. Use only on
operators with a nonempty cost set. -/
def nuclearNorm (T : H →L[ℂ] H) : ℝ := sInf (nuclearCosts T)

theorem nuclearNorm_bounds {T : H →L[ℂ] H} {c : ℝ} (hc : c ∈ nuclearCosts T) :
    ‖T‖ ≤ nuclearNorm T ∧ nuclearNorm T ≤ c := by
  have lower : ∀ d ∈ nuclearCosts T, ‖T‖ ≤ d := by
    rintro d ⟨I, a, u, v, hs, ht, hd⟩
    rw [ht, hd]
    exact norm_tsum_le_tsum_norm hs
  have hb : BddBelow (nuclearCosts T) := ⟨‖T‖, lower⟩
  exact ⟨le_csInf ⟨c, hc⟩ lower, csInf_le hb hc⟩

variable {J : Type} [Fintype J] [DecidableEq J]

theorem kernelCost_mem (K : ExponentPair J → ℂ)
    (hs : Summable (fun z => ‖kernelTerm K z‖)) :
    (∑' z, ‖kernelTerm K z‖) ∈ nuclearCosts (kernelOperator K) := by
  exact ⟨ExponentPair J, K, (fun z => exponentVector z.1),
    (fun z => exponentVector z.2), hs, rfl, rfl⟩

/-- Nuclearity of the limit, eventual nuclearity of the physical operators
and their differences, and convergence in nuclear norm on the fixed space. -/
theorem physical_nuclearNorm_tendsto {p q : ℕ} {r : J → ℕ}
    (hd : DistinctPrimes p q r)
    (A : ∀ B : ℕ, Matrix (Labels B J) (Labels B J) ℂ)
    (hc : ∀ᶠ B in atTop, ∃ (s : Observed B) (C : Chart s p q r),
      A B = compress (frame C) (physical s)) :
    (nuclearCosts (kernelOperator (limitKernel p q r))).Nonempty ∧
    (∀ᶠ B in atTop,
      (nuclearCosts (kernelOperator (extendLabels (A B)))).Nonempty ∧
      (nuclearCosts (kernelOperator (extendLabels (A B)) -
        kernelOperator (limitKernel p q r))).Nonempty) ∧
    Tendsto (fun B => nuclearNorm (kernelOperator (extendLabels (A B)) -
      kernelOperator (limitKernel p q r))) atTop (𝓝 0) := by
  obtain ⟨hl, ha, ht, _⟩ := physical_rankOne_control hd A hc
  let D := fun B => extendLabels (A B) - limitKernel p q r
  let T := fun B => kernelOperator (extendLabels (A B)) - kernelOperator (limitKernel p q r)
  have hw : ∀ᶠ B in atTop, (∑' z, ‖kernelTerm (D B) z‖) ∈ nuclearCosts (T B) := by
    filter_upwards [ha, (physical_extended_error_control hd A hc).1] with B hA hE
    have he : T B = kernelOperator (D B) := by
      unfold T kernelOperator
      rw [← hA.of_norm.tsum_sub hl.of_norm]
      simp only [D, kernelTerm, Pi.sub_apply, sub_smul]
    rw [he]
    apply kernelCost_mem
    simp only [kernelTerm_norm]
    exact hE
  refine ⟨⟨_, kernelCost_mem _ hl⟩, ?_, ?_⟩
  · filter_upwards [ha, hw] with B hA hB
    exact ⟨⟨_, kernelCost_mem _ hA⟩, ⟨_, hB⟩⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [hw] with B hB
    exact (norm_nonneg _).trans (nuclearNorm_bounds hB).1
  filter_upwards [hw] with B hB
  exact (nuclearNorm_bounds hB).2

#print axioms physical_nuclearNorm_tendsto
end

section
open TruncatedSieveFlux TruncatedSieveFlux.ArithmeticQuantum

/-- Positive amplitude associated with a period in the limiting kernel. -/
def limitAmplitude (Q m : ℕ) : ℝ :=
  Real.sqrt (∏ p ∈ Q.primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) *
    Real.sqrt (m.totient : ℝ) / (m : ℝ)

theorem limitAmplitude_pos (Q m : ℕ) (hm : 0 < m) : 0 < limitAmplitude Q m := by
  have hc : 0 < ∏ p ∈ Q.primeFactors, ((p : ℝ) / ((p : ℝ) + 1)) := by
    refine Finset.prod_pos ?_
    intro p hp
    have hp' := (Nat.prime_of_mem_primeFactors hp).pos
    positivity
  have ht := Nat.totient_pos.mpr hm
  unfold limitAmplitude
  positivity

theorem limitAmplitude_factor_ordered (Q m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    limitingEntry Q m n = limitAmplitude Q m * limitAmplitude Q n *
      Real.exp (-|Real.log (m : ℝ) - Real.log (n : ℝ)|) := by
  have hn := hm.trans_le hmn
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hl := Real.log_le_log hm' (show (m : ℝ) ≤ n by exact_mod_cast hmn)
  have hc : 0 ≤ ∏ p ∈ Q.primeFactors, ((p : ℝ) / ((p : ℝ) + 1)) := by
    exact Finset.prod_nonneg fun p _ => by positivity
  rw [abs_of_nonpos (sub_nonpos.mpr hl), neg_neg, Real.exp_sub,
    Real.exp_log hm', Real.exp_log hn']
  unfold limitingEntry limitAmplitude
  rw [max_eq_right hmn, Real.sqrt_mul (by positivity : 0 ≤ (m.totient : ℝ))]
  conv_lhs => rw [← Real.sq_sqrt hc]
  field_simp <;> ring

/-- The radial factor is the characteristic function needed for a shared phase. -/
theorem limitingEntry_radial (Q m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    limitingEntry Q m n = limitAmplitude Q m * limitAmplitude Q n *
      Real.exp (-|Real.log (m : ℝ) - Real.log (n : ℝ)|) := by
  rcases le_total m n with h | h
  · exact limitAmplitude_factor_ordered Q m n hm h
  have he : limitingEntry Q m n = limitingEntry Q n m := by
    simp [limitingEntry, mul_comm, max_comm]
  rw [he, limitAmplitude_factor_ordered Q n m hn h, abs_sub_comm,
    mul_comm (limitAmplitude Q n) (limitAmplitude Q m)]

theorem limitingEntry_diagonal (Q m : ℕ) (hm : 0 < m) :
    limitingEntry Q m m = limitAmplitude Q m ^ 2 := by
  rw [limitingEntry_radial Q m m hm hm, sub_self, abs_zero, neg_zero,
    Real.exp_zero, mul_one, sq]

theorem limitingEntry_normalized (Q m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    limitingEntry Q m n / Real.sqrt (limitingEntry Q m m * limitingEntry Q n n) =
      Real.exp (-|Real.log (m : ℝ) - Real.log (n : ℝ)|) := by
  have hp := mul_pos (limitAmplitude_pos Q m hm) (limitAmplitude_pos Q n hn)
  rw [limitingEntry_diagonal Q m hm, limitingEntry_diagonal Q n hn,
    ← mul_pow, Real.sqrt_sq hp.le, limitingEntry_radial Q m n hm hn]
  exact mul_div_cancel_left₀ _ hp.ne'

#print axioms limitingEntry_radial
#print axioms limitingEntry_normalized
end

section
open TruncatedSieveFlux TruncatedSieveFlux.ArithmeticQuantum
variable {I : Type} {P : I → ℕ}

/-- The local amplitude includes the zero exponent, where the totient is one. -/
def localAmplitude (p j : ℕ) : ℝ :=
  Real.sqrt ((p : ℝ) / ((p : ℝ) + 1)) * Real.sqrt ((p ^ j).totient : ℝ) /
    ((p ^ j : ℕ) : ℝ)

theorem primeFactors_of_registers (hp : ∀ i, (P i).Prime) (s : Finset I) :
    (∏ i ∈ s, P i).primeFactors = s.image P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hpos : 0 < ∏ j ∈ s, P j := Finset.prod_pos fun j _ => (hp j).pos
    rw [Finset.prod_insert hi, Nat.primeFactors_mul (hp i).ne_zero hpos.ne',
      (hp i).primeFactors, ih, Finset.image_insert]
    simp

theorem limitAmplitude_product (hp : ∀ i, (P i).Prime) (hinj : Function.Injective P)
    (x : I → ℕ) (s : Finset I) :
    limitAmplitude (∏ i ∈ s, P i) (∏ i ∈ s, P i ^ x i) =
      ∏ i ∈ s, localAmplitude (P i) (x i) := by
  classical
  unfold limitAmplitude
  rw [primeFactors_of_registers hp, Finset.prod_image hinj.injOn]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hc : (P i ^ x i).Coprime (∏ j ∈ s, P j ^ x j) := by
      rw [Nat.coprime_prod_right_iff]
      intro j hj
      have hne : P i ≠ P j := fun h => hi ((hinj h).symm ▸ hj)
      exact ((Nat.coprime_primes (hp i) (hp j)).mpr hne).pow _ _
    simp only [Finset.prod_insert hi]
    rw [Nat.totient_mul hc, Nat.cast_mul, Nat.cast_mul, ← ih]
    unfold localAmplitude
    rw [Real.sqrt_mul (by positivity : 0 ≤ (P i : ℝ) / ((P i : ℝ) + 1)),
      Real.sqrt_mul (by positivity : 0 ≤ ((P i ^ x i).totient : ℝ))]
    rw [div_mul_div_comm]
    ring

theorem limitAmplitude_registers {J : Type} [Fintype J] {p q : ℕ} {r : J → ℕ}
    (hd : DistinctPrimes p q r) (x : Option (Option J) → ℕ) :
    limitAmplitude (modulus p q r) (fullPeriod (primes p q r) x) =
      ∏ i, localAmplitude (primes p q r i) (x i) := by
  rw [product_modulus]
  exact limitAmplitude_product hd.prime hd.inj x Finset.univ

#print axioms limitAmplitude_registers
end

section

theorem localAmplitude_sq_zero (p : ℕ) :
    localAmplitude p 0 ^ 2 = (p : ℝ) / (p + 1) := by
  simpa [localAmplitude] using
    Real.sq_sqrt (show 0 ≤ (p : ℝ) / (p + 1) by positivity)

/-- Above the vacuum the probability weights form a geometric progression. -/
theorem localAmplitude_sq_succ {p : ℕ} (hp : p.Prime) (j : ℕ) :
    localAmplitude p (j + 1) ^ 2 =
      ((p : ℝ) - 1) / ((p + 1) * (p : ℝ)) * ((p : ℝ)⁻¹) ^ j := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  unfold localAmplitude
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_sub hp.one_lt.le,
    Nat.cast_one, Nat.cast_pow, Nat.cast_pow, pow_succ (p : ℝ) j, inv_pow]
  field_simp <;> ring

theorem localAmplitude_normalized {p : ℕ} (hp : p.Prime) :
    HasSum (fun j : ℕ => localAmplitude p j ^ 2) 1 := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : 0 < (p : ℝ) := by linarith
  have hi : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hg := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ (p : ℝ)⁻¹) hi).mul_left
    (((p : ℝ) - 1) / ((p + 1) * (p : ℝ)))
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, localAmplitude_sq_zero]
  simp only [localAmplitude_sq_succ hp]
  have he : 1 - (p : ℝ) / (p + 1) =
      ((p : ℝ) - 1) / ((p + 1) * (p : ℝ)) * (1 - (p : ℝ)⁻¹)⁻¹ := by
    rw [← div_eq_mul_inv, eq_div_iff (sub_pos.mpr hi).ne']
    field_simp <;> ring
  rw [he]
  exact hg

/-- All registers will use the same real phase parameter t. -/
def localPhaseCoeff (p : ℕ) (t : ℝ) (j : ℕ) : ℂ :=
  (localAmplitude p j : ℂ) * Complex.exp (↑(t * j * Real.log (p : ℝ)) * Complex.I)

theorem localPhaseCoeff_normalized {p : ℕ} (hp : p.Prime) (t : ℝ) :
    HasSum (fun j : ℕ => ‖localPhaseCoeff p t j‖ ^ 2) 1 := by
  simp only [localPhaseCoeff, norm_mul, Complex.norm_exp_ofReal_mul_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact localAmplitude_normalized hp

#print axioms localPhaseCoeff_normalized
end

section
open TruncatedSieveFlux TruncatedSieveFlux.ArithmeticQuantum
open scoped ComplexConjugate
variable {J : Type} [Fintype J] {p q : ℕ} {r : J → ℕ}

/-- A single phase parameter is shared by every prime register. -/
def sharedPhaseCoeff (p q : ℕ) (r : J → ℕ) (t : ℝ) (x : Option (Option J) → ℕ) : ℂ :=
  ∏ i, localPhaseCoeff (primes p q r i) t (x i)

theorem log_fullPeriod {I : Type} [Fintype I] (P : I → ℕ)
    (hp : ∀ i, 0 < P i) (x : I → ℕ) :
    Real.log (fullPeriod P x : ℝ) = ∑ i, (x i : ℝ) * Real.log (P i : ℝ) := by
  simp only [fullPeriod, Nat.cast_prod, Nat.cast_pow]
  rw [Real.log_prod]
  · simp only [Real.log_pow]
  · intro i _
    exact pow_ne_zero _ (by exact_mod_cast (hp i).ne')

theorem sharedPhaseCoeff_eq (hd : DistinctPrimes p q r) (t : ℝ)
    (x : Option (Option J) → ℕ) :
    sharedPhaseCoeff p q r t x =
      (limitAmplitude (modulus p q r) (fullPeriod (primes p q r) x) : ℂ) *
        Complex.exp (↑(t * Real.log (fullPeriod (primes p q r) x : ℝ)) * Complex.I) := by
  unfold sharedPhaseCoeff localPhaseCoeff
  rw [Finset.prod_mul_distrib, limitAmplitude_registers hd, Complex.ofReal_prod,
    log_fullPeriod _ (fun i => (hd.prime i).pos), Finset.mul_sum,
    Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp only [mul_assoc]

/-- The off-diagonal phase depends only on the signed log difference.
This is the frequency at which to evaluate the common characteristic function. -/
theorem sharedPhaseCoeff_pair (hd : DistinctPrimes p q r) (t : ℝ)
    (x y : Option (Option J) → ℕ) :
    sharedPhaseCoeff p q r t x * conj (sharedPhaseCoeff p q r t y) =
      (limitAmplitude (modulus p q r) (fullPeriod (primes p q r) x) : ℂ) *
      (limitAmplitude (modulus p q r) (fullPeriod (primes p q r) y) : ℂ) *
      Complex.exp (↑(t * (Real.log (fullPeriod (primes p q r) x : ℝ) -
        Real.log (fullPeriod (primes p q r) y : ℝ))) * Complex.I) := by
  rw [sharedPhaseCoeff_eq hd, sharedPhaseCoeff_eq hd, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have he (a b : ℝ) : (↑(t * (a - b)) : ℂ) * Complex.I =
      ↑(t * a) * Complex.I + ↑(t * b) * (-Complex.I) := by
    push_cast
    ring
  rw [he, Complex.exp_add]
  ring

#print axioms sharedPhaseCoeff_eq
#print axioms sharedPhaseCoeff_pair
end

section
open MeasureTheory Set TruncatedSieveFlux TruncatedSieveFlux.ArithmeticQuantum
open scoped ComplexConjugate

/-- The probability-law input needed for the common phase average. -/
def radialPhaseLaw (μ : Measure ℝ) : Prop :=
  ∀ u : ℝ, (∫ t : ℝ, Complex.exp (↑(t * u) * Complex.I) ∂μ) =
    (Real.exp (-|u|) : ℂ)

theorem sharedPhase_average {J : Type} [Fintype J] {p q : ℕ} {r : J → ℕ}
    (hd : DistinctPrimes p q r) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : radialPhaseLaw μ) (x y : Option (Option J) → ℕ) :
    (∫ t : ℝ, sharedPhaseCoeff p q r t x * conj (sharedPhaseCoeff p q r t y) ∂μ) =
      limitKernel p q r (x, y) := by
  simp_rw [sharedPhaseCoeff_pair hd]
  unfold radialPhaseLaw at hμ
  rw [integral_const_mul, hμ _]
  have hp := fullPeriod_pos (primes p q r) (fun i => (hd.prime i).one_lt)
  change _ = (limitingEntry (modulus p q r) (fullPeriod (primes p q r) x)
    (fullPeriod (primes p q r) y) : ℂ)
  rw [limitingEntry_radial _ _ _ (hp x) (hp y), Complex.ofReal_mul, Complex.ofReal_mul]

/-- Unscaled Fourier integral of the radial profile, split at the origin. -/
theorem radial_fourier_integral (u : ℝ) :
    (∫ x : ℝ, Complex.exp (↑(x * u) * Complex.I) * (Real.exp (-|x|) : ℂ)) =
      2 / (1 + (u : ℂ)^2) := by
  let a : ℂ := 1 + u * Complex.I
  let b : ℂ := -1 + u * Complex.I
  have ha : 0 < a.re := by simp [a]
  have hb : b.re < 0 := by simp [b]
  let f := fun x : ℝ => Complex.exp (↑(x * u) * Complex.I) * (Real.exp (-|x|) : ℂ)
  have hl : EqOn f (fun x : ℝ => Complex.exp (a * x)) (Iic 0) := by
    intro x hx
    unfold f a
    rw [abs_of_nonpos (show x ≤ 0 from hx), neg_neg, Complex.ofReal_exp,
      ← Complex.exp_add]
    push_cast
    congr 1
    ring
  have hr : EqOn f (fun x : ℝ => Complex.exp (b * x)) (Ioi 0) := by
    intro x hx
    unfold f b
    rw [abs_of_pos (show 0 < x from hx), Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  have il : IntegrableOn f (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic ha 0).congr_fun hl.symm measurableSet_Iic
  have ir : IntegrableOn f (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi hb 0).congr_fun hr.symm measurableSet_Ioi
  have hd : Disjoint (Iic (0 : ℝ)) (Ioi 0) := Set.disjoint_left.mpr
    (fun _ hx hy => not_lt_of_ge hx hy)
  have hu := setIntegral_union hd measurableSet_Ioi il ir
  rw [Iic_union_Ioi, setIntegral_univ, setIntegral_congr_fun measurableSet_Iic hl,
    setIntegral_congr_fun measurableSet_Ioi hr, integral_exp_mul_complex_Iic ha,
    integral_exp_mul_complex_Ioi hb] at hu
  change (∫ x, f x) = _
  rw [hu]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  have hc : 1 + (u : ℂ)^2 = -(a * b) := by
    unfold a b
    linear_combination (u : ℂ)^2 * Complex.I_sq
  rw [hc]
  field_simp
  unfold a b
  ring

#print axioms sharedPhase_average
#print axioms radial_fourier_integral
end

section
open MeasureTheory ProbabilityTheory
open scoped FourierTransform Real ComplexConjugate

/-- Scaling by 2π matches Mathlib's Fourier convention. -/
def scaledRadial (x : ℝ) : ℂ := Real.exp (-|2 * π * x|)

theorem scaledRadial_integrable : Integrable scaledRadial := by
  have hi : Integrable (fun x : ℝ => (Real.exp (-|x|) : ℂ)) := by
    apply Integrable.of_integral_ne_zero
    have h := radial_fourier_integral 0
    simp at h
    simpa only [Complex.ofReal_exp, Complex.ofReal_neg, h] using (show (2 : ℂ) ≠ 0 by norm_num)
  exact (integrable_comp_mul_left_iff (fun x : ℝ => (Real.exp (-|x|) : ℂ)) (show 2 * π ≠ 0 by positivity)).2 hi

theorem scaledRadial_fourier (w : ℝ) :
    𝓕 scaledRadial w = (cauchyPDFReal 0 1 w : ℂ) := by
  let g := fun x : ℝ => Complex.exp (↑(x * -w) * Complex.I) * (Real.exp (-|x|) : ℂ)
  rw [Real.fourier_real_eq_integral_exp_smul]
  have he (v : ℝ) : -2 * π * v * w = 2 * π * v * -w := by ring
  simp only [he, smul_eq_mul, scaledRadial]
  change (∫ v : ℝ, g (2 * π * v)) = _
  rw [Measure.integral_comp_mul_left, abs_of_pos (by positivity : 0 < (2 * π)⁻¹)]
  unfold g
  rw [radial_fourier_integral, Complex.real_smul, cauchyPDFReal_def]
  simp only [NNReal.coe_one, sub_zero, one_pow, mul_one]
  push_cast
  simp only [neg_sq, _root_.mul_inv_rev, div_eq_mul_inv]
  ring

theorem standardCauchy_radialPhaseLaw : radialPhaseLaw (cauchyMeasure 0 1) := by
  intro u
  have hF : Integrable (𝓕 scaledRadial) := by
    simp_rw [show 𝓕 scaledRadial = fun w => (cauchyPDFReal 0 1 w : ℂ) from
      funext scaledRadial_fourier]
    exact (integrable_cauchyPDFReal 0 (γ := 1)).ofReal
  have hc : Continuous scaledRadial := by unfold scaledRadial; fun_prop
  have hi := scaledRadial_integrable.fourierInv_fourier_eq hF
    (hc.continuousAt (x := u / (2 * π)))
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hi
  have hp : 2 * π ≠ 0 := by positivity
  have he (t : ℝ) : -2 * π * t * -(u / (2 * π)) = t * u := by
    field_simp
  have hv : scaledRadial (u / (2 * π)) = (Real.exp (-|u|) : ℂ) := by
    unfold scaledRadial
    rw [show 2 * π * (u / (2 * π)) = u by field_simp]
  rw [hv] at hi
  simp only [he, scaledRadial_fourier, smul_eq_mul] at hi
  rw [cauchyMeasure_of_scale_ne_zero 0 (one_ne_zero),
    integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF 0 1)
      (Filter.Eventually.of_forall fun x => by rw [cauchyPDF_def]; exact ENNReal.ofReal_lt_top)]
  refine Eq.trans (integral_congr_ae ?_) hi
  filter_upwards with x
  rw [cauchyPDF_def, ENNReal.toReal_ofReal (cauchyPDF_pos 0 one_ne_zero x).le,
    Complex.real_smul, mul_comm]

theorem standardCauchy_sharedPhase_average {J : Type} [Fintype J] {p q : ℕ} {r : J → ℕ}
    (hd : DistinctPrimes p q r) (x y : Option (Option J) → ℕ) :
    (∫ t : ℝ, sharedPhaseCoeff p q r t x * conj (sharedPhaseCoeff p q r t y)
      ∂cauchyMeasure 0 1) = limitKernel p q r (x, y) :=
  sharedPhase_average hd standardCauchy_radialPhaseLaw x y

#print axioms standardCauchy_sharedPhase_average
end

section
open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate
variable {J K : Type} [Fintype J] [Fintype K] {p q : ℕ} {r : J → ℕ}

/-- Sample any finite list of entries of a single product projector. -/
def phaseSample (p q : ℕ) (r : J → ℕ) (z : K → ExponentPair J) (t : ℝ) (i : K) : ℂ :=
  sharedPhaseCoeff p q r t (z i).1 * conj (sharedPhaseCoeff p q r t (z i).2)

theorem phaseSample_integrable (hd : DistinctPrimes p q r) (z : K → ExponentPair J) :
    Integrable (phaseSample p q r z) (cauchyMeasure 0 1) := by
  let F := phaseSample p q r z
  have hc : Continuous F := by
    apply continuous_pi
    intro i
    simp only [F, phaseSample, sharedPhaseCoeff_pair hd]
    fun_prop
  refine (integrable_const ‖F 0‖).mono' hc.aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro t
  change ‖F t‖ ≤ ‖F 0‖
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg (F 0))).2
  intro i
  have he : ‖F t i‖ = ‖F 0 i‖ := by
    simp only [F, phaseSample, sharedPhaseCoeff_pair hd, norm_mul,
      Complex.norm_exp_ofReal_mul_I]
  rw [he]
  exact norm_le_pi_norm (F 0) i

/-- The same finite mixture approximates every selected entry at once. -/
theorem finite_phase_mixture (hd : DistinctPrimes p q r) (z : K → ExponentPair J)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ convexHull ℝ (Set.range (phaseSample p q r z)),
      ∀ i, ‖limitKernel p q r (z i) - v i‖ < ε := by
  let F := phaseSample p q r z
  have hi : Integrable F (cauchyMeasure 0 1) := phaseSample_integrable hd z
  have hm : (∫ t, F t ∂cauchyMeasure 0 1) ∈ closure (convexHull ℝ (Set.range F)) := by
    refine (convex_convexHull ℝ (Set.range F)).closure.integral_mem
      isClosed_closure ?_ hi
    exact Filter.Eventually.of_forall fun t =>
      subset_closure (subset_convexHull ℝ (Set.range F) (Set.mem_range_self t))
  have he : (∫ t, F t ∂cauchyMeasure 0 1) = fun i => limitKernel p q r (z i) := by
    funext i
    let L : (K → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj i
    change L (∫ t, F t ∂cauchyMeasure 0 1) = _
    rw [← L.integral_comp_comm hi]
    exact standardCauchy_sharedPhase_average hd (z i).1 (z i).2
  rw [he] at hm
  obtain ⟨v, hv, hdist⟩ := Metric.mem_closure_iff.mp hm ε hε
  refine ⟨v, hv, fun i => ?_⟩
  rw [dist_eq_norm] at hdist
  exact lt_of_le_of_lt (norm_le_pi_norm ((fun j => limitKernel p q r (z j)) - v) i) hdist

#print axioms finite_phase_mixture
end

section
open Filter TruncatedSieveFlux TruncatedSieveFlux.ArithmeticQuantum
open scoped Topology ComplexConjugate
variable {J : Type} [Fintype J] {p q : ℕ} {r : J → ℕ}

def phaseKernel (p q : ℕ) (r : J → ℕ) (t : ℝ) (z : ExponentPair J) : ℂ :=
  sharedPhaseCoeff p q r t z.1 * conj (sharedPhaseCoeff p q r t z.2)

def phaseEnvelope (p q : ℕ) (r : J → ℕ) (z : ExponentPair J) : ℝ :=
  limitAmplitude (modulus p q r) (fullPeriod (primes p q r) z.1) *
  limitAmplitude (modulus p q r) (fullPeriod (primes p q r) z.2)

private theorem amplitude_sqrt_bound (c : ℝ) (hc : 0 ≤ c) (m : ℕ) (hm : 0 < m) :
    c * Real.sqrt (m.totient : ℝ) / (m : ℝ) ≤ c * (Real.sqrt (m : ℝ))⁻¹ := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have ht := Real.sqrt_le_sqrt (show (m.totient : ℝ) ≤ m by exact_mod_cast Nat.totient_le m)
  rw [div_le_iff₀ hm', mul_assoc]
  refine mul_le_mul_of_nonneg_left (ht.trans ?_) hc
  rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.mpr hm'), Real.mul_self_sqrt hm'.le]

set_option maxHeartbeats 600000 in
theorem limitAmplitude_summable {I : Type} [Fintype I] (P : I → ℕ)
    (hp : ∀ i, 1 < P i) (Q : ℕ) :
    Summable (fun x => limitAmplitude Q (fullPeriod P x)) := by
  let c := Real.sqrt (∏ k ∈ Q.primeFactors, ((k : ℝ) / ((k : ℝ) + 1)))
  have hb (m : ℕ) (hm : 0 < m) :
      limitAmplitude Q m ≤ c * (Real.sqrt (m : ℝ))⁻¹ := by
    unfold limitAmplitude
    exact amplitude_sqrt_bound c (Real.sqrt_nonneg _) m hm
  exact Summable.of_nonneg_of_le
    (fun x => (limitAmplitude_pos Q (fullPeriod P x) (fullPeriod_pos P hp x)).le)
    (fun x => hb (fullPeriod P x) (fullPeriod_pos P hp x))
    ((fullPeriod_summable P hp).mul_left c)

private theorem amplitude_pair_summable {I : Type} [Fintype I] (P : I → ℕ)
    (hp : ∀ i, 1 < P i) (Q : ℕ) :
    Summable (fun z : (I → ℕ) × (I → ℕ) =>
      limitAmplitude Q (fullPeriod P z.1) * limitAmplitude Q (fullPeriod P z.2)) := by
  let a : (I → ℕ) → ℝ := fun x => limitAmplitude Q (fullPeriod P x)
  have hs : Summable a := limitAmplitude_summable P hp Q
  have ha : 0 ≤ a := by
    intro x
    exact (limitAmplitude_pos Q (fullPeriod P x) (fullPeriod_pos P hp x)).le
  have hpair : Summable (fun z : (I → ℕ) × (I → ℕ) => a z.1 * a z.2) :=
    hs.mul_of_nonneg hs ha ha
  exact hpair

set_option maxHeartbeats 800000 in
theorem phaseEnvelope_summable (hd : DistinctPrimes p q r) :
    Summable (phaseEnvelope p q r) := by
  unfold phaseEnvelope
  exact amplitude_pair_summable (primes p q r) (fun i => (hd.prime i).one_lt)
    (modulus p q r)

theorem phaseMixture_bound (hd : DistinctPrimes p q r) {v : ExponentPair J → ℂ}
    (hv : v ∈ convexHull ℝ (Set.range (phaseKernel p q r))) (z : ExponentPair J) :
    ‖v z‖ ≤ phaseEnvelope p q r z := by
  let S := {w : ExponentPair J → ℂ | ‖w z‖ ≤ phaseEnvelope p q r z}
  have hc : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    change ‖a • x z + b • y z‖ ≤ phaseEnvelope p q r z
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    change ‖x z‖ ≤ phaseEnvelope p q r z at hx
    change ‖y z‖ ≤ phaseEnvelope p q r z at hy
    have h := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    rwa [← add_mul, hab, one_mul] at h
  have hi : Set.range (phaseKernel p q r) ⊆ S := by
    rintro _ ⟨t, rfl⟩
    change ‖phaseKernel p q r t z‖ ≤ phaseEnvelope p q r z
    have hp := fullPeriod_pos (primes p q r) (fun i => (hd.prime i).one_lt)
    simp only [phaseKernel, sharedPhaseCoeff_pair hd, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (limitAmplitude_pos (modulus p q r) _ (hp z.1)).le,
      Real.norm_of_nonneg (limitAmplitude_pos (modulus p q r) _ (hp z.2)).le,
      phaseEnvelope, le_refl]
  exact convexHull_min hi hc hv

#print axioms phaseEnvelope_summable
#print axioms phaseMixture_bound
end

section
open Filter TruncatedSieveFlux TruncatedSieveFlux.ArithmeticQuantum
open scoped Topology
variable {J : Type} [Fintype J] {p q : ℕ} {r : J → ℕ}

/-- Lift the finite approximation without changing its convex weights. -/
theorem lift_phase_mixture (hd : DistinctPrimes p q r) {K : Type} [Fintype K]
    (z : K → ExponentPair J) {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ convexHull ℝ (Set.range (phaseKernel p q r)),
      ∀ i, ‖limitKernel p q r (z i) - v (z i)‖ < ε := by
  let L : (ExponentPair J → ℂ) →ₗ[ℝ] (K → ℂ) :=
    { toFun := fun v i => v (z i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let S := Set.range (phaseKernel p q r)
  have hi : Set.range (phaseSample p q r z) ⊆ L '' (convexHull ℝ S) := by
    rintro _ ⟨t, rfl⟩
    exact ⟨phaseKernel p q r t, subset_convexHull ℝ S (Set.mem_range_self t), rfl⟩
  obtain ⟨w, hw, he⟩ := finite_phase_mixture hd z hε
  obtain ⟨v, hv, rfl⟩ := convexHull_min hi ((convex_convexHull ℝ S).linear_image L) hw
  exact ⟨v, hv, he⟩

/-- Exhaust the exponent pairs by the growing boxes of physical labels. -/
theorem phaseMixture_pointwise (hd : DistinctPrimes p q r) :
    ∃ v : ℕ → ExponentPair J → ℂ,
      (∀ B, v B ∈ convexHull ℝ (Set.range (phaseKernel p q r))) ∧
      ∀ z, Tendsto (fun B => v B z) atTop (𝓝 (limitKernel p q r z)) := by
  classical
  let box := fun (B : ℕ) (u : Labels B J × Labels B J) =>
    (labelExponents B J u.1, labelExponents B J u.2)
  choose v hv he using fun B : ℕ =>
    lift_phase_mixture hd (box B) (show 0 < 1 / ((B : ℝ) + 1) by positivity)
  refine ⟨v, hv, fun z => ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_
  · exact Eventually.of_forall fun _ => norm_nonneg _
  filter_upwards [eventually_labelExponents z.1, eventually_labelExponents z.2]
    with B hx hy
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy⟩ := hy
  have hz : box B (x, y) = z := Prod.ext hx hy
  have h := he B (x, y)
  rw [hz, norm_sub_rev] at h
  exact h.le

/-- The approximants are finite mixtures of full kernels. The total
absolute error includes every pair, even outside the approximating box. -/
theorem phaseMixture_absolute_error (hd : DistinctPrimes p q r) :
    ∃ v : ℕ → ExponentPair J → ℂ,
      (∀ B, v B ∈ convexHull ℝ (Set.range (phaseKernel p q r))) ∧
      (∀ B, Summable (fun z => ‖v B z - limitKernel p q r z‖)) ∧
      Tendsto (fun B => ∑' z, ‖v B z - limitKernel p q r z‖) atTop (𝓝 0) := by
  obtain ⟨v, hv, ht⟩ := phaseMixture_pointwise hd
  have hs := phaseEnvelope_summable hd
  have hb (B z) := phaseMixture_bound hd (hv B) z
  have hl (z) : ‖limitKernel p q r z‖ ≤ phaseEnvelope p q r z :=
    le_of_tendsto (ht z).norm (Eventually.of_forall fun B => hb B z)
  have hm (B z) : ‖‖v B z - limitKernel p q r z‖‖ ≤
      phaseEnvelope p q r z + phaseEnvelope p q r z := by
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add (hb B z) (hl z))
  refine ⟨v, hv, fun B => Summable.of_norm_bounded (hs.add hs) (hm B), ?_⟩
  have hr := tendsto_tsum_of_dominated_convergence
    (f := fun B z => ‖v B z - limitKernel p q r z‖) (g := fun _ => (0 : ℝ))
    (hs.add hs) (fun z => tendsto_iff_norm_sub_tendsto_zero.mp (ht z))
    (Eventually.of_forall hm)
  simpa only [tsum_zero] using hr

#print axioms phaseMixture_absolute_error
end

section
open Filter TruncatedSieveFlux TruncatedSieveFlux.ArithmeticQuantum
open scoped Topology
variable {J : Type} [Fintype J] [DecidableEq J] {p q : ℕ} {r : J → ℕ}

theorem phaseMixture_terms (hd : DistinctPrimes p q r) {v : ExponentPair J → ℂ}
    (hv : v ∈ convexHull ℝ (Set.range (phaseKernel p q r))) :
    Summable (fun z => ‖kernelTerm v z‖) := by
  simp only [kernelTerm_norm]
  exact Summable.of_nonneg_of_le (fun z => norm_nonneg _)
    (phaseMixture_bound hd hv) (phaseEnvelope_summable hd)

/-- Synthesis preserves convex combinations on the summable kernels. -/
theorem phaseMixture_operator_mem (hd : DistinctPrimes p q r) {v : ExponentPair J → ℂ}
    (hv : v ∈ convexHull ℝ (Set.range (phaseKernel p q r))) :
    kernelOperator v ∈ convexHull ℝ (Set.range (fun t => kernelOperator (phaseKernel p q r t))) := by
  let C := convexHull ℝ (Set.range (fun t => kernelOperator (phaseKernel p q r t)))
  have hC : Convex ℝ C := convex_convexHull ℝ _
  let S := {w : ExponentPair J → ℂ | ∃ T ∈ C, HasSum (kernelTerm w) T}
  have hc : Convex ℝ S := by
    rintro x ⟨X, hX, hx⟩ y ⟨Y, hY, hy⟩ a b ha hb hab
    refine ⟨a • X + b • Y, hC hX hY ha hb hab, ?_⟩
    have he : kernelTerm (a • x + b • y) =
        fun z => a • kernelTerm x z + b • kernelTerm y z := by
      funext z
      simp only [kernelTerm, Pi.add_apply, Pi.smul_apply, add_smul, smul_assoc]
    rw [he]
    exact (hx.const_smul a).add (hy.const_smul b)
  have hi : Set.range (phaseKernel p q r) ⊆ S := by
    rintro _ ⟨t, rfl⟩
    have ht : phaseKernel p q r t ∈ convexHull ℝ (Set.range (phaseKernel p q r)) :=
      subset_convexHull ℝ _ ⟨t, rfl⟩
    exact ⟨kernelOperator (phaseKernel p q r t), subset_convexHull ℝ _ ⟨t, rfl⟩,
      (phaseMixture_terms hd ht).of_norm.hasSum⟩
  obtain ⟨T, hT, hs⟩ := convexHull_min hi hc hv
  unfold kernelOperator
  rw [hs.tsum_eq]
  exact hT

/-- Finite convex mixtures of phase operators converge in nuclear norm.
Every difference has an explicit nuclear representation. -/
theorem phaseMixture_nuclearNorm_tendsto (hd : DistinctPrimes p q r) :
    ∃ T : ℕ → (ExponentHilbert J →L[ℂ] ExponentHilbert J),
      (∀ B, T B ∈ convexHull ℝ (Set.range (fun t => kernelOperator (phaseKernel p q r t)))) ∧
      (∀ B, (nuclearCosts (T B - kernelOperator (limitKernel p q r))).Nonempty) ∧
      Tendsto (fun B => nuclearNorm (T B - kernelOperator (limitKernel p q r))) atTop (𝓝 0) := by
  obtain ⟨v, hv, hs, ht⟩ := phaseMixture_absolute_error hd
  have hQ : 0 < modulus p q r := by
    rw [product_modulus]
    exact Finset.prod_pos fun i _ => (hd.prime i).pos
  have hl : Summable (fun z => ‖kernelTerm (limitKernel p q r) z‖) := by
    simp only [kernelTerm_norm, limitKernel, Complex.norm_real, Real.norm_eq_abs]
    exact (fullPeriod_limit_and_error (primes p q r) (fun i => (hd.prime i).one_lt) _ hQ).1
  have hw (B : ℕ) : (∑' z, ‖v B z - limitKernel p q r z‖) ∈
      nuclearCosts (kernelOperator (v B) - kernelOperator (limitKernel p q r)) := by
    have ha := phaseMixture_terms hd (hv B)
    have he : kernelOperator (v B) - kernelOperator (limitKernel p q r) =
        kernelOperator (v B - limitKernel p q r) := by
      unfold kernelOperator
      rw [← ha.of_norm.tsum_sub hl.of_norm]
      simp only [kernelTerm, Pi.sub_apply, sub_smul]
    rw [he]
    have hdif : Summable (fun z => ‖kernelTerm (v B - limitKernel p q r) z‖) := by
      simp only [kernelTerm_norm, Pi.sub_apply]
      exact hs B
    simpa only [kernelTerm_norm, Pi.sub_apply] using kernelCost_mem _ hdif
  refine ⟨fun B => kernelOperator (v B), fun B => phaseMixture_operator_mem hd (hv B),
    fun B => ⟨_, hw B⟩, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun B => (norm_nonneg _).trans (nuclearNorm_bounds (hw B)).1
  exact Eventually.of_forall fun B => (nuclearNorm_bounds (hw B)).2

#print axioms phaseMixture_nuclearNorm_tendsto
end

section
open Filter TruncatedSieveFlux TruncatedSieveFlux.ArithmeticQuantum
open scoped Topology

/-- Summing a finite product of normalized weights over the entire exponent space. -/
theorem register_product_hasSum {I : Type} [Fintype I] (w : I → ℕ → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i, HasSum (w i) 1) :
    HasSum (fun x : I → ℕ => ∏ i, w i (x i)) 1 := by
  classical
  let box := fun s : Finset ℕ => Fintype.piFinset (fun _ : I => s)
  have he (s : Finset ℕ) :
      ∑ x ∈ box s, ∏ i, w i (x i) = ∏ i, ∑ k ∈ s, w i k :=
    (Finset.prod_univ_sum (fun _ : I => s) w).symm
  have ht : Tendsto box atTop atTop := by
    refine tendsto_atTop.2 fun S => ?_
    filter_upwards [eventually_ge_atTop (S.biUnion fun x => Finset.univ.image x)] with s h
    intro x hx
    exact Fintype.mem_piFinset.mpr fun i =>
      h (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
  have hlim : Tendsto (fun s : Finset ℕ => ∑ x ∈ box s, ∏ i, w i (x i)) atTop (𝓝 1) := by
    simp_rw [he]
    have hprod : Tendsto (fun s : Finset ℕ => ∏ i, ∑ k ∈ s, w i k)
        atTop (𝓝 (∏ _i : I, (1 : ℝ))) :=
      tendsto_finsetProd Finset.univ (fun i _ => hs i)
    simpa using hprod
  have hsum : Summable (fun x : I → ℕ => ∏ i, w i (x i)) := by
    refine summable_of_sum_le (c := 1) (fun x => Finset.prod_nonneg fun i _ => hw i (x i)) ?_
    intro S
    apply ge_of_tendsto hlim
    filter_upwards [ht.eventually (eventually_ge_atTop S)] with s h
    exact Finset.sum_le_sum_of_subset_of_nonneg h
      (fun x _ _ => Finset.prod_nonneg fun i _ => hw i (x i))
  have hfull : Tendsto (fun S : Finset (I → ℕ) => ∑ x ∈ S, ∏ i, w i (x i)) atTop
      (𝓝 (∑' x : I → ℕ, ∏ i, w i (x i))) := hsum.hasSum
  have hu := tendsto_nhds_unique (hfull.comp ht) hlim
  rw [← hu]
  exact hsum.hasSum

variable {J : Type} [Fintype J] {p q : ℕ} {r : J → ℕ}

theorem sharedPhase_normalized (hd : DistinctPrimes p q r) (t : ℝ) :
    HasSum (fun x => ‖sharedPhaseCoeff p q r t x‖ ^ 2) 1 := by
  simp only [sharedPhaseCoeff, norm_prod, ← Finset.prod_pow]
  exact register_product_hasSum (fun i j => ‖localPhaseCoeff (primes p q r i) t j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (fun i => localPhaseCoeff_normalized (hd.prime i) t)

/-- The normalized product vector, in the same Hilbert space as the limit operator. -/
def sharedPhaseVector (hd : DistinctPrimes p q r) (t : ℝ) : ExponentHilbert J :=
  ⟨sharedPhaseCoeff p q r t, by
    apply memℓp_gen
    simpa [Real.rpow_two] using (sharedPhase_normalized hd t).summable⟩

theorem sharedPhaseVector_norm (hd : DistinctPrimes p q r) (t : ℝ) :
    ‖sharedPhaseVector hd t‖ = 1 := by
  have hs : HasSum (fun x => ‖sharedPhaseVector hd t x‖ ^ 2)
      (‖sharedPhaseVector hd t‖ ^ 2) := by
    simpa [Real.rpow_two] using lp.hasSum_norm (by norm_num) (sharedPhaseVector hd t)
  have he : ‖sharedPhaseVector hd t‖ ^ 2 = 1 := hs.unique (sharedPhase_normalized hd t)
  nlinarith [norm_nonneg (sharedPhaseVector hd t)]

#print axioms sharedPhaseVector_norm
end

section
open Filter TruncatedSieveFlux TruncatedSieveFlux.ArithmeticQuantum
open scoped Topology ComplexConjugate Classical
variable {J : Type} [Fintype J] [DecidableEq J] {p q : ℕ} {r : J → ℕ}

private theorem exponent_expansion (v : ExponentHilbert J) :
    HasSum (fun i => (v i : ℂ) • exponentVector i) v := by
  simp only [exponentVector, ← lp.single_smul, smul_eq_mul, mul_one]
  exact lp.hasSum_single ENNReal.ofNat_ne_top v

private theorem evaluate_operator_series {ι H : Type} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {F : ι → H →L[ℂ] H} (hs : Summable F) (w : H) :
    HasSum (fun i => F i w) ((∑' i, F i) w) := by
  let L : (H →L[ℂ] H) →L[ℂ] H := ContinuousLinearMap.apply ℂ H w
  exact L.hasSum hs.hasSum

set_option maxHeartbeats 800000 in
/-- Synthesis of the outer product of a vector with itself, assuming
absolute summability of the matrix-unit series. -/
theorem kernelOperator_outer (v : ExponentHilbert J)
    (K : ExponentPair J → ℂ) (hk : ∀ i j, K (i, j) = v i * conj (v j))
    (hs : Summable (kernelTerm K)) :
    kernelOperator K = InnerProductSpace.rankOne ℂ v v := by
  apply ContinuousLinearMap.ext
  intro w
  have he : HasSum (fun z => kernelTerm K z w) (kernelOperator K w) :=
    evaluate_operator_series (H := ExponentHilbert J) (F := kernelTerm K) hs w
  have row (i : Option (Option J) → ℕ) :
      HasSum (fun j => kernelTerm K (i, j) w)
        (inner ℂ v w • ((v i : ℂ) • exponentVector i)) := by
    have hi := (lp.hasSum_inner (𝕜 := ℂ) v w).smul_const
      ((v i : ℂ) • exponentVector i)
    have hterm (j) : kernelTerm K (i, j) w =
        inner ℂ (v j) (w j) • ((v i : ℂ) • exponentVector i) := by
      rw [kernelTerm, hk, ContinuousLinearMap.smul_apply, InnerProductSpace.rankOne_apply]
      have hcoord : inner ℂ (exponentVector j) w = w j := by
        rw [exponentVector, lp.inner_single_left]
        simp [RCLike.inner_apply]
      rw [hcoord, RCLike.inner_apply, smul_smul, smul_smul]
      exact congrArg (fun c : ℂ => c • exponentVector i)
        (show v i * conj (v j) * w j = w j * conj (v j) * v i by ring)
    simp_rw [hterm]
    exact hi
  rw [InnerProductSpace.rankOne_apply]
  exact (he.prod_fiberwise row).unique ((exponent_expansion v).const_smul (inner ℂ v w))

theorem phaseKernel_projector (hd : DistinctPrimes p q r) (t : ℝ) :
    kernelOperator (phaseKernel p q r t) =
      InnerProductSpace.rankOne ℂ (sharedPhaseVector hd t) (sharedPhaseVector hd t) := by
  have hm : phaseKernel p q r t ∈ convexHull ℝ (Set.range (phaseKernel p q r)) :=
    subset_convexHull ℝ _ ⟨t, rfl⟩
  exact kernelOperator_outer _ _ (fun _ _ => rfl) (phaseMixture_terms hd hm).of_norm

/-- Finite mixtures of projectors onto normalized product vectors approximate
the limiting operator in nuclear norm. -/
theorem limit_product_projector_approximation (hd : DistinctPrimes p q r) :
    (∀ t, ‖sharedPhaseVector hd t‖ = 1) ∧
    ∃ T : ℕ → (ExponentHilbert J →L[ℂ] ExponentHilbert J),
      (∀ B, T B ∈ convexHull ℝ (Set.range (fun t =>
        InnerProductSpace.rankOne ℂ (sharedPhaseVector hd t) (sharedPhaseVector hd t)))) ∧
      (∀ B, (nuclearCosts (T B - kernelOperator (limitKernel p q r))).Nonempty) ∧
      Tendsto (fun B => nuclearNorm (T B - kernelOperator (limitKernel p q r))) atTop (𝓝 0) := by
  refine ⟨sharedPhaseVector_norm hd, ?_⟩
  simpa only [phaseKernel_projector hd] using phaseMixture_nuclearNorm_tendsto hd

#print axioms phaseKernel_projector
#print axioms limit_product_projector_approximation
end

section
open Filter TruncatedSieveFlux TruncatedSieveFlux.ArithmeticQuantum
open scoped Topology
variable {J : Type} [Fintype J] [DecidableEq J] {p q : ℕ} {r : J → ℕ}

/-- Product projectors defined independently of the arithmetic phase family. -/
def productProjectors (J : Type) [Fintype J] :
    Set (ExponentHilbert J →L[ℂ] ExponentHilbert J) :=
  {T | ∃ (v : ExponentHilbert J) (a : Option (Option J) → ℕ → ℂ),
    ‖v‖ = 1 ∧ (∀ i, HasSum (fun j => ‖a i j‖ ^ 2) 1) ∧
    (∀ x, v x = ∏ i, a i (x i)) ∧ T = InnerProductSpace.rankOne ℂ v v}

/-- Nuclear-norm approximation by finite convex mixtures of pure product states. -/
def fullySeparableLimit (L : ExponentHilbert J →L[ℂ] ExponentHilbert J) : Prop :=
  (nuclearCosts L).Nonempty ∧
  ∃ T : ℕ → (ExponentHilbert J →L[ℂ] ExponentHilbert J),
    (∀ B, T B ∈ convexHull ℝ (productProjectors J)) ∧
    (∀ B, (nuclearCosts (T B - L)).Nonempty) ∧
    Tendsto (fun B => nuclearNorm (T B - L)) atTop (𝓝 0)

def embeddedMarginal (B p q : ℕ) (r : J → ℕ) :=
  kernelOperator (extendLabels (marginal B p q r))

/-- The arithmetic model, finite order recovery, scale rigidity, and
persistence of radial coherence at a fully separable limit. -/
structure RadialGeometryLimit (p q : ℕ) (r : J → ℕ) : Prop where
  physical_model : ∀ᶠ B in atTop, ∃ (s : Observed B) (C : Chart s p q r),
    marginal B p q r = compress (frame C) (physical s)
  composition : ∀ {B : ℕ} {s : Observed B} (C : Chart s p q r), 0 < B →
    ∀ x y z : Labels B J, period p q r x ≤ period p q r y →
      period p q r y ≤ period p q r z → period p q r z ≤ B →
      periodCoherence C x y * periodCoherence C y z = periodCoherence C x z
  classes : ∀ {B : ℕ} {s : Observed B} (C : Chart s p q r), 0 < B →
    ∀ x y : Labels B J, period p q r x ≤ B → period p q r y ≤ B →
      (periodCoherence C x y = 1 ↔ residues (B / period p q r x) (modulus p q r) =
        residues (B / period p q r y) (modulus p q r))
  orientation : ∀ {B : ℕ} {s : Observed B} (C : Chart s p q r), 0 < B →
    ∀ A : Labels B J → Prop, coherenceSelection (periodCoherence C) (fun x => period p q r x ≤ B) A →
    (∃ e, A e ∧ coherenceEndpoint (periodCoherence C) A e) ∧
    ∀ e, A e → coherenceEndpoint (periodCoherence C) A e →
      (∀ x y, A x → A y → (coherenceBefore (periodCoherence C) e x y ↔
        period p q r x < period p q r y)) ∨
      (∀ x y, A x → A y → (coherenceBefore (periodCoherence C) e x y ↔
        period p q r y < period p q r x))
  rigidity : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Ioc 0 1) →
    (∀ u : ℝ, 0 < u → u ≤ 1 → 0 ≤ f u) →
    (∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ f u ≠ 0) → additiveOnPhysicalChains p q r f →
    ∃ c : ℝ, 0 < c ∧ (∀ u : ℝ, 0 < u → u ≤ 1 → f u = -c * Real.log u) ∧
      ∀ (B : ℕ) (s : Observed B) (C : Chart s p q r), 0 < B →
      ∀ x y : Labels B J, period p q r x ≤ B → period p q r y ≤ B →
      f (periodCoherence C x y) = c *
        |radialCoordinate B (modulus p q r) (period p q r x) -
         radialCoordinate B (modulus p q r) (period p q r y)|
  fixed_pair : ∀ (m n : ℕ), 0 < m → m ≤ n → ∀ K : ℕ → ℝ,
    (∀ᶠ B in atTop, ∃ (s : Observed B) (C : Chart s p q r) (x y : Labels B J),
      period p q r x = m ∧ period p q r y = n ∧ K B = periodCoherence C x y) →
    Tendsto K atTop (𝓝 ((m : ℝ) / n)) ∧
    Tendsto (fun B => -Real.log (K B)) atTop (𝓝 (Real.log (n : ℝ) - Real.log (m : ℝ)))
  nuclear : ∀ᶠ B in atTop, (nuclearCosts (embeddedMarginal B p q r)).Nonempty ∧
    (nuclearCosts (embeddedMarginal B p q r - kernelOperator (limitKernel p q r))).Nonempty
  convergence : Tendsto (fun B => nuclearNorm
    (embeddedMarginal B p q r - kernelOperator (limitKernel p q r))) atTop (𝓝 0)
  separable : fullySeparableLimit (kernelOperator (limitKernel p q r))
  persistence : ∀ m n : ℕ, 0 < m → 0 < n →
    limitingEntry (modulus p q r) m n /
      Real.sqrt (limitingEntry (modulus p q r) m m * limitingEntry (modulus p q r) n n) =
        Real.exp (-|Real.log (m : ℝ) - Real.log (n : ℝ)|)

set_option maxHeartbeats 800000 in
theorem radial_geometry_separable_limit (hd : DistinctPrimes p q r) :
    RadialGeometryLimit p q r := by
  have hc : ∀ᶠ B in atTop, ∃ (s : Observed B) (C : Chart s p q r),
      marginal B p q r = compress (frame C) (physical s) := by
    filter_upwards [eventual_observed_chart hd, eventually_gt_atTop (0 : ℕ)] with B h hB
    obtain ⟨s, ⟨C⟩⟩ := h
    exact ⟨s, C, by rw [compressed_physical C hB, reduced_eq_marginal C.distinct]⟩
  obtain ⟨hl, hn, ht⟩ := physical_nuclearNorm_tendsto hd (fun B => marginal B p q r) hc
  have hQ : 0 < modulus p q r := by
    rw [product_modulus]
    exact Finset.prod_pos fun i _ => (hd.prime i).pos
  refine ⟨hc, ?_, ?_, ?_, ?_, ?_, hn, ht, ?_, limitingEntry_normalized _⟩
  · intro B s C hB
    exact periodCoherence_mul C hB
  · intro B s C hB
    exact periodCoherence_one_iff C hB
  · intro B s C hB A hs
    exact coherence_reconstruction C hB A hs
  · intro f hf hnon hne ha
    obtain ⟨c, hpos, hform⟩ := physical_length_rigidity hd f hf hnon hne ha
    refine ⟨c, hpos, hform, ?_⟩
    intro B s C hB x y hx hy
    obtain ⟨hlo, hhi⟩ := periodCoherence_range C hB x y hx hy
    rw [hform _ hlo hhi, ← periodCoherence_distance C hB x y hx hy]
    ring
  · intro m n hm hmn
    exact physical_coherence_distance_tendsto p q r m n hQ hm hmn
  · obtain ⟨hu, T, hm, hdif, hlim⟩ := limit_product_projector_approximation hd
    refine ⟨hl, T, ?_, hdif, hlim⟩
    intro B
    refine convexHull_min ?_ (convex_convexHull ℝ (productProjectors J)) (hm B)
    rintro _ ⟨t, rfl⟩
    apply subset_convexHull ℝ (productProjectors J)
    exact ⟨sharedPhaseVector hd t, fun i => localPhaseCoeff (primes p q r i) t,
      hu t, fun i => localPhaseCoeff_normalized (hd.prime i) t, fun _ => rfl, rfl⟩

#print axioms radial_geometry_separable_limit
end

end CRT
end
end SieveThreshold
