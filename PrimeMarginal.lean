module

public import Threshold
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Nat.Log

/-!
# Entanglement of reduced prime registers

The main statement is `SieveThreshold.uniform_prime_marginal_bound`. The two
distinguished primes p < q are on opposite sides of the split. J indexes the
other observed primes. A Boolean assignment specifies their sides.

The proof works in the explicit period basis. It derives the marginal by
summing over equal residual labels of the normalized totient amplitudes.
It does not import the separate physical CRT register development.
-/

@[expose] public section
open Matrix ComplexOrder
open scoped Matrix
namespace SieveThreshold
noncomputable section

/-! ## Spectral majorant and disjoint four-coordinate tests -/

section
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]

open Unitary

/-- For a Hermitian difference the singular values are absolute eigenvalues. -/
def traceNorm {X : Matrix ι ι ℂ} (h : X.IsHermitian) : ℝ :=
  ∑ i, |h.eigenvalues i|

/-- A common positive majorant for the difference and its negative. -/
theorem spectralEnvelope {X : Matrix ι ι ℂ} (h : X.IsHermitian) :
    ∃ Y : Matrix ι ι ℂ, Y.PosSemidef ∧ (Y + X).PosSemidef ∧
      (Y - X).PosSemidef ∧ (trace Y).re = traceNorm h := by
  let U := h.eigenvectorUnitary
  let d : ι → ℂ := fun i => (|h.eigenvalues i| : ℝ)
  let e : ι → ℂ := fun i => h.eigenvalues i
  let f := conjStarAlgAut ℂ (Matrix ι ι ℂ) U
  have hf (v : ι → ℂ) (hv : ∀ i, 0 ≤ v i) : (f (diagonal v)).PosSemidef := by
    exact (PosSemidef.diagonal (d := v) hv).mul_mul_conjTranspose_same (U : Matrix ι ι ℂ)
  have he : X = f (diagonal e) := h.spectral_theorem
  refine ⟨f (diagonal d), hf d (by intro i; simp [d]), ?_, ?_, ?_⟩
  · rw [he, ← map_add, diagonal_add]
    apply hf
    intro i
    simp [Complex.nonneg_iff, d, e]
    linarith [neg_le_abs (h.eigenvalues i)]
  · rw [he, ← map_sub, diagonal_sub]
    apply hf
    intro i
    simp [d, e, sub_nonneg, le_abs_self]
  · dsimp [f]
    rw [trace_mul_cycle, coe_star_mul_self, one_mul, trace_diagonal]
    simp [traceNorm, Complex.re_sum, d]

omit [DecidableEq ι] [Fintype ι] in
theorem twoCoordinates {X : Matrix ι ι ℂ} (h : X.PosSemidef) (i j : ι) (t : ℝ) :
    2*t*(X i j).re ≤ t^2*(X i i).re + (X j j).re := by
  let e : Bool → ι := fun b => if b then i else j
  let v : Bool → ℂ := fun b => if b then t else -1
  have hv := (Complex.nonneg_iff.mp ((h.submatrix e).dotProduct_mulVec_nonneg v)).1
  have hr : (X j i).re = (X i j).re := by
    simpa using congrArg Complex.re (h.1.apply i j)
  simp [dotProduct, mulVec, e, v, hr] at hv
  nlinarith

/-- A rectangle is indexed by the two local level choices. -/
abbrev Corners (ι : Type) := Bool × Bool → ι

def score (e : Corners ι) (t : ℝ) (X : Matrix ι ι ℂ) : ℝ :=
  2*t*(X (e (true,false)) (e (false,true))).re -
  t^2*(X (e (false,false)) (e (false,false))).re -
  (X (e (true,true)) (e (true,true))).re

omit [DecidableEq ι] [Fintype ι] in
theorem score_bound {X Y : Matrix ι ι ℂ} (hy : Y.PosSemidef)
    (hp : (Y+X).PosSemidef) (hm : (Y-X).PosSemidef)
    (e : Corners ι) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    score e t X ≤ ∑ b, (Y (e b) (e b)).re := by
  have diag (i : ι) : 0 ≤ (Y i i).re := (Complex.nonneg_iff.mp hy.diag_nonneg).1
  have neg (i : ι) : -(X i i).re ≤ (Y i i).re := by
    have := (Complex.nonneg_iff.mp (hp.diag_nonneg (i:=i))).1
    simp at this
    linarith
  have cross (i j : ι) : 2*(X i j).re ≤ (Y i i).re + (Y j j).re := by
    have a := twoCoordinates hp i j 1
    have b := twoCoordinates hm i j (-1)
    simp at a b
    linarith
  have aa (i : ι) : -(t^2)*(X i i).re ≤ (Y i i).re := by
    nlinarith [mul_le_mul_of_nonneg_left (neg i) (sq_nonneg t),
      mul_le_mul_of_nonneg_right (show t^2 ≤ 1 by nlinarith) (diag i)]
  have bb (i j : ι) : 2*t*(X i j).re ≤ (Y i i).re + (Y j j).re := by
    nlinarith [mul_le_mul_of_nonneg_left (cross i j) ht,
      mul_le_mul_of_nonneg_right ht' (add_nonneg (diag i) (diag j))]
  simp only [score, Fintype.sum_prod_type, Fintype.sum_bool]
  linarith [aa (e (false,false)), neg (e (true,true)), bb (e (true,false)) (e (false,true))]

/-- Disjoint tests consume at most the full trace norm, with no dimension loss. -/
theorem sum_score_le_traceNorm {X : Matrix ι ι ℂ} (hx : X.IsHermitian)
    (e : J × Bool × Bool ↪ ι) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∑ k, score (fun b => e (k,b)) t X ≤ traceNorm hx := by
  obtain ⟨Y,hy,hp,hm,he⟩ := spectralEnvelope hx
  let d (i : ι) := (Y i i).re
  calc
    _ ≤ ∑ k : J, ∑ b, d (e (k,b)) := Finset.sum_le_sum fun k _ =>
      score_bound hy hp hm (fun b => e (k,b)) ht ht'
    _ = ∑ i ∈ Finset.univ.map e, d i := by
      rw [Finset.sum_map, Fintype.sum_prod_type]
    _ ≤ ∑ i, d i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => (Complex.nonneg_iff.mp hy.diag_nonneg).1
    _ = _ := by rw [← he, trace, Complex.re_sum]; rfl

end

/-! ## An explicit family of disjoint rectangles -/

section
variable {J : Type} [Fintype J]

/-- Exponent coordinates, padded by null levels. The first two primes lie
on opposite sides. J lists the remaining observed primes. -/
abbrev Labels (B : ℕ) (J : Type) :=
  Fin (2*B+2) × Fin (2*B+2) × (J → Fin (2*B+2))

def period {B : ℕ} (p q : ℕ) (r : J → ℕ) (x : Labels B J) : ℕ :=
  p^x.1.val * (q^x.2.1.val * ∏ i, r i ^ (x.2.2 i).val)

def base (q : ℕ) (r : J → ℕ) : ℕ := q^2 * ∏ i, r i

def depth (B q : ℕ) (r : J → ℕ) := Nat.log (base q r) (B/q)

abbrev Keys (B q : ℕ) (r : J → ℕ) :=
  Fin (depth B q r + 1) × (J → Fin (depth B q r + 1))

def rest {B q : ℕ} {r : J → ℕ} (k : Keys B q r) : ℕ :=
  q^(2*k.1.val) * ∏ i, r i ^ (k.2 i).val

def height {B q : ℕ} {r : J → ℕ} (p : ℕ) (k : Keys B q r) :=
  Nat.log p (B / (q * rest k))

def rect (B p q : ℕ) (r : J → ℕ) :
    Keys B q r × Bool × Bool ↪ Labels B J where
  toFun := fun ⟨k,b,c⟩ =>
    have hd : depth B q r ≤ B :=
      (Nat.log_le_self _ _).trans (Nat.div_le_self _ _)
    have ha : height p k ≤ B :=
      (Nat.log_le_self _ _).trans (Nat.div_le_self _ _)
    (⟨height p k + b.toNat, by cases b <;> simp <;> omega⟩,
     ⟨2*k.1.val + c.toNat, by cases c <;> simp <;> omega⟩,
     fun i => ⟨(k.2 i).val, by have := (k.2 i).isLt; omega⟩)
  inj' := by
    rintro ⟨⟨j,w⟩,b,c⟩ ⟨⟨j',w'⟩,b',c'⟩ h
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    have hw : w = w' := by
      funext i
      exact Fin.ext (congrArg (fun z : Fin (2*B+2) => z.val) (congrFun h.2.2 i))
    subst w'
    have hj : j = j' := by
      apply Fin.ext
      have hh := h.2.1
      cases c <;> cases c' <;> simp at hh <;> omega
    subst j'
    have hb := h.1
    have hc := h.2.1
    cases b <;> cases b' <;> cases c <;> cases c' <;> simp_all

variable {B p q : ℕ} {r : J → ℕ}

theorem rest_bounds (hq : 1 < q) (hr : ∀ i, 0 < r i) (hB : q ≤ B)
    (k : Keys B q r) : 0 < rest k ∧ q * rest k ≤ B := by
  have hq0 : 0 < q := by omega
  have hdiv : 0 < B/q := Nat.div_pos hB hq0
  have hl : rest k ≤ (base q r) ^ depth B q r := by
    unfold rest base
    rw [mul_pow, ← pow_mul, ← Finset.prod_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hq0
      (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ k.1.isLt)))
      (Finset.prod_le_prod fun i _ =>
        Nat.pow_le_pow_right (hr i) (Nat.le_of_lt_succ (k.2 i).isLt))
  refine ⟨Nat.mul_pos (pow_pos hq0 _) (Finset.prod_pos fun i _ => pow_pos (hr i) _), ?_⟩
  rw [mul_comm, ← Nat.le_div_iff_mul_le hq0]
  exact hl.trans (Nat.pow_log_le_self _ hdiv.ne')

def root (p : ℕ) (k : Keys B q r) := p ^ height p k * rest k

theorem root_bounds (hp : 1 < p) (hq : 1 < q) (hr : ∀ i, 0 < r i)
    (hB : q ≤ B) (k : Keys B q r) :
    0 < root p k ∧ q * root p k ≤ B ∧ B < p*q*root p k := by
  obtain ⟨h0,h1⟩ := rest_bounds hq hr hB k
  have hq0 : 0 < q := by omega
  have hp0 : 0 < p := by omega
  have hd := Nat.mul_pos hq0 h0
  have hv := Nat.div_pos h1 hd
  refine ⟨Nat.mul_pos (pow_pos hp0 _) h0, ?_, ?_⟩
  · have h := (Nat.le_div_iff_mul_le hd).mp (Nat.pow_log_le_self p hv.ne')
    unfold root height
    convert h using 1
    ring
  · have h := (Nat.div_lt_iff_lt_mul hd).mp
      (Nat.lt_pow_succ_log_self hp (B / (q * rest k)))
    rw [pow_succ] at h
    unfold root height
    convert h using 1
    ring

theorem period_rect (k : Keys B q r) (b c : Bool) :
    period p q r (rect B p q r (k,b,c)) =
      (p^b.toNat * q^c.toNat) * root p k := by
  change p^(height p k + b.toNat) * (q^(2*k.1.val + c.toNat) *
    ∏ i, r i ^ (k.2 i).val) = _
  unfold root rest
  rw [pow_add, pow_add]
  ring

theorem base_gt_one (hq : 1 < q) (hr : ∀ i, 0 < r i) : 1 < base q r := by
  have h : 0 < ∏ i, r i := Finset.prod_pos fun i _ => hr i
  exact lt_of_lt_of_le (one_lt_pow₀ hq (by decide : (2:ℕ) ≠ 0))
    (Nat.le_mul_of_pos_right _ h)

theorem log_count [DecidableEq J] (hq : 1 < q) (hr : ∀ i, 0 < r i) (hB : q ≤ B) :
    (Real.log B / Real.log (↑(q * base q r) : ℝ)) ^ (Fintype.card J + 1) ≤
      (Fintype.card (Keys B q r) : ℝ) := by
  have ht := base_gt_one hq hr
  have hq0 : 0 < q := by omega
  have hb : 1 < q * base q r := hq.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have hl : B ≤ (q * base q r) ^ (depth B q r + 1) := by
    have hh := (Nat.div_lt_iff_lt_mul hq0).mp (Nat.lt_pow_succ_log_self ht (B/q))
    rw [mul_pow, mul_comm]
    exact hh.le.trans (Nat.mul_le_mul_left _
      (show q ≤ q ^ (depth B q r + 1) by rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (pow_pos hq0 _)))
  have hb' : (1:ℝ) < ↑(q * base q r) := by exact_mod_cast hb
  have hb0 : (0:ℝ) < B := by exact_mod_cast hq0.trans_le hB
  have hlog := Real.log_pos hb'
  have hl' : (B : ℝ) ≤ (↑(q * base q r) : ℝ) ^ (depth B q r + 1) := by exact_mod_cast hl
  have h := Real.log_le_log hb0 hl'
  rw [Real.log_pow] at h
  have ha := pow_le_pow_left₀ (div_nonneg (Real.log_natCast_nonneg B) hlog.le)
    ((div_le_iff₀ hlog).2 h) (Fintype.card J + 1)
  simp only [Keys, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_pow, pow_succ, mul_comm] at ha ⊢
  exact ha

end

/-! ## Arithmetic lower bound on each rectangle -/

section
variable {J : Type} [Fintype J]

variable {B p q Q m : ℕ} {r : J → ℕ}

def modulus (p q : ℕ) (r : J → ℕ) := p * (q * ∏ i, r i)

def mass (Q B : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 B, if i.Coprime Q then (i.totient : ℝ) else 0

def entry (B Q m n : ℕ) : ℝ :=
  Real.sqrt ((m.totient : ℝ) * n.totient) * mass Q (B / max m n) / mass 1 B

theorem mass_lower (Q : ℕ) (h : 0 < B) : 1 ≤ mass Q B := by
  unfold mass
  have hh : 1 ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr ⟨le_rfl, h⟩
  simpa using Finset.single_le_sum (f := fun i : ℕ => if i.Coprime Q then (i.totient : ℝ) else 0)
    (fun i _ => by split <;> positivity) hh

theorem mass_upper (Q B : ℕ) : mass Q B ≤ (B : ℝ)^2 := by
  unfold mass
  have h := Finset.sum_le_card_nsmul (Finset.Icc 1 B)
    (fun i : ℕ => if i.Coprime Q then (i.totient : ℝ) else 0) (B : ℝ) (by
      intro i hi
      split
      · exact_mod_cast (Nat.totient_le i).trans (Finset.mem_Icc.mp hi).2
      · positivity)
  simpa [Nat.card_Icc, nsmul_eq_mul, sq] using h

private theorem factor_bound {a b c d : ℕ}
    (h : a ≤ c * a.totient) (h' : b ≤ d * b.totient) :
    a * b ≤ c*d * (a*b).totient := by
  calc
    _ ≤ (c * a.totient) * (d * b.totient) := Nat.mul_le_mul h h'
    _ = c*d * (a.totient * b.totient) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.totient_super_multiplicative a b)

private theorem power_bound (hp : p.Prime) (a : ℕ) :
    p^a ≤ p * (p^a).totient := by
  cases a with
  | zero => simpa using hp.one_lt.le
  | succ a =>
    rw [Nat.totient_prime_pow_succ hp, pow_succ, mul_comm (p^a) p]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by have := hp.one_lt; omega))

theorem period_bound (hp : p.Prime) (hq : q.Prime) (hr : ∀ i, (r i).Prime)
    (x : Labels B J) : period p q r x ≤ modulus p q r * (period p q r x).totient := by
  refine factor_bound (power_bound hp _) (factor_bound (power_bound hq _) ?_)
  generalize (Finset.univ : Finset J) = s
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact factor_bound (power_bound (hr i) _) ih

theorem diag_entry (B Q m : ℕ) :
    entry B Q m m = (m.totient : ℝ) * mass Q (B/m) / mass 1 B := by
  simp [entry, Real.sqrt_mul_self]

theorem forbidden (Q : ℕ) (h : B < m) : entry B Q m m = 0 := by
  rw [diag_entry, Nat.div_eq_of_lt h]
  simp [mass]

theorem cross_entry (Q : ℕ) (hp : 0 < p) (hpq : p ≤ q)
    (hm : 0 < m) (hfit : q*m ≤ B) :
    (m.totient : ℝ) / mass 1 B ≤ entry B Q (p*m) (q*m) := by
  have hq := hp.trans_le hpq
  have hB := (Nat.mul_pos hq hm).trans_le hfit
  have ht (a : ℕ) (ha : 0 < a) : (m.totient : ℝ) ≤ (a*m).totient := by
    exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.mul_pos ha hm))
      (Nat.totient_dvd_of_dvd (dvd_mul_left _ _))
  have hs : (m.totient : ℝ) ≤ Real.sqrt (((p*m).totient : ℝ) * (q*m).totient) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_mul (ht p hp) (ht q hq) (by positivity) (by positivity)
  unfold entry
  rw [max_eq_right (Nat.mul_le_mul_right m hpq)]
  apply div_le_div_of_nonneg_right _ (by linarith [mass_lower 1 hB])
  exact hs.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _)
    (mass_lower Q (Nat.div_pos hfit (Nat.mul_pos hq hm))))

def scale (p q : ℕ) : ℝ := 1 / (↑(p*q) : ℝ)^2

theorem base_entry (Q : ℕ) (hB : 0 < B) (hm : 0 < m) (h : B < p*q*m) :
    scale p q * entry B Q m m ≤ (m.totient : ℝ) / mass 1 B := by
  have hd : B / m < p*q := (Nat.div_lt_iff_lt_mul hm).mpr h
  have hpq : (0 : ℝ) < ↑(p*q) := by exact_mod_cast (Nat.zero_le _).trans_lt hd
  have he := (mass_upper Q (B/m)).trans (pow_le_pow_left₀ (by positivity)
    (show (↑(B/m) : ℝ) ≤ ↑(p*q) by exact_mod_cast hd.le) 2)
  have ha : scale p q * mass Q (B/m) ≤ 1 := by
    rw [scale, one_div, inv_mul_le_iff₀ (by positivity), mul_one]
    exact he
  rw [diag_entry, ← mul_div_assoc, mul_left_comm]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) ha)
    (by linarith [mass_lower 1 hB])

theorem common_weight (hB : 0 < B) (hb : B < p*q*m)
    (hg : m ≤ Q * m.totient) :
    1 / ((↑(p*q*Q) : ℝ) * B) ≤ (m.totient : ℝ) / mass 1 B := by
  have hh : B ≤ p*q*Q*m.totient := by
    rw [mul_assoc (p*q)]
    exact hb.le.trans (Nat.mul_le_mul_left _ hg)
  have hpos : (0:ℝ) < ↑(p*q*Q) := by
    exact_mod_cast Nat.pos_of_mul_pos_right (hB.trans_le hh)
  have hh' : (B : ℝ) ≤ ↑(p*q*Q) * (m.totient : ℝ) := by exact_mod_cast hh
  rw [div_le_div_iff₀ (by positivity) (by linarith [mass_lower 1 hB]), one_mul]
  have hw := mul_le_mul_of_nonneg_right hh' (show (0 : ℝ) ≤ B by positivity)
  exact (mass_upper 1 B).trans (by nlinarith)

end

/-! ## Partial transposition and the quantitative PPT bound -/

section
variable {J : Type} [Fintype J]

variable {B p q : ℕ} {r : J → ℕ}

/-- The arithmetic joint kernel on all observed registers. -/
def marginal (B p q : ℕ) (r : J → ℕ) : Matrix (Labels B J) (Labels B J) ℂ :=
  Matrix.of fun x y => (entry B (modulus p q r) (period p q r x) (period p q r y) : ℂ)

theorem marginal_hermitian (B p q : ℕ) (r : J → ℕ) :
    (marginal B p q r).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  simp [marginal, entry, mul_comm, max_comm]

/-- Transpose the first register and the spectator registers selected by side.
The second register belongs to the opposite group. -/
def mix (side : J → Bool) (x y : Labels B J) : Labels B J :=
  (y.1, x.2.1, fun i => if side i then y.2.2 i else x.2.2 i)

def partialTranspose (side : J → Bool) (X : Matrix (Labels B J) (Labels B J) ℂ) :=
  Matrix.of fun x y => X (mix side x y) (mix side y x)

theorem ppt_score {σ : Matrix (Labels B J) (Labels B J) ℂ}
    {side : J → Bool} (h : (partialTranspose side σ).PosSemidef)
    (k : Keys B q r) (p : ℕ) (t : ℝ) :
    score (fun b => rect B p q r (k,b)) t σ ≤ 0 := by
  let f := fun b => rect B p q r (k,b)
  have he (a b c d : Bool) : mix side (f (a,b)) (f (c,d)) = f (c,b) := by
    simp [f, rect, mix]
  have hw := twoCoordinates h (f (false,false)) (f (true,true)) t
  simp only [partialTranspose, of_apply, he] at hw
  change score f t σ ≤ 0
  unfold score
  linarith

theorem scale_bounds (hp : 0 < p) (hq : 0 < q) :
    0 < scale p q ∧ scale p q ≤ 1 := by
  have hh : (1:ℝ) ≤ ↑(p*q) := by exact_mod_cast Nat.mul_pos hp hq
  unfold scale
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (one_le_pow₀ hh) |>.trans (by norm_num)⟩

theorem arithmetic_score (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hr : ∀ i, (r i).Prime) (hB : q ≤ B) (k : Keys B q r) :
    scale p q * (1 / ((↑(p*q*modulus p q r) : ℝ) * B)) ≤
      score (fun b => rect B p q r (k,b)) (scale p q) (marginal B p q r) := by
  have hB0 := hq.pos.trans_le hB
  have ht := (scale_bounds hp.pos hq.pos).1.le
  obtain ⟨hm,hfit,hout⟩ := root_bounds hp.one_lt hq.one_lt (fun i => (hr i).pos) hB k
  have hg := period_bound hp hq hr (rect B p q r (k,false,false))
  simp only [period_rect, Bool.toNat_false, pow_zero, one_mul] at hg
  have hu := base_entry (modulus p q r) hB0 hm hout
  have hz := cross_entry (modulus p q r) hp.pos hpq.le hm hfit
  have hs := signalBlock ht hz hu
  have hd := common_weight hB0 hout hg
  simp only [score, marginal, of_apply, Complex.ofReal_re, period_rect,
    Bool.toNat_true, Bool.toNat_false, pow_zero, pow_one, one_mul, mul_one,
    forbidden (modulus p q r) hout, sub_zero]
  exact (mul_le_mul_of_nonneg_left hd ht).trans hs


/-- The factor multiplying (log B)^(card J + 1) / B is independent of B and side. -/
def gain (p q : ℕ) (r : J → ℕ) : ℝ :=
  (1 / Real.log (↑(q * base q r) : ℝ)) ^ (Fintype.card J + 1) *
    (scale p q / (↑(p*q*modulus p q r) : ℝ))

theorem gain_pos (hp : p.Prime) (hq : q.Prime) (hr : ∀ i, (r i).Prime) :
    0 < gain p q r := by
  have h0 := hp.pos
  have h1 := hq.pos
  have ht := base_gt_one hq.one_lt (fun i => (hr i).pos)
  have hm : 0 < modulus p q r := Nat.mul_pos h0
    (Nat.mul_pos h1 (Finset.prod_pos fun i _ => (hr i).pos))
  have hl := Real.log_pos (show (1:ℝ) < ↑(q * base q r) by
    exact_mod_cast hq.one_lt.trans_le (Nat.le_mul_of_pos_right _ (by omega)))
  have hs := (scale_bounds h0 h1).1
  unfold gain
  positivity

variable [DecidableEq J]

/-- Uniform in every spectator split and every Hermitian PPT competitor.
No trace or normalization restriction on the competitor is needed. -/
theorem marginal_ppt_lower (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hr : ∀ i, (r i).Prime) (hB : q ≤ B)
    {σ : Matrix (Labels B J) (Labels B J) ℂ} (hσ : σ.IsHermitian)
    {side : J → Bool} (hpt : (partialTranspose side σ).PosSemidef) :
    gain p q r * (Real.log B) ^ (Fintype.card J + 1) / B ≤
      traceNorm ((marginal_hermitian B p q r).sub hσ) := by
  let t := scale p q
  let g := t * (1 / ((↑(p*q*modulus p q r) : ℝ) * B))
  have ⟨ht, ht'⟩ := scale_bounds hp.pos hq.pos
  have hg : 0 ≤ g := by unfold g t; positivity
  have hs := log_count hq.one_lt (fun i => (hr i).pos) hB
  let f (k : Keys B q r) := fun b => rect B p q r (k,b)
  calc
    _ = (Real.log B / Real.log (↑(q * base q r) : ℝ)) ^ (Fintype.card J + 1) * g := by
      unfold gain g t
      rw [div_pow, div_pow]
      ring
    _ ≤ (Fintype.card (Keys B q r) : ℝ) * g := mul_le_mul_of_nonneg_right hs hg
    _ = ∑ _ : Keys B q r, g := by simp
    _ ≤ ∑ k, score (f k) t (marginal B p q r - σ) := by
      apply Finset.sum_le_sum
      intro k _
      have ha : g ≤ score (f k) t (marginal B p q r) := arithmetic_score hp hq hpq hr hB k
      have hb : score (f k) t σ ≤ 0 := ppt_score hpt k p t
      simp only [score, Matrix.sub_apply, Complex.sub_re] at ha hb ⊢
      linarith
    _ ≤ _ := sum_score_le_traceNorm _ (rect B p q r) ht.le ht'

#print axioms marginal_ppt_lower
#print axioms gain_pos

end

/-! ## The fully separable cone and distances -/

section
variable {ι J : Type} [Fintype ι] [Fintype J]

variable {B p q : ℕ} {r : J → ℕ}

abbrev Level (B : ℕ) := Fin (2*B+2)

def ket (a b : Level B → ℂ) (c : J → Level B → ℂ) (x : Labels B J) : ℂ :=
  a x.1 * b x.2.1 * ∏ i, c i (x.2.2 i)

def outer (v : ι → ℂ) := vecMulVec v (star v)

/-- Positive weights may be absorbed into the first local vector. -/
inductive ProductCone (B : ℕ) (J : Type) [Fintype J] :
    Matrix (Labels B J) (Labels B J) ℂ → Prop
  | term (a b : Level B → ℂ) (c : J → Level B → ℂ) :
      ProductCone B J (outer (ket a b c))
  | add {X Y} : ProductCone B J X → ProductCone B J Y → ProductCone B J (X+Y)

theorem product_ppt {σ : Matrix (Labels B J) (Labels B J) ℂ}
    (h : ProductCone B J σ) (side : J → Bool) :
    σ.PosSemidef ∧ (partialTranspose side σ).PosSemidef := by
  induction h with
  | term a b c =>
    refine ⟨posSemidef_vecMulVec_self_star _, ?_⟩
    let d (i : J) := if side i then star (c i) else c i
    have he : partialTranspose side (outer (ket a b c)) = outer (ket (star a) b d) := by
      ext x y : 1
      have hh : (∏ i, c i (if side i then y.2.2 i else x.2.2 i)) *
          star (∏ i, c i (if side i then x.2.2 i else y.2.2 i)) =
          (∏ i, d i (x.2.2 i)) * star (∏ i, d i (y.2.2 i)) := by
        rw [star_prod, star_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        cases hi : side i <;> simp [hi,d,mul_comm]
      simp only [outer, partialTranspose, mix, of_apply, vecMulVec_apply,
        Pi.star_apply, ket, star_mul, star_star]
      linear_combination a y.1 * b x.2.1 * star (a x.1) * star (b y.2.1) * hh
    rw [he]
    exact posSemidef_vecMulVec_self_star _
  | add _ _ h₁ h₂ =>
    exact ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩

variable [DecidableEq J]

def PPTstate (side : J → Bool) (σ : Matrix (Labels B J) (Labels B J) ℂ) : Prop :=
  σ.PosSemidef ∧ σ.trace = 1 ∧ (partialTranspose side σ).PosSemidef

def separable (σ : Matrix (Labels B J) (Labels B J) ℂ) : Prop :=
  ProductCone B J σ ∧ σ.trace = 1

theorem sep_ppt {σ : Matrix (Labels B J) (Labels B J) ℂ}
    (h : separable σ) (side : J → Bool) : PPTstate side σ :=
  ⟨(product_ppt h.1 side).1, h.2, (product_ppt h.1 side).2⟩

theorem sep_exists (B : ℕ) (J : Type) [Fintype J] [DecidableEq J] :
    ∃ σ : Matrix (Labels B J) (Labels B J) ℂ, separable σ := by
  let n := Fintype.card (Labels B J)
  have hn : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  let a : Level B → ℂ := fun _ => ↑(1 / Real.sqrt n : ℝ)
  refine ⟨_, ProductCone.term a (fun _ => 1) (fun _ _ => 1), ?_⟩
  have he : (n : ℝ) * ((1 / Real.sqrt n) * (1 / Real.sqrt n)) = 1 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt hn.le]
    field_simp
  simpa [trace, outer, vecMulVec, ket, a, n] using congrArg Complex.ofReal he

/-- Distances to classes of states, with the full trace norm. -/
def distances (B p q : ℕ) (r : J → ℕ)
    (C : Matrix (Labels B J) (Labels B J) ℂ → Prop) : Set ℝ :=
  {z | ∃ σ, C σ ∧ ∃ hs : σ.IsHermitian,
    z = traceNorm ((marginal_hermitian B p q r).sub hs)}

theorem marginal_distance (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hr : ∀ i, (r i).Prime) (hB : q ≤ B) (side : J → Bool) :
    gain p q r * (Real.log B) ^ (Fintype.card J + 1) / B ≤
      sInf (distances B p q r (PPTstate side)) ∧
    sInf (distances B p q r (PPTstate side)) ≤
      sInf (distances B p q r separable) := by
  obtain ⟨σ,hs⟩ := sep_exists B J
  have ht := sep_ppt hs side
  have hne : (distances B p q r separable).Nonempty :=
    ⟨_, σ, hs, ht.1.1, rfl⟩
  have he : distances B p q r separable ⊆ distances B p q r (PPTstate side) := by
    rintro z ⟨τ,hτ,h⟩
    exact ⟨τ,sep_ppt hτ side,h⟩
  have low : ∀ z ∈ distances B p q r (PPTstate side),
      gain p q r * (Real.log B) ^ (Fintype.card J + 1) / B ≤ z := by
    rintro z ⟨τ,hτ,h,rfl⟩
    exact marginal_ppt_lower hp hq hpq hr hB h hτ.2.2
  exact ⟨le_csInf (hne.mono he) low, csInf_le_csInf ⟨_,low⟩ hne he⟩

#print axioms marginal_distance

end

/-! ## Unique decomposition into observed and residual periods -/

section
variable {J : Type} [Fintype J]

variable {B p q : ℕ} {r : J → ℕ}

/-- Indexing the observed primes by two distinguished coordinates and J. -/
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

variable (h : DistinctPrimes p q r)

theorem product_period (x : Labels B J) :
    period p q r x = ∏ i, primes p q r i ^ expAt x i := by
  simp [Fintype.prod_option, period, expAt, primes]

theorem product_modulus (p q : ℕ) (r : J → ℕ) :
    modulus p q r = ∏ i, primes p q r i := by
  simp [Fintype.prod_option, modulus, primes]

include h

theorem period_pos (x : Labels B J) : 0 < period p q r x := by
  rw [product_period]
  exact Finset.prod_pos fun i _ => pow_pos (h.prime i).pos _

theorem period_valuation (x : Labels B J) (i : Option (Option J)) :
    (period p q r x).factorization (primes p q r i) = expAt x i := by
  classical
  rw [product_period, Nat.factorization_prod_apply (fun j _ => (pow_pos (h.prime j).pos _).ne'),
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact Nat.factorization_pow_self (h.prime i)
  · intro j _ hj
    rw [(h.prime j).factorization_pow]
    simp [Ne.symm (h.inj.ne hj)]

theorem residual_coprime {u : ℕ} (hu : 0 < u) :
    u.Coprime (modulus p q r) ↔ ∀ i, u.factorization (primes p q r i) = 0 := by
  rw [product_modulus, Nat.coprime_prod_right_iff]
  simp only [Finset.mem_univ, forall_const]
  apply forall_congr'
  intro i
  rw [Nat.coprime_comm, (h.prime i).coprime_iff_not_dvd,
    Nat.factorization_eq_zero_iff]
  simp [h.prime i, hu.ne']

theorem recover_exponents (x : Labels B J) {u : ℕ} (hu : 0 < u)
    (hc : u.Coprime (modulus p q r)) (i : Option (Option J)) :
    (period p q r x * u).factorization (primes p q r i) = expAt x i := by
  rw [Nat.factorization_mul (period_pos h x).ne' hu.ne', Finsupp.add_apply,
     period_valuation h, (residual_coprime h hu).mp hc, add_zero]

theorem unique_label (x y : Labels B J) {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hc : u.Coprime (modulus p q r)) (hd : v.Coprime (modulus p q r))
    (he : period p q r x * u = period p q r y * v) : x = y ∧ u = v := by
  have hh (i : Option (Option J)) : expAt x i = expAt y i := by
    rw [← recover_exponents h x hu hc, he, recover_exponents h y hv hd]
  have hxy : x = y :=
    Prod.ext (Fin.ext (hh none)) (Prod.ext (Fin.ext (hh (some none)))
      (funext fun i => Fin.ext (hh (some (some i)))))
  subst y
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (period_pos h x) he⟩

theorem label_exists {d : ℕ} (hd : 0 < d) (hdB : d ≤ B) :
    ∃ (x : Labels B J) (u : ℕ), 0 < u ∧ u ≤ B ∧ u.Coprime (modulus p q r) ∧
        period p q r x * u = d := by
  classical
  let a (l : ℕ) : Level B :=
    ⟨d.factorization l, by have := Nat.factorization_lt l hd.ne'; omega⟩
  let x : Labels B J := (a p, a q, fun i => a (r i))
  have hex (i : Option (Option J)) : expAt x i = d.factorization (primes p q r i) := by
    rcases i with _|(_|i) <;> rfl
  have hm := period_pos h x
  have hdiv : period p q r x ∣ d := by
    apply (Nat.factorization_prime_le_iff_dvd hm.ne' hd.ne').mp
    intro l _
    by_cases hmem : ∃ i, primes p q r i = l
    · obtain ⟨i,rfl⟩ := hmem
      rw [period_valuation h, hex]
    · rw [product_period, Nat.factorization_prod_apply
        (fun i _ => (pow_pos (h.prime i).pos _).ne'), Finset.sum_eq_zero]
      · exact Nat.zero_le _
      · intro i _
        rw [(h.prime i).factorization_pow]
        have hn : primes p q r i ≠ l := fun e => hmem ⟨i,e⟩
        simp [Ne.symm hn]
  have hu := Nat.div_pos (Nat.le_of_dvd hd hdiv) hm
  refine ⟨x, d / period p q r x, hu, (Nat.div_le_self _ _).trans hdB,
    (residual_coprime h hu).mpr ?_, Nat.mul_div_cancel' hdiv⟩
  intro i
  rw [Nat.factorization_div hdiv, Finsupp.tsub_apply, period_valuation h, hex, tsub_self]

omit h in
theorem totient_split (x : Labels B J) {u : ℕ} (hc : u.Coprime (modulus p q r)) :
    (period p q r x * u).totient = (period p q r x).totient * u.totient := by
  apply Nat.totient_mul
  apply Nat.Coprime.symm
  rw [product_period, Nat.coprime_prod_right_iff]
  rw [product_modulus, Nat.coprime_prod_right_iff] at hc
  exact fun i hi => (hc i hi).pow_right _

end

/-! ## Partial trace over the residual labels -/

section
variable {J : Type} [Fintype J]

variable {B p q : ℕ} {r : J → ℕ}

def amplitude (B p q : ℕ) (r : J → ℕ) (u : ℕ) (x : Labels B J) : ℝ :=
  if u.Coprime (modulus p q r) ∧ period p q r x * u ≤ B then
    Real.sqrt (((period p q r x * u).totient : ℝ) / mass 1 B)
  else 0

def residueKet (B p q : ℕ) (r : J → ℕ) (u : ℕ) (x : Labels B J) : ℂ :=
  amplitude B p q r u x

def reduced (B p q : ℕ) (r : J → ℕ) :=
  ∑ u ∈ Finset.Icc 1 B, outer (residueKet B p q r u)

theorem reduced_psd (B p q : ℕ) (r : J → ℕ) : (reduced B p q r).PosSemidef := by
  unfold reduced
  generalize Finset.Icc 1 B = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact PosSemidef.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (posSemidef_vecMulVec_self_star _).add ih

private theorem product_sqrt (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt (a*c/d) * Real.sqrt (b*c/d) = Real.sqrt (a*b)*c/d := by
  rw [← Real.sqrt_mul (by positivity), show a*c/d * (b*c/d) = a*b * (c/d)^2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  ring

variable (h : DistinctPrimes p q r)
include h

theorem amplitude_sum (x y : Labels B J) :
    ∑ u ∈ Finset.Icc 1 B, amplitude B p q r u x * amplitude B p q r u y =
      entry B (modulus p q r) (period p q r x) (period p q r y) := by
  let m := period p q r x
  let n := period p q r y
  let Q := modulus p q r
  let z := Real.sqrt ((m.totient : ℝ) * n.totient)
  have he (u : ℕ) : u ≤ B / max m n ↔ m*u ≤ B ∧ n*u ≤ B := by
    rw [Nat.le_div_iff_mul_le ((period_pos h x).trans_le (le_max_left _ _)),
      mul_comm u, max_mul_of_nonneg _ _ (Nat.zero_le u), max_le_iff]
  have hs : Finset.Icc 1 (B / max m n) ⊆ Finset.Icc 1 B :=
    Finset.Icc_subset_Icc le_rfl (Nat.div_le_self _ _)
  have hd : 0 ≤ mass 1 B := by
    unfold mass
    exact Finset.sum_nonneg fun i _ => by split <;> positivity
  change _ = z * mass Q (B / max m n) / mass 1 B
  unfold mass
  rw [Finset.mul_sum, Finset.sum_div]
  symm
  apply Finset.sum_subset_zero_on_sdiff hs
  · intro u hu
    obtain ⟨hu1,hu2⟩ := Finset.mem_sdiff.mp hu
    have hne : ¬ (m*u ≤ B ∧ n*u ≤ B) :=
      fun w => hu2 (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu1).1, (he u).mpr w⟩)
    unfold amplitude
    split_ifs with a b <;> first | exact (hne ⟨a.2,b.2⟩).elim | simp
  · intro u hu
    obtain ⟨hx,hy⟩ := (he u).mp (Finset.mem_Icc.mp hu).2
    by_cases hc : u.Coprime (modulus p q r)
    · unfold amplitude
      rw [ite_eq_left hc, ite_eq_left (And.intro hc hx), ite_eq_left (And.intro hc hy),
          totient_split x hc, totient_split y hc, Nat.cast_mul, Nat.cast_mul]
      exact (product_sqrt (m.totient : ℝ) n.totient u.totient (mass 1 B)
        (by positivity) (by positivity) (by positivity) hd).symm
    · simp [Q, amplitude, hc]

theorem reduced_eq_marginal (B : ℕ) : reduced B p q r = marginal B p q r := by
  ext x y : 1
  simp only [reduced, Matrix.sum_apply, outer, vecMulVec_apply, Pi.star_apply,
    residueKet, Complex.star_def, Complex.conj_ofReal, marginal, of_apply]
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using
    congrArg Complex.ofReal (amplitude_sum h x y)

end

/-! ## Normalization and the distance theorem -/

section
variable {J : Type} [Fintype J]

variable {B p q : ℕ} {r : J → ℕ}

variable [DecidableEq J] (h : DistinctPrimes p q r)
include h

theorem amplitude_norm (hB : 0 < B) :
    ∑ u ∈ Finset.Icc 1 B, ∑ x, (amplitude B p q r u x)^2 = 1 := by
  let T := Finset.Icc 1 B ×ˢ (Finset.univ : Finset (Labels B J))
  let good (z : ℕ × Labels B J) :=
    z.1.Coprime (modulus p q r) ∧ period p q r z.2 * z.1 ≤ B
  let _ : DecidablePred good := fun z => by unfold good; infer_instance
  let S := T.filter good
  let d (z : ℕ × Labels B J) := period p q r z.2 * z.1
  have hh (z : ℕ × Labels B J) (hz : z ∈ S) :
      0 < z.1 ∧ z.1.Coprime (modulus p q r) ∧ d z ≤ B :=
    ⟨(Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1).1,
      (Finset.mem_filter.mp hz).2⟩
  have hd : 0 < mass 1 B := by linarith [mass_lower 1 hB]
  calc
    _ = ∑ z ∈ T, (amplitude B p q r z.1 z.2)^2 := (Finset.sum_product _ _ _).symm
    _ = ∑ z ∈ S, (amplitude B p q r z.1 z.2)^2 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro z hz hn
      have hf : ¬good z := fun hv => hn (Finset.mem_filter.mpr ⟨hz,hv⟩)
      simp [amplitude, show ¬(z.1.Coprime (modulus p q r) ∧
        period p q r z.2 * z.1 ≤ B) from hf]
    _ = ∑ i ∈ Finset.Icc 1 B, (i.totient : ℝ) / mass 1 B := by
      apply Finset.sum_bij (fun z _ => d z)
      · intro z hz
        exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (period_pos h z.2) (hh z hz).1,(hh z hz).2.2⟩
      · intro z hz w hw he
        have hzw := unique_label h z.2 w.2 (hh z hz).1 (hh w hw).1
          (hh z hz).2.1 (hh w hw).2.1 he
        exact Prod.ext hzw.2 hzw.1
      · intro i hi
        obtain ⟨hi0,hiB⟩ := Finset.mem_Icc.mp hi
        obtain ⟨x,u,hu,huB,hc,he⟩ := label_exists h hi0 hiB
        refine ⟨(u,x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hu,huB⟩,Finset.mem_univ _⟩,hc,he.le.trans hiB⟩,he⟩
      · intro z hz
        unfold amplitude
        rw [ite_eq_left (And.intro (hh z hz).2.1 (hh z hz).2.2), Real.sq_sqrt (by positivity)]
    _ = 1 := by
      rw [← Finset.sum_div]
      have he : ∑ i ∈ Finset.Icc 1 B, (i.totient : ℝ) = mass 1 B := by simp [mass]
      rw [he, div_self hd.ne']

theorem reduced_trace (hB : 0 < B) : (reduced B p q r).trace = 1 := by
  rw [reduced, trace_sum]
  simpa only [trace, diag_apply, outer, vecMulVec_apply,
    Pi.star_apply, residueKet, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_sum,
    Complex.ofReal_one, sq, Complex.ofReal_mul] using
    congrArg Complex.ofReal (amplitude_norm h hB)

omit h in
def traceDistances (X : Matrix (Labels B J) (Labels B J) ℂ)
    (C : Matrix (Labels B J) (Labels B J) ℂ → Prop) : Set ℝ :=
  {z | ∃ σ, C σ ∧ ∃ hd : (X - σ).IsHermitian, z = traceNorm hd}

theorem reduced_distances (B : ℕ) (C : Matrix (Labels B J) (Labels B J) ℂ → Prop) :
    traceDistances (reduced B p q r) C = distances B p q r C := by
  rw [reduced_eq_marginal h]
  ext z
  constructor
  · rintro ⟨σ,hc,hd,rfl⟩
    have hs := (marginal_hermitian B p q r).sub hd
    rw [sub_sub_cancel] at hs
    exact ⟨σ,hc,hs,rfl⟩
  · rintro ⟨σ,hc,hs,rfl⟩
    exact ⟨σ,hc,(marginal_hermitian B p q r).sub hs,rfl⟩

/-- Unconditional lower bound in the totient-weighted period model, for all
assignments of the other observed registers to the two groups. -/
theorem prime_marginal_entanglement (hpq : p < q) :
    ∃ c : ℝ, 0 < c ∧ ∀ B : ℕ, q ≤ B →
      (reduced B p q r).PosSemidef ∧ (reduced B p q r).trace = 1 ∧
      ∀ side : J → Bool,
        c * (Real.log B) ^ (Fintype.card J + 1) / B ≤
          sInf (traceDistances (reduced B p q r) (PPTstate side)) ∧
        sInf (traceDistances (reduced B p q r) (PPTstate side)) ≤
          sInf (traceDistances (reduced B p q r) separable) := by
  have hp : p.Prime := h.prime none
  have hq : q.Prime := h.prime (some none)
  have hr : ∀ i, (r i).Prime := fun i => h.prime (some (some i))
  refine ⟨gain p q r, gain_pos hp hq hr, ?_⟩
  intro B hB
  refine ⟨reduced_psd _ _ _ _, reduced_trace h (hq.pos.trans_le hB), ?_⟩
  intro side
  rw [reduced_distances h, reduced_distances h]
  exact marginal_distance hp hq hpq hr hB side

#print axioms reduced_eq_marginal
#print axioms prime_marginal_entanglement

end

/-! ## A uniform constant for all choices of the distinguished pair -/

section
variable {J : Type} [Fintype J]

variable {B p q : ℕ} {r : J → ℕ}

/-- A common constant depending only on the product and number of observed primes. -/
def uniformGain (Q n : ℕ) : ℝ :=
  (1 / Real.log ((Q : ℝ)^3)) ^ (n + 1) * (1 / (Q : ℝ)^4)

theorem uniformGain_le (hp : p.Prime) (hq : q.Prime) (hr : ∀ i, (r i).Prime) :
    0 < uniformGain (modulus p q r) (Fintype.card J) ∧
    uniformGain (modulus p q r) (Fintype.card J) ≤ gain p q r := by
  let M := modulus p q r
  let R := ∏ i, r i
  have hr0 : 0 < R := Finset.prod_pos fun i _ => (hr i).pos
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hm : p*q ≤ M := by
    unfold M modulus
    rw [← mul_assoc]
    exact Nat.le_mul_of_pos_right _ hr0
  have hqm : q ≤ M := (Nat.le_mul_of_pos_left q hp0).trans hm
  have hM : 0 < M := hq0.trans_le hqm
  have hqm' : q * R ≤ M := Nat.le_mul_of_pos_left _ hp0
  have hle : q * base q r ≤ M^3 := by
    calc
      _ = q^2 * (q * R) := by unfold base R; ring
      _ ≤ M^2 * M := Nat.mul_le_mul (Nat.pow_le_pow_left hqm _) hqm'
      _ = _ := by ring
  have hlt : 1 < q * base q r := hq.one_lt.trans_le
    (Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt (base_gt_one hq.one_lt (fun i => (hr i).pos))))
  have hlog := Real.log_pos (show (1:ℝ) < ↑(q * base q r) by exact_mod_cast hlt)
  have he := Real.log_le_log (show (0:ℝ) < ↑(q * base q r) by
    exact_mod_cast Nat.zero_lt_of_lt hlt) (show (↑(q * base q r):ℝ) ≤ (M:ℝ)^3 by exact_mod_cast hle)
  have hlog' := hlog.trans_le he
  have hf : (↑(p*q) : ℝ) ≤ M := by exact_mod_cast hm
  have hpq0 : (0:ℝ) < ↑(p*q) := by exact_mod_cast Nat.mul_pos hp0 hq0
  have hg : (1:ℝ) / (M:ℝ)^4 ≤ scale p q / (↑(p*q*M) : ℝ) := by
    unfold scale
    rw [div_div, Nat.cast_mul (p*q)]
    apply one_div_le_one_div_of_le (by positivity)
    calc
      _ = (↑(p*q) : ℝ)^3 * (M:ℝ) := by ring
      _ ≤ (M:ℝ)^3 * (M:ℝ) := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hpq0.le hf _) (by positivity)
      _ = _ := by ring
  change 0 < uniformGain M _ ∧ uniformGain M _ ≤ _
  unfold uniformGain gain
  exact ⟨by positivity, mul_le_mul (pow_le_pow_left₀ (by positivity)
    (one_div_le_one_div_of_le hlog he) _) hg (by positivity) (by positivity)⟩

/-- Uniform version. Choose any two primes across the split in increasing
order. All other coordinates can go on either side. Both the positive
constant and its logarithmic exponent depend only on the product and cardinality. -/
theorem uniform_prime_marginal_bound [DecidableEq J] (h : DistinctPrimes p q r)
    (hpq : p < q) (hB : q ≤ B) (side : J → Bool) :
    0 < uniformGain (modulus p q r) (Fintype.card J) ∧
    (reduced B p q r).PosSemidef ∧ (reduced B p q r).trace = 1 ∧
    uniformGain (modulus p q r) (Fintype.card J) *
      (Real.log B) ^ (Fintype.card J + 1) / B ≤
      sInf (traceDistances (reduced B p q r) (PPTstate side)) ∧
    sInf (traceDistances (reduced B p q r) (PPTstate side)) ≤
      sInf (traceDistances (reduced B p q r) separable) := by
  have hp : p.Prime := h.prime none
  have hq : q.Prime := h.prime (some none)
  have hr : ∀ i, (r i).Prime := fun i => h.prime (some (some i))
  have ⟨hc,hle⟩ := uniformGain_le hp hq hr
  rw [reduced_distances h, reduced_distances h]
  obtain ⟨hl,hu⟩ := marginal_distance hp hq hpq hr hB side
  refine ⟨hc, reduced_psd _ _ _ _, reduced_trace h (hq.pos.trans_le hB), ?_, hu⟩
  apply le_trans _ hl
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle
    (pow_nonneg (Real.log_natCast_nonneg _) _)) (by positivity)

#print axioms uniform_prime_marginal_bound

end

end
end SieveThreshold
