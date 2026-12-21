module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Prime marginal witnesses and critical two-register determinants

The scalar bounds `pptBlock`, `signalBlock` and `sumSignal` are the first steps
towards the trace-norm lower bound in Chapter 2. They do not yet construct
the reduced state or the disjoint family of operators.

The separate critical-window result `critical23` assumes the arithmetic
estimate `IntegerG4`. Its connection to the restricted totient sum in
ArithmeticQuantumResearch remains to be formalized.
-/

@[expose] public section
namespace SieveThreshold

def S : ℕ → ℕ
 | 0 => 0
 | n+1 => S n + if Nat.gcd (n+1) 6 = 1 then Nat.totient (n+1) else 0

noncomputable def H (x : ℝ) : ℝ := S ⌊x⌋₊

theorem monoS : Monotone S := by
  apply monotone_nat_of_le_succ
  intro n
  rw [S]
  exact Nat.le_add_right _ _

private theorem early {n k : ℕ} (h : S n = k) {y : ℝ}
    (hy : 0 ≤ y) (hu : y < (n : ℝ) + 1) : H y ≤ (k : ℝ) := by
  have hn : ⌊y⌋₊ < n+1 := (Nat.floor_lt hy).2 (by push_cast; exact hu)
  exact Nat.cast_le.mpr ((monoS (Nat.le_of_lt_succ hn)).trans_eq h)

private theorem small {y b k : ℝ} (hb : 0 ≤ b) (hy : b ≤ y)
    (hu : H y ≤ k) (hc : 1000 * k ≤ 147 * b^2) :
    1000 * H y ≤ 147 * y^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ y+b by linarith)]

set_option maxHeartbeats 4000000 in
/-- Uniform cover of all possible cutoff ratios at the critical exponent. -/
theorem corner (x : ℝ) (hx : 1 ≤ x) (ht : x < 6) :
    ∃ r : ℝ, (r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 6) ∧
       1 ≤ x*r ∧ 1000 * H (x*r) ≤ 147 * (x*r)^2 := by
  have h4 : S 4 = 1 := by decide +kernel
  have h10 : S 10 = 11 := by decide +kernel
  have h15 : S 15 = 33 := by decide +kernel
  have h22 : S 22 = 67 := by decide +kernel
  have h34 : S 34 = 167 := by decide +kernel
  have h5 : S 5 = 5 := by decide +kernel
  by_cases h4a3 : x < 4/3
  · refine ⟨3, by norm_num, by linarith, ?_⟩
    exact small (b := 3) (by norm_num) (by linarith)
      (early h4 (by linarith) (by norm_num; linarith)) (by norm_num)
  by_cases h4a2 : x < 5/2
  · refine ⟨2, by norm_num, by linarith, ?_⟩
    exact small (b := 8/3) (by norm_num) (by linarith)
      (early h4 (by linarith) (by norm_num; linarith)) (by norm_num)
  by_cases h15a6 : x < 8/3
  · refine ⟨6, by norm_num, by linarith, ?_⟩
    exact small (b := 15) (by norm_num) (by linarith)
      (early h15 (by linarith) (by norm_num; linarith)) (by norm_num)
  by_cases h4a1 : x < 5
  · refine ⟨1, by norm_num, by linarith, ?_⟩
    exact small (b := 8/3) (by norm_num) (by linarith)
      (early h4 (by linarith) (by norm_num; linarith)) (by norm_num)
  by_cases h10a2 : x < 11/2
  · refine ⟨2, by norm_num, by linarith, ?_⟩
    exact small (b := 10) (by norm_num) (by linarith)
      (early h10 (by linarith) (by norm_num; linarith)) (by norm_num)
  by_cases h22a4 : x < 23/4
  · refine ⟨4, by norm_num, by linarith, ?_⟩
    exact small (b := 22) (by norm_num) (by linarith)
      (early h22 (by linarith) (by norm_num; linarith)) (by norm_num)
  by_cases h34a6 : x < 35/6
  · refine ⟨6, by norm_num, by linarith, ?_⟩
    exact small (b := 69/2) (by norm_num) (by linarith)
      (early h34 (by linarith) (by norm_num; linarith)) (by norm_num)
  · refine ⟨1, by norm_num, by linarith, ?_⟩
    exact small (b := 35/6) (by norm_num) (by linarith)
      (early h5 (by linarith) (by norm_num; linarith)) (by norm_num)

/-- Analytic input. The theorem `extendG4` derives this real-variable bound
from `IntegerG4` and bounds on the leading coefficient. -/
def Estimate (F : ℝ → ℝ) (c : ℝ) : Prop :=
  15197/100000 ≤ c ∧ c ≤ 15200/100000 ∧
    ∀ z : ℝ, 1 ≤ z → |F z - c*z^2| ≤ z*(7 + 4*Real.log z)

theorem tail {F : ℝ → ℝ} {c : ℝ} (h : Estimate F c)
    {z : ℝ} (hz : 524288 ≤ z) :
    1518*z^2 ≤ 10000*F z ∧ 10000*F z ≤ 1522*z^2 := by
  obtain ⟨lo,hi,err⟩ := h
  have hp : 0 < z := by linarith
  have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have hl := Real.log_le_sub_one_of_pos (show 0 < z / 2^19 by positivity)
  rw [Real.log_div hp.ne' (by norm_num), Real.log_pow] at hl
  have ht : 7 + 4 * Real.log z ≤ 17/100000*z := by
    norm_num at hl
    linarith
  have hh := (abs_le.mp (err z (by linarith)))
  have hb := mul_le_mul_of_nonneg_left ht hp.le
  constructor
  · linarith [mul_le_mul_of_nonneg_right lo (sq_nonneg z)]
  · linarith [mul_le_mul_of_nonneg_right hi (sq_nonneg z), sq_nonneg z]

/-- Scalar determinant of the partially transposed two-level corner,
after removal of the local positive diagonal factors. -/
noncomputable def minor (F : ℝ → ℝ) (y u v : ℝ) : ℝ :=
  F y * F (y*u*v) - F (y*min u v)^2

set_option maxHeartbeats 1300000 in
theorem criticalMinor {c : ℝ} (h : Estimate H c)
    (x : ℝ) (hx : 1 ≤ x) (ht : x < 6) :
    ∃ r : ℝ, (r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 6) ∧
       minor H (x*r) (2^19) (3^12) < 0 := by
  obtain ⟨r, hr, hy, smallH⟩ := corner x hx ht
  refine ⟨r,hr,?_⟩
  generalize x*r = y at *
  have py : 0 < y := by linarith
  have lo := (tail h (z := y*524288) (by linarith)).1
  have hi := (tail h (z := y*524288*531441) (by linarith)).2
  have nn : 0 ≤ H y := by unfold H; positivity
  have p := mul_le_mul_of_nonneg_left hi nn
  have q := mul_le_mul_of_nonneg_right smallH (sq_nonneg (y*524288*531441))
  have b := pow_le_pow_left₀ (by positivity) lo 2
  unfold minor
  rw [min_eq_left (by norm_num : (2:ℝ)^19 ≤ 3^12)]
  norm_num
  linarith [show 0 < y^4 by positivity]

#print axioms corner
#print axioms tail
#print axioms criticalMinor

/-- G4 with the residue modulus 6. The coefficient is c, not 2*c. -/
def IntegerG4 (c : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → |(S n : ℝ) - c*(n:ℝ)^2| ≤
      (n:ℝ) * 4 * (3/2 + Real.log (n:ℝ))

theorem extendG4 {c : ℝ} (hc : 15197/100000 ≤ c) (hu : c ≤ 15200/100000)
    (hg : IntegerG4 c) : Estimate H c := by
  refine ⟨hc,hu,?_⟩
  intro z hz
  let n := ⌊z⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by norm_num; exact hz)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have he : (n:ℝ) ≤ z := Nat.floor_le (by linarith)
  have he' : z < n + (1:ℝ) := Nat.lt_floor_add_one _
  have log0 := Real.log_nonneg hn1
  have log1 := Real.log_le_log hn0 he
  have hL : (n:ℝ)*4*(3/2 + Real.log n) ≤ z*4*(3/2 + Real.log z) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hn2 : (n:ℝ)^2 ≤ z^2 := pow_le_pow_left₀ hn0.le he _
  have d0 : 0 ≤ c*(z^2-(n:ℝ)^2) := mul_nonneg (by linarith) (by linarith)
  have d1 : c*(z^2-(n:ℝ)^2) ≤ z := by
    have dd : z^2-(n:ℝ)^2 ≤ 2*z := by
      nlinarith [mul_nonneg (show 0 ≤ n+1-z by linarith) (show 0 ≤ z+n by linarith)]
    linarith [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hn2)]
  change |(S n:ℝ) - c*z^2| ≤ _
  obtain ⟨u,v⟩ := abs_le.mp (hg n hn)
  rw [abs_le]
  constructor <;> linarith

/-- Kernel in downward coordinates i,j from the top of the local box.
This is the transpose in register 3 of the matrix with entry
F (x * min (2^i * 3^j) (2^k * 3^l)), without local weights. -/
noncomputable def PT (F : ℝ → ℝ) (x : ℝ) (i j k l : ℕ) : ℝ :=
  F (x * min ((2:ℝ)^i * 3^l) ((2:ℝ)^k * 3^j))

noncomputable def detPT (F : ℝ → ℝ) (x : ℝ) (i j k l : ℕ) : ℝ :=
  PT F x i j i j * PT F x k l k l - PT F x i j k l * PT F x k l i j

theorem cornerIdentity (F : ℝ → ℝ) (x : ℝ) (i j a b : ℕ) :
    detPT F x i j (i+a) (j+b) =
      minor F (x * (2^i * 3^j)) (2^a) (3^b) := by
  have hf : 0 ≤ (2:ℝ)^i * 3^j := by positivity
  have e : min ((2:ℝ)^i * 3^(j+b)) (2^(i+a) * 3^j) =
      2^i * 3^j * min (2^a) (3^b) := by
    rw [mul_min_of_nonneg _ _ hf, min_comm, pow_add, pow_add]
    congr 1 <;> ring
  unfold detPT PT minor
  rw [min_self, min_self, min_comm ((2:ℝ)^(i+a)*3^j) _, e]
  rw [show x * (2^(i+a)*3^(j+b)) = x * (2^i * 3^j) * 2^a * 3^b by
    rw [pow_add,pow_add]; ring]
  rw [mul_assoc x (2^i*3^j) (min (2^a) (3^b)), sq]

theorem criticalBox {c : ℝ} (h : Estimate H c) {x : ℝ}
    (hx : 1 ≤ x) (ht : x < 6) {a b : ℕ} (ha : 21 ≤ a) (hb : 13 ≤ b) :
    ∃ i j : ℕ, i + 19 ≤ a ∧ j + 12 ≤ b ∧ detPT H x i j (i+19) (j+12) < 0 := by
  obtain ⟨r, hr, neg⟩ := criticalMinor h x hx ht
  have choose : ∃ i j : ℕ, i ≤ 2 ∧ j ≤ 1 ∧ r = 2^i * 3^j := by
    rcases hr with h1|h2|h3|h4|h6
    · exact ⟨0,0,by norm_num,by norm_num,by norm_num [h1]⟩
    · exact ⟨1,0,by norm_num,by norm_num,by norm_num [h2]⟩
    · exact ⟨0,1,by norm_num,by norm_num,by norm_num [h3]⟩
    · exact ⟨2,0,by norm_num,by norm_num,by norm_num [h4]⟩
    · exact ⟨1,1,by norm_num,by norm_num,by norm_num [h6]⟩
  obtain ⟨i,j,hi,hj,he⟩ := choose
  exact ⟨i,j,by omega,by omega,by rw [cornerIdentity, ← he]; exact neg⟩

/-- Critical window: the allowed local powers are at most sqrt(B).
The threshold 2^42 suffices, and no assertion of minimality is made. -/
theorem critical23 {c B : ℝ} {a b : ℕ}
    (hc : 15197/100000 ≤ c) (hu : c ≤ 15200/100000) (hg : IntegerG4 c)
    (hB : 2^42 ≤ B)
    (h2 : ((2:ℝ)^a)^2 ≤ B) (h2' : B < ((2:ℝ)^(a+1))^2)
    (h3 : ((3:ℝ)^b)^2 ≤ B) (h3' : B < ((3:ℝ)^(b+1))^2) :
    ∃ i j : ℕ, i + 19 ≤ a ∧ j + 12 ≤ b ∧
        detPT H (B / (2^a * 3^b)) i j (i+19) (j+12) < 0 := by
  have ha : 21 ≤ a := by
    by_contra bad
    have h := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show a+1 ≤ 21 by omega)
    linarith [pow_le_pow_left₀ (by positivity) h 2]
  have hb : 13 ≤ b := by
    by_contra bad
    have h := pow_le_pow_right₀ (show (1:ℝ) ≤ 3 by norm_num) (show b+1 ≤ 13 by omega)
    linarith [pow_le_pow_left₀ (by positivity) h 2]
  have hp : (0:ℝ) < 2^a*3^b := by positivity
  have lo : 1 ≤ B / (2^a * 3^b) := by
    rw [le_div_iff₀ hp]
    nlinarith [sq_nonneg ((2:ℝ)^a - 3^b)]
  have hi : B / (2^a * 3^b) < 6 := by
    rw [div_lt_iff₀ hp]
    rw [pow_succ (2:ℝ) a] at h2'
    rw [pow_succ (3:ℝ) b] at h3'
    rcases le_total ((2:ℝ)^a * 2) (3^b * 3) with h|h
    · nlinarith [mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2^a*2 by positivity)]
    · nlinarith [mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 3^b*3 by positivity)]
  exact criticalBox (extendG4 hc hu hg) lo hi ha hb

#print axioms critical23

theorem densityBounds : (15197:ℝ)/100000 ≤ 3/(2*Real.pi^2) ∧
    3/(2*Real.pi^2) ≤ 15200/100000 := by
  constructor
  · apply (le_div_iff₀ (by positivity)).2
    nlinarith [pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d6.le 2]
  · apply (div_le_iff₀ (by positivity)).2
    nlinarith [pow_le_pow_left₀ (show (0:ℝ) ≤ 3.141592 by norm_num) Real.pi_gt_d6.le 2]

/-- Count residue classes 1 and 5 modulo 6 up to n. -/
def C : ℕ → ℕ
 | 0 => 0
 | n+1 => C n + if (n+1)%6 = 1 ∨ (n+1)%6 = 5 then 1 else 0

theorem sixStep (n : ℕ) : C (n+6) = C n + 2 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [show n.succ + 6 = n+6+1 by omega, C, ih, C.eq_2 n,
        show (n+6+1)%6 = (n+1)%6 by omega]
    omega

theorem countTriple (k : ℕ) : C (3*k) = k := by
  induction k using Nat.twoStepInduction with
  | zero => decide +kernel
  | one => decide +kernel
  | more n h _ =>
    rw [show 3*(n+2) = 3*n+6 by omega, sixStep, h]

theorem uniformNegative : (C 4:ℤ)*C 288 - (C 32:ℤ)^2 = -25 := by
  have ha : C 4 = 1 := by decide +kernel
  have hb : C 32 = 11 := by decide +kernel
  have hc : C 288 = 96 := countTriple 96
  rw [ha,hb,hc]
  norm_num

/-- Scalar bound on a block of any PPT competitor. u,v are populations
at the base and forbidden corner, w the real part of its coherence. -/
theorem pptBlock {u v w t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : w^2 ≤ u*v) :
    2*t*w - t^2*u - v ≤ 0 := by
  by_cases h : 0 < u
  · apply le_of_mul_le_mul_left _ h
    rw [mul_zero]
    nlinarith [sq_nonneg (t*u-w)]
  · have : u = 0 := by linarith
    subst u
    have : w = 0 := by nlinarith
    rw [this]
    linarith

theorem signalBlock {t d z u : ℝ} (ht : 0 ≤ t) (hz : d ≤ z) (hu : t*u ≤ d) :
    t*d ≤ 2*t*z - t^2*u := by
  nlinarith [mul_le_mul_of_nonneg_left hz ht, mul_le_mul_of_nonneg_left hu ht]

#print axioms densityBounds
#print axioms countTriple
#print axioms uniformNegative
#print axioms pptBlock
#print axioms signalBlock

/-- Aggregate the scalar gaps. To use this as a trace norm bound one still
needs the disjoint-support construction and trace norm duality. -/
theorem sumSignal {ι : Type*} (I : Finset ι) (t d : ℝ)
    (u z a b w : ι → ℝ) (ht : 0 ≤ t)
    (hz : ∀ i ∈ I, d ≤ z i) (hu : ∀ i ∈ I, t*u i ≤ d)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hb : ∀ i ∈ I, 0 ≤ b i)
    (hw : ∀ i ∈ I, (w i)^2 ≤ a i*b i) :
    (I.card:ℝ)*(t*d) ≤
      ∑ i ∈ I, ((2*t*z i - t^2*u i) - (2*t*w i - t^2*a i - b i)) := by
  calc
    _ = ∑ _i ∈ I, t*d := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      linarith [signalBlock ht (hz i hi) (hu i hi),
        pptBlock (t:=t) (ha i hi) (hb i hi) (hw i hi)]

#print axioms sumSignal
end SieveThreshold
