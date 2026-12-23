module

public import PrimeEnvironment

/-! # Exact recovery for occupied prime periods and arithmetic class bounds -/

@[expose] public section

namespace SieveThreshold.CRT.Protection

noncomputable section

variable {J : Type} [Fintype J] [DecidableEq J]
variable {B p q : ℕ} {r : J → ℕ}

/-- Only the period coordinates with positive population are used. -/
abbrev Occupied (B p q : ℕ) (r : J → ℕ) :=
  {x : Labels B J // period p q r x ≤ B}

def occupiedValue (B p q : ℕ) (r : J → ℕ) (x : Occupied B p q r) : ℕ :=
  period p q r x.val

theorem occupied_nonempty (hB : 0 < B) : Nonempty (Occupied B p q r) := by
  obtain ⟨x, hx⟩ := occupied_period_exists (p := p) (q := q) (r := r) hB
  exact ⟨⟨x, hx⟩⟩

theorem occupied_injective (hd : DistinctPrimes p q r) :
    Function.Injective (occupiedValue B p q r) := by
  intro x y he
  apply Subtype.ext
  exact (unique_label hd x.val y.val (u := 1) (v := 1) (by decide) (by decide)
    (by simp) (by simp) (by simpa only [occupiedValue, mul_one] using he)).1

def primeMaximum (B p q : ℕ) (r : J → ℕ) : ℕ :=
  maxClass B (modulus p q r) (occupiedValue B p q r)

/-- Exact dimensions and whole qubits for the same occupied basis. -/
theorem prime_optimum (hd : DistinctPrimes p q r) (hB : 0 < B) :
    Function.Injective (occupiedValue B p q r) ∧
    0 < primeMaximum B p q r ∧
    (∀ k : ℕ, recoverable B (modulus p q r) (occupiedValue B p q r) k ↔
      0 < k ∧ k ≤ primeMaximum B p q r) ∧
    (∀ n : ℕ, recoverable B (modulus p q r) (occupiedValue B p q r) (2 ^ n) ↔
      n ≤ Nat.log 2 (primeMaximum B p q r)) := by
  letI : Nonempty (Occupied B p q r) := occupied_nonempty hB
  have hm : ∀ i, 0 < occupiedValue B p q r i ∧ occupiedValue B p q r i ≤ B :=
    fun i => ⟨period_pos hd i.val, i.property⟩
  exact ⟨occupied_injective hd, maxClass_pos B (modulus p q r) (occupiedValue B p q r),
    recoverable_iff B (modulus p q r) _ hm,
    recoverable_qubits_iff B (modulus p q r) _ hm⟩

/-- A gap of a factor Q+1 forces the two residual supports to differ.
For t = floor(B/n), the separating residual integer is Q*t+1. -/
theorem same_class_ratio {Q m n : ℕ} (hQ : 0 < Q) (hm : 0 < m)
    (hn : 0 < n) (hnB : n ≤ B)
    (he : residues (B / m) Q = residues (B / n) Q) :
    n < (Q + 1) * m := by
  by_contra! hgap
  let t := B / n
  have ht : 1 ≤ t := Nat.div_pos hnB hn
  have hc : (Q * t + 1).Coprime Q := by
    let d := Nat.gcd (Q * t + 1) Q
    have h₁ : d ∣ Q * t + 1 := Nat.gcd_dvd_left _ _
    have h₂ : d ∣ Q * t := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    have h₃ : d ∣ 1 := by simpa using Nat.dvd_sub h₁ h₂
    change d = 1
    exact Nat.dvd_one.mp h₃
  have hu : Q * t + 1 ≤ B / m := by
    apply (Nat.le_div_iff_mul_le hm).mpr
    calc
      (Q * t + 1) * m ≤ (Q * t + t) * m :=
        Nat.mul_le_mul_right m (by omega)
      _ = t * ((Q + 1) * m) := by ring
      _ ≤ t * n := Nat.mul_le_mul_left _ hgap
      _ ≤ B := Nat.div_mul_le_self B n
  have hmem : Q * t + 1 ∈ residues (B / m) Q :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hu⟩, hc⟩
  rw [he] at hmem
  have hle : Q * t + 1 ≤ t := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
  have hqt : t ≤ Q * t := by simpa using Nat.mul_le_mul_right t (show 1 ≤ Q from hQ)
  omega

#print axioms prime_optimum
#print axioms same_class_ratio

/-! ## A finite upper bound by retaining one exponent modulo Q -/

theorem occupied_exponent_le (hd : DistinctPrimes p q r)
    (x : Occupied B p q r) (i : Option (Option J)) :
    expAt x.val i ≤ Nat.log 2 B := by
  have hdvd : primes p q r i ^ expAt x.val i ∣ period p q r x.val := by
    rw [product_period]
    exact Finset.dvd_prod_of_mem (fun j => primes p q r j ^ expAt x.val j)
      (Finset.mem_univ i)
  have hp := period_pos hd x.val
  have hb : 0 < B := hp.trans_le x.property
  apply (Nat.le_log_iff_pow_le (by decide : 1 < 2) hb.ne').mpr
  exact (Nat.pow_le_pow_left (hd.prime i).two_le _).trans
    ((Nat.le_of_dvd hp hdvd).trans x.property)

private theorem remainder_gap {a b Q : ℕ} (hab : a < b)
    (he : a % Q = b % Q) : a + Q ≤ b := by
  have ha := Nat.mod_add_div a Q
  have hb := Nat.mod_add_div b Q
  have hdiv : a / Q < b / Q := by
    by_contra! h
    have := Nat.mul_le_mul_left Q h
    omega
  have ht := Nat.mul_le_mul_left Q (show a / Q + 1 ≤ b / Q from hdiv)
  rw [Nat.mul_add, Nat.mul_one] at ht
  omega

private theorem first_gap_impossible (hd : DistinctPrimes p q r)
    {x y : Occupied B p q r}
    (ht : x.val.2 = y.val.2)
    (hgap : x.val.1.val + modulus p q r ≤ y.val.1.val)
    (he : residues (B / occupiedValue B p q r x) (modulus p q r) =
          residues (B / occupiedValue B p q r y) (modulus p q r)) : False := by
  have hQ : 0 < modulus p q r := by
    rw [product_modulus]
    exact Finset.prod_pos fun i _ => (hd.prime i).pos
  have hp : p.Prime := hd.prime none
  have hratio := same_class_ratio hQ (period_pos hd x.val)
    (period_pos hd y.val) y.property he
  have hpow : modulus p q r + 1 ≤ p ^ modulus p q r := by
    have aux (n : ℕ) : n + 1 ≤ p ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ]
        exact le_trans (by omega : n.succ + 1 ≤ (n + 1) * 2) (Nat.mul_le_mul ih hp.two_le)
    exact aux _
  apply (not_le_of_gt hratio)
  unfold period
  rw [ht, ← mul_assoc]
  apply Nat.mul_le_mul_right
  calc
    (modulus p q r + 1) * p ^ x.val.1.val ≤
        p ^ modulus p q r * p ^ x.val.1.val := Nat.mul_le_mul_right _ hpow
    _ = p ^ (x.val.1.val + modulus p q r) := by rw [pow_add, mul_comm]
    _ ≤ p ^ y.val.1.val := Nat.pow_le_pow_right hp.pos hgap

/-- Within one class the first exponent is determined by its remainder
modulo Q together with all other exponents. -/
theorem primeMaximum_upper (hd : DistinctPrimes p q r) (hB : 0 < B) :
    primeMaximum B p q r ≤
      modulus p q r * (Nat.log 2 B + 1) ^ (Fintype.card J + 1) := by
  letI : Nonempty (Occupied B p q r) := occupied_nonempty hB
  have hQ : 0 < modulus p q r := by
    rw [product_modulus]
    exact Finset.prod_pos fun i _ => (hd.prime i).pos
  obtain ⟨i, hi⟩ := maxClass_attained B (modulus p q r) (occupiedValue B p q r)
  let S := classAt B (modulus p q r) (occupiedValue B p q r) i
  let code : ↥S → Fin (modulus p q r) × (Option J → Fin (Nat.log 2 B + 1)) :=
    fun x => (⟨x.val.val.1.val % modulus p q r, Nat.mod_lt _ hQ⟩,
      fun j => ⟨expAt x.val.val (some j),
        Nat.lt_succ_of_le (occupied_exponent_le hd x.val (some j))⟩)
  have hinj : Function.Injective code := by
    intro x y he
    have hr : x.val.val.1.val % modulus p q r = y.val.val.1.val % modulus p q r :=
      congrArg Fin.val (congrArg Prod.fst he)
    have ht (j : Option J) :
        expAt x.val.val (some j) = expAt y.val.val (some j) :=
      congrArg Fin.val (congrFun (congrArg Prod.snd he) j)
    have htail : x.val.val.2 = y.val.val.2 :=
      Prod.ext (Fin.ext (ht none)) (funext fun j => Fin.ext (ht (some j)))
    have hs (z : ↥S) : residues (B / occupiedValue B p q r z.val) (modulus p q r) =
        residues (B / occupiedValue B p q r i) (modulus p q r) :=
      (Finset.mem_filter.mp z.property).2
    have hxy := (hs x).trans (hs y).symm
    rcases lt_trichotomy x.val.val.1.val y.val.val.1.val with h | h | h
    · exact (first_gap_impossible hd (x := x.val) (y := y.val) htail
        (remainder_gap h hr) hxy).elim
    · exact Subtype.ext (Subtype.ext (Prod.ext (Fin.ext h) htail))
    · exact (first_gap_impossible hd (x := y.val) (y := x.val) htail.symm
        (remainder_gap h hr.symm) hxy.symm).elim
  unfold primeMaximum
  rw [hi]
  have hc := Fintype.card_le_of_injective code hinj
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_option, S] using hc

#print axioms primeMaximum_upper

/-! ## Lower bound from the occupied corners of the marginal rectangles

The corner with period q times the root lies in (B/p, B]. Its residual
cutoff has at most p-1 possible values. Equal cutoffs give equal supports,
although different cutoffs need not give different supports.
-/

theorem keys_le_primeMaximum (hd : DistinctPrimes p q r) (hB : q ≤ B) :
    Fintype.card (Keys B q r) ≤ (p - 1) * primeMaximum B p q r := by
  classical
  have hp : p.Prime := hd.prime none
  have hq : q.Prime := hd.prime (some none)
  have hr : ∀ j, 0 < r j := fun j => (hd.prime (some (some j))).pos
  have corner (k : Keys B q r) :
      period p q r (rect B p q r (k, false, true)) = q * root p k := by
    simp [period_rect]
  let e : Keys B q r → Occupied B p q r := fun k =>
    ⟨rect B p q r (k, false, true), by
      rw [corner]
      exact (root_bounds hp.one_lt hq.one_lt hr hB k).2.1⟩
  have hinj : Function.Injective e := by
    intro k l he
    have hh : rect B p q r (k, false, true) = rect B p q r (l, false, true) :=
      congrArg Subtype.val he
    exact congrArg Prod.fst ((rect B p q r).injective hh)
  let S := Finset.univ.image e
  let cutoff : Occupied B p q r → ℕ := fun x => B / occupiedValue B p q r x
  have hmaps : (S : Set (Occupied B p q r)).MapsTo cutoff (Finset.Ico 1 p) := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    have hpos := period_pos hd (e k).val
    refine Finset.mem_Ico.mpr ⟨Nat.div_pos (e k).property hpos, ?_⟩
    apply (Nat.div_lt_iff_lt_mul hpos).mpr
    change B < p * period p q r (rect B p q r (k, false, true))
    rw [corner, ← mul_assoc]
    exact (root_bounds hp.one_lt hq.one_lt hr hB k).2.2
  have hfiber (t : ℕ) :
      (S.filter fun x => cutoff x = t).card ≤ primeMaximum B p q r := by
    by_cases h : (S.filter fun x => cutoff x = t).Nonempty
    · obtain ⟨i, hi⟩ := h
      have hs : (S.filter fun x => cutoff x = t) ⊆
          classAt B (modulus p q r) (occupiedValue B p q r) i := by
        intro j hj
        have he : cutoff j = cutoff i :=
          (Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hi).2.symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          congrArg (fun n => residues n (modulus p q r)) he⟩
      exact (Finset.card_le_card hs).trans (Finset.le_sup
        (f := fun x => (classAt B (modulus p q r) (occupiedValue B p q r) x).card)
        (Finset.mem_univ i))
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
      exact Nat.zero_le _
  calc
    Fintype.card (Keys B q r) = S.card := by
      simp only [S, Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ = ∑ t ∈ Finset.Ico 1 p, (S.filter fun x => cutoff x = t).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _t ∈ Finset.Ico 1 p, primeMaximum B p q r :=
      Finset.sum_le_sum fun t _ => hfiber t
    _ = _ := by simp [Nat.card_Ico]

/-- The factor on the right is fixed as B grows. -/
theorem primeMaximum_lower (hd : DistinctPrimes p q r) (hB : q ≤ B) :
    (Real.log B / Real.log (↑(q * base q r) : ℝ)) ^ (Fintype.card J + 1) ≤
      ((p - 1 : ℕ) : ℝ) * (primeMaximum B p q r : ℝ) := by
  have hq : q.Prime := hd.prime (some none)
  have hr : ∀ j, 0 < r j := fun j => (hd.prime (some (some j))).pos
  apply (log_count hq.one_lt hr hB).trans
  rw [← Nat.cast_mul]
  exact_mod_cast keys_le_primeMaximum hd hB

#print axioms keys_le_primeMaximum
#print axioms primeMaximum_lower

/-! ## Whole-qubit growth with an explicit bounded error -/

private theorem binary_rounding (n : ℕ) (hn : 0 < n) :
    (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n ∧
    Real.log n < ((Nat.log 2 n : ℝ) + 1) * Real.log 2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlo : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hhi : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have lo := Real.log_le_log (by positivity) hlo
  have hi := Real.log_lt_log hn' hhi
  rw [Real.log_pow] at lo hi
  rw [Nat.cast_add, Nat.cast_one] at hi
  exact ⟨lo, hi⟩

/-- A uniform error in whole qubits. Here d is the number of free
exponents, L is the logarithm of the lower-count base, and P and Q
are the fixed factors in the two cardinality bounds. -/
def qubitError (d : ℕ) (L P Q : ℝ) : ℝ :=
  max (Real.log P + d * Real.log L + Real.log 2)
      (Real.log Q - d * Real.log (Real.log 2 / 2)) / Real.log 2

private theorem qubit_estimate {M d : ℕ} {L P Q : ℝ}
    (hB : 2 ≤ B) (hM : 0 < M) (hL : 0 < L) (hP : 0 < P) (hQ : 0 < Q)
    (lo : (Real.log B / L) ^ d ≤ P * M)
    (hi : (M : ℝ) ≤ Q * ((Nat.log 2 B : ℝ) + 1) ^ d) :
    |(Nat.log 2 M : ℝ) - d * Real.log (Real.log B) / Real.log 2| ≤
      qubitError d L P Q := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hb
  have hb' : 0 < Real.log B := h2.trans_le hlog
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have half : 0 < Real.log 2 / 2 := by positivity
  have hl := Real.log_le_log (pow_pos (div_pos hb' hL) d) lo
  rw [Real.log_pow, Real.log_div hb'.ne' hL.ne', Real.log_mul hP.ne' hm.ne'] at hl
  have hceil : (Nat.log 2 B : ℝ) + 1 ≤ Real.log B / (Real.log 2 / 2) := by
    apply (le_div_iff₀ half).mpr
    linarith only [hlog, (binary_rounding B (by omega)).1]
  have hu := Real.log_le_log hm (hi.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hceil d) hQ.le))
  rw [Real.log_mul hQ.ne' (pow_pos (div_pos hb' half) d).ne', Real.log_pow,
    Real.log_div hb'.ne' half.ne'] at hu
  obtain ⟨hfloor, hnext⟩ := binary_rounding M hM
  unfold qubitError
  rw [le_div_iff₀ h2]
  have he (x : ℝ) : |x| * Real.log 2 = |x * Real.log 2| := by
    rw [abs_mul, abs_of_pos h2]
  rw [he, sub_mul, div_mul_cancel₀ _ h2.ne']
  apply abs_le.mpr
  constructor
  · refine le_trans (neg_le_neg (le_max_left _ _)) ?_
    linarith only [hl, hnext]
  · refine le_trans ?_ (le_max_right _ _)
    linarith only [hu, hfloor]

/-- With the primes fixed this bound is independent of the cutoff B. -/
theorem prime_qubit_growth (hd : DistinctPrimes p q r) (hB : q ≤ B) :
    |(Nat.log 2 (primeMaximum B p q r) : ℝ) -
      (Fintype.card J + 1 : ℕ) * Real.log (Real.log B) / Real.log 2| ≤
    qubitError (Fintype.card J + 1) (Real.log (↑(q * base q r) : ℝ))
      ((p - 1 : ℕ) : ℝ) (modulus p q r) := by
  have hp : p.Prime := hd.prime none
  have hq : q.Prime := hd.prime (some none)
  have hr : ∀ j, 0 < r j := fun j => (hd.prime (some (some j))).pos
  have hbase := base_gt_one hq.one_lt hr
  have hprod : 1 < q * base q r :=
    hq.one_lt.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have hmod : 0 < modulus p q r := by
    rw [product_modulus]
    exact Finset.prod_pos fun i _ => (hd.prime i).pos
  have hsub : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hpos := hq.pos.trans_le hB
  refine qubit_estimate (hq.two_le.trans hB) (prime_optimum hd hpos).2.1
    (Real.log_pos (by exact_mod_cast hprod)) (by exact_mod_cast hsub)
    (by exact_mod_cast hmod) (primeMaximum_lower hd hB) ?_
  exact_mod_cast primeMaximum_upper hd hpos

#print axioms prime_qubit_growth

/-! ## Optimal one-use quantum protection in prime registers -/

open Filter
open scoped Matrix

/-- At every positive cutoff the largest residual class fixes the exact
one-use optimum. In the physical period frame the classes are precisely
the unit-coherence classes. The quantitative bounds hold from B ≥ q. -/
theorem optimal_prime_protection (hd : DistinctPrimes p q r) :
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
  refine ⟨eventual_observed_chart hd, ?_⟩
  intro B hB
  letI : Nonempty (Occupied B p q r) := occupied_nonempty hB
  have hm : ∀ i, 0 < occupiedValue B p q r i ∧ occupiedValue B p q r i ≤ B :=
    fun i => ⟨period_pos hd i.val, i.property⟩
  obtain ⟨hinj, hpos, hdim, hbits⟩ := prime_optimum hd hB
  refine ⟨hinj, kraus_complete B (modulus p q r) _ hm,
    channel_trace B (modulus p q r) _ hm, ?_, hpos,
    maxClass_attained B (modulus p q r) (occupiedValue B p q r),
    hdim, hbits, primeMaximum_upper hd hB,
    fun hq => ⟨primeMaximum_lower hd hq, prime_qubit_growth hd hq⟩⟩
  intro s C i j
  constructor
  · rw [periodCoherence_one_iff C hB i.val j.val i.property j.property]
    unfold classAt
    constructor
    · intro hi
      exact (Finset.mem_filter.mp hi).2
    · intro he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, he⟩
  · intro X
    exact channel_physical C hB (fun k : Occupied B p q r => k.val)
      (fun k => k.property) X i j

#print axioms optimal_prime_protection

end

end SieveThreshold.CRT.Protection
