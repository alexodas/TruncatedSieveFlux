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

end

end SieveThreshold.CRT.Protection
