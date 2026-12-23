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

end

end SieveThreshold.CRT.Protection
