module

public import Mathlib
public import PrimeMarginalCRT

public section

namespace TruncatedSieveFluxGeometryComparator
open SieveThreshold SieveThreshold.CRT Filter
open scoped Topology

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
  have h := SieveThreshold.CRT.radial_geometry_separable_limit hd
  exact ⟨h.physical_model,
    h.composition,
    h.classes,
    h.orientation,
    h.rigidity,
    h.fixed_pair,
    h.nuclear,
    h.convergence,
    h.separable,
    h.persistence⟩

#print axioms radial_geometry_separable_limit
end TruncatedSieveFluxGeometryComparator
