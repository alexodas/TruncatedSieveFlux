import OscillationResearch
import Zeta23.RvM.MainTerm
import Zeta23.GammaFacts.Complete

/-!
The legacy import syntax is intentional: the pinned Zeta23 port uses
ordinary imports rather than Lean's new module system. This adapter
keeps those dependencies out of the module-based arithmetic development.
-/

namespace TruncatedSieveFlux

/-! ## Unconditional zero-count input from the verified Zeta23 port -/

/-- The archived Zeta23 count and our classical count use exactly the same
zero window and multiplicity. -/
theorem energyZetaClassicalCount_eq_zeta23 (L U : ℝ) :
    energyZetaClassicalCount L U = Zeta23.Ncount L U := by
  have hw : Zeta23.zerosIn L U =
      {z : ℂ | riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧
        L < z.im ∧ z.im ≤ U} := by
    ext z
    simp only [Zeta23.zerosIn, Zeta23.IsNontrivialZero, Set.mem_setOf_eq, and_assoc]
  simp only [energyZetaClassicalCount_eq_finsum, Zeta23.Ncount, hw, Zeta23.zeroMult]

/-- The classical dyadic Riemann--von Mangoldt estimate, supplied by
Zeta23.RvM.rvM_main and the unconditional Zeta23.gammaFacts proof.
See Zeta23/LICENSE and Zeta23/NOTICE for provenance and attribution. -/
theorem energyZetaClassical_RvM :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(energyZetaClassicalCount T (2*T) : ℝ) -
        T / (2*Real.pi) * (Real.log (T/(2*Real.pi)) + 2*Real.log 2 - 1)| ≤
        C*Real.log T := by
  obtain ⟨C, T₀, hest⟩ := Zeta23.RvM.rvM_main Zeta23.gammaFacts
  refine ⟨C, T₀, ?_⟩
  intro T hT
  simpa only [Zeta23.zetaZeroConfig_N, ← energyZetaClassicalCount_eq_zeta23,
    Zeta23.ell1, Zeta23.l] using hest T hT

theorem energyZetaDyadicAsymptotic_proved : energyZetaDyadicAsymptotic :=
  energyZetaDyadicAsymptotic_of_classical_RvM energyZetaClassical_RvM

/-- Unconditionally, the continued energy Dirichlet series has genuine
poles of arbitrarily large positive ordinate in the target strip. -/
theorem energyZetaContinuation_unbounded_poles :
    ∀ H : ℝ, ∃ z : ℂ, (1/4 : ℝ) ≤ z.re ∧ z.re < 1/2 ∧ H < z.im ∧
      meromorphicOrderAt energyZetaContinuation z < 0 :=
  energyZetaContinuation_unbounded_poles_of_count energyZetaDyadicAsymptotic_proved

end TruncatedSieveFlux
