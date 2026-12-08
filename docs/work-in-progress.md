## 2. Work in progress

[↑ Back to table of contents](../README.md#table-of-contents)

### 2.1. Current research target

**Designated target: [M006 — Unconditional two-sided oscillations and the quarter-power barrier](research-roadmap.md#m006--unconditional-two-sided-oscillations-and-the-quarter-power-barrier).** The project lead has explicitly selected this objective. The first principal result remains consolidated in [Chapter 1](../README.md#1-research-overview-and-main-results).

**Scientific question and proposed theorem.** Does the averaged remainder of the original periodic Möbius rounding variance necessarily oscillate in both directions on at least the quarter-power scale? Let V(B) and C be the variance and its positive leading coefficient from [§1.1.1](../README.md#111-positive-linear-variance-law-for-periodic-möbius-rounding-errors), for positive integer cutoff B, and extend V by V(0) = 0. For a real X ≥ 1 define

    R(X) = (1/X) · ∫₀ˣ V(⌊t⌋) dt − C · X/2,

where the integral is over real t from 0 to X and ⌊t⌋ is the greatest integer at most t.

The target is to prove that there exists a real c > 0 such that, for every real threshold X₀ ≥ 1, there exist real X₊ ≥ X₀ and X₋ ≥ X₀ satisfying

    R(X₊) ≥ c · X₊^(1/4),
    R(X₋) ≤ −c · X₋^(1/4).

The intended conclusion is unconditional, with no assumption of the Riemann hypothesis, simplicity of zeta zeros, or numerical zero certification. It concerns the averaged remainder, not a matching upper bound or a proof of the Riemann hypothesis.

**Development plan and prerequisites.** First audit the exact available Lean statements and dependencies for the zeta zero-counting asymptotic, symmetry of zeros, Jensen's formula and the requisite analytic continuation. Then develop the GCD-energy Dirichlet-series factorization, holomorphy and uniform bounds for its arithmetic factor, the remainder's Mellin transform, the multiplicity-sensitive non-cancellation argument, and the two-sided oscillation argument. The relevant analytic foundations of M005.1 are supporting work within M006; the other M005 objectives remain open. Record each acquired and verified intermediate result below. External formalizations may be reused only after checking their mathematical statements, license, toolchain compatibility and proof dependencies; no additional unproved axioms or proof holes are permitted.

**Intended outcome and limits.** Aim for an independent principal theorem and, subject to complete verification, specialist-literature assessment and separate project-lead authorization, a possible second Palomar submission in a new package. The first registered package must remain immutable. Designation is not evidence that the theorem has been proved, formalized, independently reviewed or accepted. The feasibility of the full analytic dependency closure and the distinctiveness of the result remain to be established.

### 2.2. Intermediate results

No new intermediate results have been formally established for M006 yet. The exploratory proof outline is a development plan, not an acquired result.
