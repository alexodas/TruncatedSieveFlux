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

#### 2.2.1. Canonical variance and bounded averaged harmonic correction

Let B be a nonnegative integer. The canonical variance V(B) is defined using the positive factorial period B!. It agrees with the variance on any positive complete common period, and V(0) = 0. Write E(B) = S(B)/12 for the normalized GCD energy and H(B) for the harmonic Möbius sum defined in §1.2.2. The exact identity is

    E(B) − V(B) = H(B)²/12.

For a function f from the nonnegative integers to the reals, a nonnegative integer N and a real r ≥ 0 with N + r > 0, define the finite cutoff average

    A(f, N, r) = (Σ f(b) + r · f(N))/(N + r),

where the sum is over b = 0,…,N−1. This average is linear, preserves nonnegativity and preserves uniform upper bounds.

For real X > 0, set N = ⌊X⌋ and r = X − N. With C the established variance coefficient, define the finite-cell remainders

    R_V(X) = A(V, N, r) − C · X/2,
    R_E(X) = A(E, N, r) − C · X/2.

The bound H(B)² ≤ 4 yields the exact uniform comparison

    0 ≤ R_E(X) − R_V(X) ≤ 1/3.

Thus the harmonic correction stays bounded under cutoff averaging, independently of X. This provides the arithmetic comparison needed for transferring unbounded oscillations from the energy to the variance. The explicit integral identity and the analytic oscillation argument are separate obligations; neither is asserted by this result.

**Formal references and status.** Verified by Lean compilation and module kernel replay (CI [#250](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48063856505)); the previously selected Comparator statement also passes. Declarations in [OscillationResearch.lean](../OscillationResearch.lean), namespace `TruncatedSieveFlux`: `canonicalVariance_eq_common_period`, `canonicalVariance_zero`, `scaledEnergy_sub_canonicalVariance`, `cutoffAverage_sub`, `cutoffAverage_nonneg`, `cutoffAverage_le_const` and `averagedRemainders_comparison`. These are supporting results, not a new selected Comparator claim.
