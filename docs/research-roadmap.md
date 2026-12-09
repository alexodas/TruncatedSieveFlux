## 5. Research roadmap and open questions

[↑ Back to table of contents](../README.md#table-of-contents)

This chapter contains only unresolved scientific objectives. Stable milestone IDs are not an execution schedule. M006 is the designated research target; see [§2.1](work-in-progress.md#21-current-research-target). Throughout, B ≥ 1 is the integer cutoff and C is the positive leading coefficient of the complete-period variance V(B), defined in [§1.1.1](../README.md#111-positive-linear-variance-law-for-periodic-möbius-rounding-errors). The notation O(B²) means a bound in absolute value by a fixed constant times B².

| ID | Objective | Status |
| --- | --- | --- |
| M001 | Certify or improve the leading constant C | Open |
| M002 | Improve the square-root remainder | Open |
| M003 | Bound the centered fourth moment by O(B²) | Open |
| M004 | Explore a rigorous connection to prime counting | Exploratory |
| M005 | Investigate Dirichlet-series structure and spectral asymptotics | Exploratory |
| M006 | Establish unconditional two-sided oscillations and a quarter-power barrier | Active |

### M001 — Certified leading constant

The established series for C converges absolutely. Derive computable tail bounds and rigorous rational enclosures for a finite truncation; investigate a stronger positive lower bound and possibly a closed form. The proved lower bound 1/384 is not asserted sharp. No certified decimal interval has been established. This is a natural first candidate because it uses the acquired series and positivity machinery.

### M002 — Sharper remainder

Investigate transfer of sharper squarefree counting estimates to the GCD quadratic form S(B), defined in [§1.2.2](main-result-details.md#122-proof-of-the-variance-asymptotic). Prove a uniform-in-coprimality bound and the corresponding summability estimates. Separate unconditional estimates from any conditional results; verify the precise analytic prerequisites and literature before designation. Do not assume a conjecture as a proved dependency.

### M003 — Fourth moment

The existing fourth-moment expansion and second-moment control do not establish O(B²). Investigate arithmetic four-way correlations and genuine cancellation. A stronger bound may help study the frequency of large deviations; it would not itself establish a limiting Gaussian law.

### M004 — Prime counting

Investigate whether full-period variance can be connected to the error in a sieve-based prime-counting formula at a fixed cutoff. Such a bridge is not known in this project. A variance estimate alone does not give a pointwise prime-counting estimate. Compare any proposed consequence with established estimates for π(N), the number of primes at most the positive integer N, before claiming scientific or computational improvement.

### M005 — Dirichlet-series structure and spectral asymptotics

Investigate the Dirichlet-series representation of Möbius rounding energy and its relationship with the Riemann zeta function. Study representations and certified numerical values of the associated asymptotic constants, Dickman-type laws for the distribution of recoverable arithmetic energy, and higher-order asymptotic expansions.

Investigate the analytic continuation and growth of the Dirichlet series, including the role of the zeros of the Riemann zeta function. Develop the following prospective steps, in coordination with M002:

- **M005.1 — Analytic foundations.** The initial Dirichlet-series factorization and arithmetic-factor continuation and bounds are established in [§2.2](work-in-progress.md#22-intermediate-results). Complete the remaining analytic growth estimates, principal residue and integral transforms needed for remainder bounds.
- **M005.2 — Averaged remainder.** For real X ≥ 1, set V(0) = 0 and let the averaged variance be the integral of V(⌊t⌋) over 0 ≤ t ≤ X, divided by X, where ⌊t⌋ is the greatest integer at most t. Investigate whether the Riemann hypothesis implies that this average differs from C · X/2 by O(X raised to the power 1/4 + ε) for every real ε > 0. Here the implied constant may depend on ε but not on X.
- **M005.3 — Mean-square remainder.** Investigate whether, under the Riemann hypothesis, the integral of |V(⌊t⌋) − C · t|² over X ≤ t ≤ 2X, divided by X, is O(X raised to the power 1/2 + ε) for every ε > 0. If established, derive corresponding bounds outside a set of integer cutoffs of natural density zero. Keep these averaged conclusions distinct from a pointwise remainder bound.
- **M005.4 — Pointwise remainder.** Investigate whether stronger analytic estimates can improve the established pointwise square-root remainder; do not infer a pointwise exponent of 1/4 from averaged bounds alone.
- **M005.5 — Possible converse.** Explore whether a sufficiently sharp averaged remainder estimate could imply the Riemann hypothesis. Identify and resolve possible cancellations of singularities in the Dirichlet-series factorization before asserting any equivalence.

These steps are prospective, not verified claims or a schedule. Distinguish unconditional results from conditional statements, and verify all analytic prerequisites, including transform integrability and contour shifts, and potential novelty against the existing literature.

This exploratory milestone complements M001, M002 and M004. No new theorem or improvement is asserted at this stage.

### M006 — Unconditional two-sided oscillations and the quarter-power barrier

Investigate an autonomous, unconditional oscillation theorem for the original periodic Möbius rounding variance, with a view to a possible independent Palomar submission after formal verification. Use the same leading coefficient C and variance V(B) as the first registered theorem. Set V(0) = 0. For a real X ≥ 1, define the averaged remainder R(X) as the integral of V(⌊t⌋) over 0 ≤ t ≤ X, divided by X, minus C · X/2; here ⌊t⌋ is the greatest integer at most t.

**Proposed conclusion.** There exists a real constant c > 0 such that for every real threshold X₀ ≥ 1 there are real numbers X₊ ≥ X₀ and X₋ ≥ X₀ satisfying

    R(X₊) ≥ c · X₊^(1/4),
    R(X₋) ≤ −c · X₋^(1/4).

The intended theorem assumes neither the Riemann hypothesis nor simplicity of zeta zeros, and requires no numerical zero certificate. If established, it would rule out a uniform averaged remainder with any exponent strictly below 1/4; it would not itself establish a matching upper bound or the Riemann hypothesis.

**Remaining proof and dependencies.**

The factorization, arithmetic-factor estimates, Jensen zero-count bound and unconditional existence of surviving poles are established through [§2.2.24](work-in-progress.md#2224-unconditional-poles-at-arbitrarily-large-heights). The centered Mellin identity, meromorphic continuation with preserved nonreal poles and positive real-axis regularity are established through [§2.2.33](work-in-progress.md#2233-positive-real-axis-regularity-and-unbounded-centered-poles). The positive-measure Landau principle, forced convergence and explicit reflected transform are established through [§2.2.38](work-in-progress.md#2238-explicit-continuation-of-the-positive-exponential-transform). These are no longer prospective obligations.

- Complete verification of the direct application of Landau to the modified energy remainder, excluding poles strictly to the right of real part 1/4 under an eventual one-sided bound.
- Complete verification of the quantitative comparison at a nonreal boundary pole, allowing arbitrary pole multiplicity. Deduce both signs of the energy oscillation with a common positive coefficient and apply the already established bounded-correction transfer [§2.2.3](work-in-progress.md#223-transfer-of-two-sided-quarter-power-oscillations) to the integral variance remainder.
- Audit the final statements, transitive foundational dependencies and applicable verification on the pinned toolchain. For background and novelty assessment, compare with *Voronoï summation formulas, oscillations of Riesz sums, and Ramanujan–Guinand and Cohen-type identities*, related squarefree-counting oscillation results, and the GCD-form literature.

**Status and priority.** Active research target, explicitly designated by the project lead; see [§2.1](work-in-progress.md#21-current-research-target). M005.1 supplies supporting analytic foundations. Complete the mathematical and formal verification, assess the literature and resolve the analytic dependency closure before any separate Palomar submission. The final M006 oscillation theorem is not yet established. Preserve the first registered package unchanged.
