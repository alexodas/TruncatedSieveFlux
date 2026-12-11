## 5. Research roadmap and open questions

[↑ Back to table of contents](../README.md#table-of-contents)

This chapter contains only unresolved scientific objectives. Stable milestone IDs are not an execution schedule. The current research target is [M007](#m007--fixed-cutoff-2-arithmetic-spectrograph). The [pre-completion roadmap](https://github.com/alexodas/TruncatedSieveFlux/blob/b0389d5d6a413c208fb2d7a382d93fb4221ce039/docs/research-roadmap.md#m006--unconditional-two-sided-oscillations-and-the-quarter-power-barrier) preserves the M006 objective and prior development plan. Throughout, B ≥ 1 is the integer cutoff and C is the positive leading coefficient of the complete-period variance V(B), defined in [§1.1.1](../README.md#111-positive-linear-variance-law-for-periodic-möbius-rounding-errors). The notation O(B²) means a bound in absolute value by a fixed constant times B².

| ID | Objective | Status |
| --- | --- | --- |
| M001 | Certify or improve the leading constant C | Open |
| M002 | Improve the square-root remainder | Open |
| M003 | Bound the centered fourth moment by O(B²) | Open |
| M004 | Explore a rigorous connection to prime counting | Exploratory |
| M005 | Investigate Dirichlet-series structure and spectral asymptotics | Exploratory |
| M007 | Formalize the fixed-cutoff-2 arithmetic spectrograph formula | Designated next theorem |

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

- **M005.1 — Analytic foundations.** The Dirichlet-series factorization, arithmetic-factor continuation and bounds, principal residue and centered Mellin transform are established in [§1.2.4–§1.2.9](main-result-details.md#124-cutoff-averaging-and-transfer). Investigate additional analytic growth estimates and contour-shift bounds required for sharper remainder upper bounds.
- **M005.2 — Averaged remainder.** For real X ≥ 1, set V(0) = 0 and let the averaged variance be the integral of V(⌊t⌋) over 0 ≤ t ≤ X, divided by X, where ⌊t⌋ is the greatest integer at most t. Investigate whether the Riemann hypothesis implies that this average differs from C · X/2 by O(X raised to the power 1/4 + ε) for every real ε > 0. Here the implied constant may depend on ε but not on X.
- **M005.3 — Mean-square remainder.** Investigate whether, under the Riemann hypothesis, the integral of |V(⌊t⌋) − C · t|² over X ≤ t ≤ 2X, divided by X, is O(X raised to the power 1/2 + ε) for every ε > 0. If established, derive corresponding bounds outside a set of integer cutoffs of natural density zero. Keep these averaged conclusions distinct from a pointwise remainder bound.
- **M005.4 — Pointwise remainder.** Investigate whether stronger analytic estimates can improve the established pointwise square-root remainder; do not infer a pointwise exponent of 1/4 from averaged bounds alone.
- **M005.5 — Possible converse.** Explore whether a sufficiently sharp averaged remainder estimate could imply the Riemann hypothesis. The unconditional surviving-pole theorem and M006 comparison are established, but do not exclude cancellation of every individual off-critical-line zeta zero. Determine what further non-cancellation and analytic estimates are needed before asserting any equivalence.

These steps are prospective, not verified claims or a schedule. Distinguish unconditional results from conditional statements, and verify all analytic prerequisites, including transform integrability and contour shifts, and potential novelty against the existing literature.

This exploratory milestone complements M001, M002 and M004. No new theorem or improvement is asserted at this stage.

### M007 — Fixed-cutoff-2 arithmetic spectrograph

Formalize the Dirichlet-series identity for the rescaled increments of the complete-period covariance between the Möbius rounding signal at cutoff B and the period-two reference signal. Establish the exact pole correspondence with the nontrivial zeta zeros, including multiplicities, in the positive half-plane. The precise target, proof route and scope are in [§2.1](work-in-progress.md#21-current-research-target).

Use the established modular covariance formula from [§1.2.2](main-result-details.md#122-proof-of-the-variance-asymptotic) and the classical Möbius Dirichlet series. This supplies a reference spectrum for M005's questions about the variance on the diagonal of the covariance matrix. Assess whether the fixed-cutoff covariance construction has an explicit precedent as part of the scientific review.
