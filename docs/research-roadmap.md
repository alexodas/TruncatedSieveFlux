## 5. Research roadmap and open questions

[↑ Back to table of contents](../README.md#table-of-contents)

This chapter contains only unresolved scientific objectives. Stable milestone IDs are not an execution schedule. The [pre-completion roadmap](https://github.com/alexodas/TruncatedSieveFlux/blob/b0389d5d6a413c208fb2d7a382d93fb4221ce039/docs/research-roadmap.md#m006--unconditional-two-sided-oscillations-and-the-quarter-power-barrier) preserves the M006 objective and prior development plan. The [pre-consolidation arithmetic–quantum roadmap](https://github.com/alexodas/TruncatedSieveFlux/blob/3a29eb28d371ddaa263fcf55c8293b006eea8e96/docs/research-roadmap.md#m012--the-arithmeticquantum-correspondence-aqc) preserves the completed three-theorem objective and its history. Throughout, B ≥ 1 is the integer cutoff and C is the positive leading coefficient of the complete-period variance V(B), defined in [§1.1.1](../README.md#111-positive-linear-variance-law-for-periodic-möbius-rounding-errors). The notation O(B²) means a bound in absolute value by a fixed constant times B².

| ID | Objective | Status |
| --- | --- | --- |
| M001 | Certify or improve the leading constant C | Open |
| M002 | Improve the square-root remainder | Open |
| M003 | Bound the centered fourth moment by O(B²) | Open |
| M004 | Explore a rigorous connection to prime counting | Exploratory |
| M005 | Investigate Dirichlet-series structure and spectral asymptotics | Exploratory |
| M007 | Assess prior work on the period-two construction | Open |
| [M008](#m008--general-arithmetic-spectrograph) | Uniform diagonal precision, finite zero certification and raw spectral cancellation | Deferred; inverse and exact spectrum consolidated |
| [M009](#m009--entanglement-in-prime-marginals) | Assess the physical prime marginal bound and its sharpness | Open assessment and sharpness questions |
| [M013](#m013--emergent-logarithmic-geometry) | Quantify convergence to the separable limit and assess distinctiveness | Open |
| [M014](#m014--optimal-quantum-protection) | Determine the largest exactly recoverable quantum code for one use of the prime-register channel and its growth | Active research target |
| — | Specialist assessment of the arithmetic–quantum correspondence and possible distributional extensions | Open; three selected statements consolidated |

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

Assess whether the construction from the period-two covariance in [§1.1.3](../README.md#113-an-exact-arithmetic-spectrograph-for-the-nontrivial-zeros-of-the-riemann-zeta-function) has an explicit precedent.

### M008 — General arithmetic spectrograph

The universal covariance inverse, sparse diagonal inverse, rational decoder and exact spectral correspondence are consolidated in [§1.1.4](../README.md#114-an-ideal-arithmetic-spectrometer-for-the-riemann-zeta-function). The project lead has deferred the following remaining questions rather than making them conditions of that completed principal theorem. No successor target within the spectrograph programme is designated.

- **Uniform diagonal precision.** The [conditional polynomial theorem](ideal-arithmetic-spectrometer.md#9-supporting-result-trading-a-larger-cutoff-for-polynomial-precision) establishes identification of positive coefficients through an integer cutoff N from common variance observations through N² with individual absolute errors strictly below 1/(160N²), provided every prime p between 53 and N admits primes u,v with p/2<u<v<p and 1/u−1/v>1/(5p). The corollary for N<53 is unconditional. Formalize the remaining prime-distribution premise, for example via Nagura's theorem, and construct and verify the corresponding enlarged-cutoff rational inverse. Do not confuse this stronger precision theorem with the already established sparse decoder's response-dependent bound.
- **Finite zero certification.** Investigate a rigorous certificate for the number of nontrivial zeta zeros inside a specified bounded contour from finitely many recovered coefficients. The [exploratory Taylor-polynomial and Rouché construction](https://github.com/alexodas/TruncatedSieveFlux/blob/d5dacb5c1a01f0f930ce97cdbfc376d7c56054f2/docs/work-in-progress.md#223-a-finite-test-for-zero-counts) is a draft, not an acquired theorem. Audit its analytic estimates and normalization constants, establish certified arithmetic and contour bounds, and verify the proof. A failed sufficient test must not be interpreted as a zero count.
- **Raw diagonal spectral cancellation.** Quantify total multiplicity lost in the Dirichlet series of the unprocessed variance increments, in contrast with the lossless decoded spectrum. The [exploratory counting argument](https://github.com/alexodas/TruncatedSieveFlux/blob/d5dacb5c1a01f0f930ce97cdbfc376d7c56054f2/docs/work-in-progress.md#224-how-much-multiplicity-can-the-variance-lose) proposes a bound using the verified arithmetic-factor zero counts, the full Riemann–von Mangoldt estimate and a zeta zero-density estimate. Verify these additional analytic dependencies and the loss bound before claiming the rate or an individual noncancellation result. Coordinate with [the remaining spectral-asymptotic questions](#m005--dirichlet-series-structure-and-spectral-asymptotics).

Assess scientific distinctiveness, priority and practical costs separately. The [original research objective and exploratory arguments](https://github.com/alexodas/TruncatedSieveFlux/blob/d5dacb5c1a01f0f930ce97cdbfc376d7c56054f2/docs/work-in-progress.md) are preserved in Git history. Only the unresolved obligations above remain active in this roadmap.

### M009 — Entanglement in prime marginals

**Registry record.** Palomar registered the [sixth principal result](../README.md#116-a-logarithmic-lower-bound-for-entanglement-in-prime-marginals) as [PALOMAR-2026-12-22-000045 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000045&version=1).

**Remaining assessment.** Review the [physical marginal theorem](prime-marginal-details.md#12138-the-distance-bound-on-the-full-physical-space) against specialist work on quantitative entanglement witnesses and arithmetic quantum states. Assess the contribution of the logarithmic gain separately from formal verification.

**Open quantitative question.** For a fixed set of s observed primes and integer cutoff B, determine whether the power s−1 of log B in the [lower bound](prime-marginal-details.md#12130-statement-and-scope) is optimal. A matching upper bound on the distance from full separability would settle this question. The separate local-cutoff questions remain outside the proved theorem.

### M013 — Emergent logarithmic geometry

The [reconstruction and separability theorem](../README.md#117-emergent-logarithmic-geometry-and-asymptotic-separability-in-prime-register-quantum-states) is consolidated. Palomar registered this result as [PALOMAR-2026-12-23-000110 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000110&version=1).

For a fixed family P of s primes, test whether the nuclear norm of the difference from the explicit limiting operator is O_P((1 + log B)^(2s)/B) as the integer cutoff B grows. This proposed rate is unproved. The distance to the nearest separable state in [M009](#m009--entanglement-in-prime-marginals) is a separate optimization problem.

Assess the combined reconstruction and convergence result against specialist literature on structured matrices and separable states. The [proof record](logarithmic-geometry.md) distinguishes established ingredients from the joint result.


### M014 — Optimal quantum protection

**Active priority.** How much quantum information can be preserved inside a single point of the reconstructed geometry? The [geometry theorem](logarithmic-geometry.md) identifies labels with identical residual supports. The [designated target](work-in-progress.md#21-current-research-target) requires a new channel with arbitrary input amplitudes.

Construct the channel, prove exact recovery on each indistinguishable class and bound the dimension of every exactly correctable subspace, including those spanning several classes. For a fixed finite set of primes, prove matching upper and lower growth bounds for the largest class and deduce the number of whole logical qubits. Approximate recovery and multiple uses are separate questions.

### Arithmetic–quantum correspondence: remaining assessment and possible extensions

The three previously selected statements are now permanent results in [§1.1.5](../README.md#115-correlation-quantum-coherence-and-multipartite-entanglement-in-truncated-möbius-systems); their supporting mathematics is in [§1.2.12](main-result-details.md#1212-correlation-quantum-coherence-and-multipartite-entanglement-in-truncated-möbius-systems).

- Assess the specific quantitative bridge between the modular rounding signal and independently defined physical operators, the prime purity limit, all-split nonseparability and the coherence-sensitive expectation against specialist literature, including [Planat and Rosu](https://arxiv.org/abs/quant-ph/0304101) and [Spector](https://empslocal.ex.ac.uk/people/staff/mrwatkin/zeta/spector1.htm).
- A multiscale Gaussian or Brownian invariance principle would require new distributional estimates beyond the proved second moments; it may be investigated only as a separate prospective question. Zero limiting covariance is not independence. No causal production of the classical signal by quantum entanglement, Bell violation, experimental advantage or speedup has been established.
- Independent specialist assessment remains open; external registration has been completed as [PALOMAR-2026-12-19-000250 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000250&version=1) and does not establish mathematical novelty.

