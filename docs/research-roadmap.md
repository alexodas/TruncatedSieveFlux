## 5. Research roadmap and open questions

[↑ Back to table of contents](../README.md#table-of-contents)

This chapter contains only unresolved scientific objectives. Stable milestone IDs are not an execution schedule. The [pre-completion roadmap](https://github.com/alexodas/TruncatedSieveFlux/blob/b0389d5d6a413c208fb2d7a382d93fb4221ce039/docs/research-roadmap.md#m006--unconditional-two-sided-oscillations-and-the-quarter-power-barrier) preserves the M006 objective and prior development plan. Throughout, B ≥ 1 is the integer cutoff and C is the positive leading coefficient of the complete-period variance V(B), defined in [§1.1.1](../README.md#111-positive-linear-variance-law-for-periodic-möbius-rounding-errors). The notation O(B²) means a bound in absolute value by a fixed constant times B².

| ID | Objective | Status |
| --- | --- | --- |
| M001 | Certify or improve the leading constant C | Open |
| M002 | Improve the square-root remainder | Open |
| M003 | Bound the centered fourth moment by O(B²) | Open |
| M004 | Explore a rigorous connection to prime counting | Exploratory |
| M005 | Investigate Dirichlet-series structure and spectral asymptotics | Exploratory |
| M007 | Assess prior work on the period-two construction | Open |
| [M008](#m008--general-arithmetic-spectrograph) | Uniform diagonal precision, finite zero certification and raw spectral cancellation | Deferred; inverse and exact spectrum consolidated |
| [M012](#m012--the-arithmeticquantum-correspondence-aqc) | Establish the arithmetic correspondence between local correlations, entanglement and quantum coherence | Designated; open on the AQC research branch |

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

### M012 — The Arithmetic–Quantum Correspondence (AQC)

**Correlation, Entanglement and Coherence.** Designated as a stand-alone research objective on the dedicated AQC branch. The scientific question is whether local correlations of the original Möbius rounding signal and independently defined observables and entanglement of a coherently truncated cyclic quantum register share an exact arithmetic law. The [current research target](work-in-progress.md#21-current-research-target) specifies the three selected theorem statements, hypotheses and proof obligations.

Let B be the integer cutoff, H = ⌊B raised to the power 5/6⌋ the local window length, n a fixed positive integer and p a fixed prime. Let ρ(B,H;n) be the complete-period Pearson correlation of the normalized rounding increments at scales 1 and n; let Ψ(B) be the normalized projection of the localized cyclic-register state onto Fourier modes of fundamental period at most B. The prime subsystems are fixed by the Chinese remainder theorem. The following three objectives are selected together, not yet acquired:

- **M012.1 — The Classical–Quantum Correlation Theorem.** Establish the finite-cutoff observable identity for a bounded self-adjoint translation observable O(n,B) and the quantitative correspondence ρ(B,H;n) = √n · ⟨O(n,B)⟩ + Oₙ(B raised to the power −1/3), with common limit μ(n)/(√n · ∏(p+1)), where the product runs over primes dividing n. Include the squarefree, sign and zero cases.
- **M012.2 — The Arithmetic Entanglement Theorem.** Establish the limiting linear entropy of the reduced state for prime p, namely E(p) = 2p/(p+1)² = 2p²ρ(1,p)², where ρ(1,p) is the limiting correlation from M012.1. Verify convergence and purity independently of the wider entanglement programme; prove nonseparability across prime bipartitions of the finite pure cutoff state for B ≥ 3 as a supporting result.
- **M012.3 — The Möbius Quantum Coherence Theorem.** Construct a bounded self-adjoint, off-diagonal observable C(n,B), for n ≥ 2, using local period-sector transitions and translations. Prove ρ(1,n) = √(nφ(n)) · lim ⟨C(n,B)⟩, where φ is Euler's totient, and show that complete dephasing in the Fourier eigenbasis makes this observable's expectation vanish. Distinguish sensitivity to coherence from an entanglement witness.

**Dependencies and remaining work.** The classical mesoscopic correlation limit, both limiting variances, the explicit floor-window rate, period independence, relative and absolute density, and the finite harmonic-error restricted totient estimate are verified; see [§2.2.20](work-in-progress.md#2220-consolidated-acquired-classical-statements). The physical prime-factor CRT realization, finite tensor algebra and orthogonal global sector resolution are verified; see [§2.2.31](work-in-progress.md#2231-global-sector-projections-and-finite-tensor-algebra-verified). The divisor-label bijection and arithmetic totient weights of global sectors are verified; see [§2.2.32](work-in-progress.md#2232-arithmetic-period-labels-and-totient-weights-verified). The exact spectral-order identification of the physical global sectors is verified; see [§2.2.33](work-in-progress.md#2233-exact-spectral-meaning-of-the-global-period-projections-verified). The minimal cutoff register and its selected period labels are verified; see [§2.2.34](work-in-progress.md#2234-minimal-cutoff-register-and-selected-period-labels-verified). The actual spectral cutoff projector and normalized physical global state, with success probability D(B)/L_B, are verified; see [§2.2.35](work-in-progress.md#2235-physical-cutoff-projector-and-normalized-global-state-verified). The derived orthonormal tensor expansion of the physical cutoff state with totient amplitudes is verified; see [§2.2.36](work-in-progress.md#2236-derived-tensor-expansion-of-the-physical-cutoff-state-verified). The physical local correlation and coherence compressions are verified; see [§2.2.37](work-in-progress.md#2237-physical-local-correlation-and-coherence-compressions-verified). The full-register observable algebra, global self-adjoint observables and tensor matrix-element factorization are verified; see [§2.2.38](work-in-progress.md#2238-full-register-observable-algebra-and-physical-tensor-compression-verified). Remaining work is the logarithmic totient error and ratio bounds, local and tensor contraction bounds, exact global matrix elements and finite expectation formulas, reduced-state purity and dephasing, and the three elected quantum comparisons. No Riemann hypothesis, global rectangular covariance theorem, Gaussian limit, Brownian invariance principle or separate full quantum-entanglement milestone is a prerequisite. The verified local correlation estimate is a second-moment result, not a proof of Gaussianity. The three objectives may be verified separately with shared definitions. M009–M011 are not designated or assumed as prerequisites here; the numbering of M012 does not assert their completion.

**Scientific distinctiveness and limits.** Compare with [Planat and Rosu, *Cyclotomy and Ramanujan sums in quantum phase locking*](https://arxiv.org/abs/quant-ph/0304101) and [Spector, *Supersymmetry and the Möbius inversion function*](https://inis.iaea.org/records/jjacj-dda28). Quantum representations of Möbius and Ramanujan sums already exist. Assess the specific quantitative bridge to the rounding signal, the independent prime purity calculation and the coherence-sensitive identity against specialist literature. No priority, physical origin of Möbius, causal production of classical correlations by entanglement, Bell violation by the classical signal, quantum speedup or external registration is asserted. The coherent projection is an explicitly chosen global postselected operation, not a local operation. A broader Brownian interpretation is a possible subsequent strengthening only after a genuine invariance principle has been proved.

**Completion conditions.** Verify all three precise statements and shared estimates under the pinned toolchain and repository methodology, preserve the proof dependencies and independent verification evidence, and assess novelty before proposing scientific promotion or a Palomar candidate. No existing principal result or archived candidate is superseded.

