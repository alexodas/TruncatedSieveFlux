## 3. Scientific audience and possible relevance

[↑ Back to table of contents](../README.md#table-of-contents)

| Audience | Potential interest |
| --- | --- |
| Analytic and elementary number theory | Quantitative asymptotics for signed GCD quadratic forms and uniform squarefree counts. |
| Sieve theory | Periodic rounding discrepancies in truncated Möbius divisor sums; possible ingredients for further bounds, not a prime-counting result. |
| Probability and arithmetic statistics | Root-mean-square behavior of deterministic correlated arithmetic fluctuations; higher moments and limiting distributions remain open. |
| Inverse problems and arithmetic signal analysis | Injectivity of sparse quadratic observations on a prescribed unknown-sign class, explicit rational reconstruction and strict deterministic error bounds. |
| Quantum information and mathematical physics | Explicit cyclic-register preparation, prime-subsystem purity and nonseparability across all bipartitions, and basis-specific coherence and dephasing. |
| Lean, Mathlib and formal methods | Verified finite arithmetic reindexing, infinite-series estimates, explicit positive constants and independent statement comparison. |
| AI-for-science researchers | Reproducible human-directed research with AI-generated mathematical proofs and formal verification. |

### Mathematical significance and limits

Let B ≥ 1 be the integer cutoff, V(B) the complete-period variance, and C ≥ 1/384 its leading coefficient, as defined in [§1.1.1](../README.md#111-positive-linear-variance-law-for-periodic-möbius-rounding-errors). The exact covariance formula is useful, but by itself it says nothing about how a sum containing approximately B² signed terms grows.
The theorem determines its actual leading order, with a quantitative
remainder and a nonzero leading constant. It therefore goes beyond an
exact finite identity or an upper bound obtained by ignoring signs.

One consequence is that the root-mean-square deviation is asymptotic
to √C · √B: the ratio of √V(B) to that quantity tends to 1. The relative variance error |V(B) − C · B|/(C · B) is bounded by a constant times 1/√B. These conclusions concern full-period
averages. They do not assert that every individual error has this size,
that a fixed proportion of errors are large, or that the normalized
errors have a Gaussian distribution.

There is also a direct connection with recent work on GCD matrices.
Ahmadreza Azimifard's preprint,
[*A power-saving asymptotic for a Möbius-weighted GCD quadratic form*](https://arxiv.org/abs/2611.00525)
(31 October 2026), studies exactly the GCD quadratic form S(B) defined in [§1.2.2](main-result-details.md#122-proof-of-the-variance-asymptotic). Its stated
Theorem 1.1 gives a positive linear main term and a remainder bounded by a constant times B raised to the power 2/3 + ε, for every real ε > 0 (the constant may depend on ε). The bound proved in this repository has exponent 1/2 instead, using the coprime-pair squarefree counting
decomposition before summing the errors. Both asymptotics concern the
same function, so their leading coefficients must agree by uniqueness.
This comparison is mathematical context, not a claim of priority or a
complete literature review; the equivalence of the two series formulas
for the coefficient is not separately formalized here.

The covariance calculation itself has a known antecedent: Robert
Israel's answer to Eric Naslund,
[*A sum of fractional parts*](https://math.stackexchange.com/questions/140499/a-sum-of-fractional-parts)
(2012). The arithmetic ingredients, including Möbius inversion and
Jordan's identity, are classical. For a broader related research setting,
see Granville, Koukoulopoulos and Maynard,
[*Sieve weights and their smoothings*](https://arxiv.org/abs/1606.06781);
their objects are different from the periodic variance studied here.

The project does not claim that these classical identities are new,
that the square-root exponent is optimal or unprecedented, or that
the result has been independently accepted as publication-worthy.
An independent mathematical and bibliographic assessment is invited.

A stronger fourth-moment estimate bounded by a constant times B², which could help
control the distribution of large fluctuations, is not proved.
The second moment alone cannot establish that conclusion.

Palomar provides public verification records for the [variance law](../README.md#111-positive-linear-variance-law-for-periodic-möbius-rounding-errors) and the [combined oscillation theorem](../README.md#112-unconditional-two-sided-quarter-power-oscillations-of-averaged-möbius-rounding-variance). Independent specialist review of their originality and scientific relevance remains open.


The second principal theorem [§1.1.2](../README.md#112-unconditional-two-sided-quarter-power-oscillations-of-averaged-möbius-rounding-variance) is particularly relevant to analytic number theory and arithmetic statistics: it supplies an unconditional lower obstruction of order X^(1/4) in both directions for the cutoff-averaged variance remainder, where X is the real upper cutoff. This contrasts with the first theorem's upper estimate and limits possible improvements even after smoothing. Classical oscillations for squarefree counting, discussed in [The distribution of k-free numbers](https://arxiv.org/abs/1912.04972), are related context, not the same weighted variance. The proof combines verified Dirichlet-series factorization, multiplicity-sensitive non-cancellation and a positive-measure Landau comparison; it uses the [Zeta23 formalization](building-and-verification.md#43-palomar-and-independent-statement-verification) with attribution and compatibility adaptations. The verified statement does not establish a matching upper bound, a new prime-counting bound or a converse to the Riemann hypothesis. Specialist review of its distinctiveness remains pending.

The third principal theorem gives analytic number theorists an exact spectrum, including multiplicities, from a single column of the Möbius rounding covariance matrix. It provides a reference for studying cancellation in the Dirichlet series associated with the diagonal variance. For formal methods, it connects an average of finite modular arithmetic data to a statement about local orders of complex analytic functions. The result uses the full covariance sequence. Numerical recovery from a finite sequence and specialist assessment of scientific distinctiveness remain open. [§1.1.3](../README.md#113-an-exact-arithmetic-spectrograph-for-the-nontrivial-zeros-of-the-riemann-zeta-function)


The fourth principal theorem, [An Ideal Arithmetic Spectrometer for the Riemann Zeta Function](../README.md#114-an-ideal-arithmetic-spectrometer-for-the-riemann-zeta-function), addresses the inverse problem directly. For specialists in analytic number theory, the contribution is not the classical identity between the Möbius Dirichlet series and reciprocal zeta. It is the arithmetic information recovery preceding that identity: noncancellation of every even reference weight, the first observable cutoff of an unknown prime sign, exact and stable sparse diagonal identification and a rational decoder with a correctness theorem. The spectrum of the series formed from its output retains all nontrivial zeta zeros with their multiplicities. This separates information encoded in a quadratic observation from the poles of a series of unprocessed increments, where cancellation is still possible. The finite-data result recovers coefficients; the complete analytic spectrum requires an infinite compatible observation sequence. The theorem supplies neither a finite numerical zero-count certificate nor an algorithmic advantage over direct zeta evaluation. The [scientific account](ideal-arithmetic-spectrometer.md) explains the eight statements, the precise assumptions and additional conditional stability results. Independent formal verification has passed; priority, originality, practical value and specialist assessment remain open.

The fifth principal result, [Correlation, Quantum Coherence, and Multipartite Entanglement in Truncated Möbius Systems](../README.md#115-correlation-quantum-coherence-and-multipartite-entanglement-in-truncated-möbius-systems), may interest arithmetic statisticians, quantum information researchers and mathematical physicists. It establishes a quantitative second-moment identity between a deterministic modular rounding signal and the expectation of an independently constructed finite quantum observable. Its prime-subsystem linear entropy is evaluated independently and equals 2p²R(p)² in the limit for each fixed prime p, where R(p) is the limiting classical correlation coefficient defined in §1.1.5. The finite nonseparability proof applies across every nontrivial partition of the actual prime registers. A second, off-diagonal observable detects coherence destroyed by complete product Fourier dephasing even as the correlation expectation is preserved. This separates the measured correlation from the presence of coherence and entanglement in the specified state.

For quantum information researchers, [§1.1.6](../README.md#116-a-logarithmic-lower-bound-for-entanglement-in-prime-marginals) gives a finite-cutoff example in which every retained pair remains entangled. Its bound also gives a sufficient tolerance for trace-norm perturbations. The cost of preparing the state and estimating the test experimentally remains open.

The quantum preparation is a global coherent projection with postselection, not a local operation or a physical explanation of the classical rounding signal. Complete product Fourier dephasing yields a separable mixture, and the coherence observable is not a universal witness of entanglement. Related work on [cyclotomic quantum phases](https://arxiv.org/abs/quant-ph/0304101) and [supersymmetric Möbius inversion](https://empslocal.ex.ac.uk/people/staff/mrwatkin/zeta/spector1.htm) establishes a precedent for connecting quantum concepts with arithmetic. The precise distinctiveness of the three results, independent specialist assessment and practical relevance remain to be established. The three selected statements have passed strict independent formal comparison and are registered together as [PALOMAR-2026-12-19-000250 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000250&version=1).


**Quantum information and distance reconstruction.** The [seventh result](../README.md#117-emergent-logarithmic-geometry-and-asymptotic-separability-in-prime-register-quantum-states) gives a test case in which normalized matrix entries determine an order before any distance is chosen. Its explicit separable limit shows why this particular distance cannot certify entanglement. The reconstruction depends on the chosen period basis. The [technical account](logarithmic-geometry.md) explains the common phase and the uniform control required for convergence.

**Quantum error correction.** The [eighth result](../README.md#118-optimal-quantum-information-protection-in-truncated-prime-register-systems) gives the exact one-use code dimension of a channel built from those coherences. For researchers designing codes, the [converse](quantum-protection.md#why-every-code-obeys-the-bound) explains why allowing arbitrary isometries and active recovery cannot improve on the largest group of indistinguishable labels. Its physical usefulness depends on how accurately an implementation reproduces the environment vectors. Performance under perturbations and the cost of preparing the channel remain open.
