# TruncatedSieveFlux

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.23736533.svg)](https://doi.org/10.5281/zenodo.23736533)

**Formalized research on Möbius rounding errors, arithmetic inverse problems, exact spectral recovery of the Riemann zeta function, and finite arithmetic–quantum correspondences, using Lean 4 and Mathlib.**

## Executive summary

Alessandro Odasso conceived this progressive research experiment, proposes and selects its scientific objectives, directs the mathematical research and formal verification effort, and maintains the public repository. OpenAI ChatGPT (GPT-6 series) developed theorem formulations, proof strategies, mathematical proofs and Lean code under his direction. Lean and independent Comparator kernels verify mathematical statements, not novelty or scientific usefulness; independent assessment belongs to the scientific community. See [§4.4](docs/building-and-verification.md#44-human-direction-and-ai-generated-mathematics).

**Intended audience.** This project is intended for researchers in analytic and elementary number theory, arithmetic statistics, inverse problems and arithmetic signal analysis, quantum information and mathematical physics, and researchers in formal methods and AI-assisted mathematics. [Chapter 3](docs/scientific-audience.md#3-scientific-audience-and-possible-relevance) explains the relevance of the individual results and the limits of their potential applications.

The first principal theorem proves a positive linear variance law with a square-root remainder, unconditionally. It is registered in the [Palomar Registry (PALOMAR-2026-12-07-000028, version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000028&version=1).

The second principal theorem, [unconditional two-sided quarter-power oscillations of averaged Möbius rounding variance](#112-unconditional-two-sided-quarter-power-oscillations-of-averaged-möbius-rounding-variance), establishes a lower barrier for the averaged remainder and has passed Lean, NanoDa and con-ron in an independent Comparator check. Palomar registered it as [PALOMAR-2026-12-12-000034 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000034&version=1).

The [third principal theorem](#113-an-exact-arithmetic-spectrograph-for-the-nontrivial-zeros-of-the-riemann-zeta-function) obtains the complete nontrivial zeta zero spectrum, with multiplicities, from the covariance with a fixed period-two reference. The [fourth principal theorem](#114-an-ideal-arithmetic-spectrometer-for-the-riemann-zeta-function) establishes an ideal arithmetic spectrometer: every admissible covariance reference gives exact inversion, and an explicit rational decoder recovers unknown multiplicative signs from sparse, sufficiently accurate diagonal variance observations. The resulting Möbius series, formed from an infinite compatible observation sequence, recovers every nontrivial zeta zero with its full multiplicity. All eight selected statements passed independent comparison. Palomar registered the fourth principal result as [PALOMAR-2026-12-15-000034 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000034&version=1). Finite zero certification, uniform polynomial diagonal precision, cancellation in the raw variance spectrum and other research questions remain open.

The [fifth principal result](#115-correlation-quantum-coherence-and-multipartite-entanglement-in-truncated-möbius-systems) establishes three complementary identities for truncated Möbius systems: a quantitative multiscale correlation correspondence, a prime-register entropy law and nonseparability across every nontrivial bipartition, and an off-diagonal coherence measurement that vanishes under complete product Fourier dephasing while correlation is preserved. All three statements passed strict independent comparison in Lean, NanoDa and con-ron. Palomar registered the fifth principal result as [PALOMAR-2026-12-19-000250 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000250&version=1). The results are mathematical; no physical origin of the modular signal, experimental advantage or claim of priority is asserted.

The [sixth principal result](#116-a-logarithmic-lower-bound-for-entanglement-in-prime-marginals) gives a quantitative lower bound on the entanglement that survives when all but a chosen set of prime registers are discarded. Palomar registered this result as [PALOMAR-2026-12-22-000045 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000045&version=1).

The [seventh principal result](#117-emergent-logarithmic-geometry-and-asymptotic-separability-in-prime-register-quantum-states) recovers an ordered chain from the normalized coherences of a prime marginal. A single continuous, nonnegative, nontrivial length rule additive along every such chain must be logarithmic up to scale. The distances persist in a fully separable limiting state. The [independent comparison](docs/building-and-verification.md#logarithmic-geometry-verification) passed. Palomar registered this result as [PALOMAR-2026-12-23-000110 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000110&version=1).

The [eighth principal result](#118-optimal-quantum-information-protection-in-truncated-prime-register-systems) counts how many period labels occupy each point of that geometry. The largest count is the exact dimension of a quantum message recoverable after one use of the associated channel. For s fixed primes and cutoff B, the number of whole protected qubits grows as (s − 1) log₂(ln B) up to a bounded error. The [independent comparison](docs/building-and-verification.md#quantum-protection-verification) passed. Palomar registered this result as [PALOMAR-2026-12-24-000146 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000146&version=1).

## Table of contents

- [Executive summary](#executive-summary)
- [1. Research overview and main results](#1-research-overview-and-main-results)
  - [1.1. Main scientific results](#11-main-scientific-results)
    - [1.1.1. Positive linear variance law for periodic Möbius rounding errors](#111-positive-linear-variance-law-for-periodic-möbius-rounding-errors)
    - [1.1.2. Unconditional two-sided quarter-power oscillations of averaged Möbius rounding variance](#112-unconditional-two-sided-quarter-power-oscillations-of-averaged-möbius-rounding-variance)
    - [1.1.3. An Exact Arithmetic Spectrograph for the Nontrivial Zeros of the Riemann Zeta Function](#113-an-exact-arithmetic-spectrograph-for-the-nontrivial-zeros-of-the-riemann-zeta-function)
    - [1.1.4. An Ideal Arithmetic Spectrometer for the Riemann Zeta Function](#114-an-ideal-arithmetic-spectrometer-for-the-riemann-zeta-function)
    - [1.1.5. Correlation, Quantum Coherence, and Multipartite Entanglement in Truncated Möbius Systems](#115-correlation-quantum-coherence-and-multipartite-entanglement-in-truncated-möbius-systems)
      - [The Multiscale Möbius Correlation Identity](#the-multiscale-möbius-correlation-identity)
      - [The Möbius-Based Entanglement and Non-Separability Theorem](#the-möbius-based-entanglement-and-non-separability-theorem)
      - [The Möbius Off-Diagonal Coherence Theorem](#the-möbius-off-diagonal-coherence-theorem)
    - [1.1.6. A Logarithmic Lower Bound for Entanglement in Prime Marginals](#116-a-logarithmic-lower-bound-for-entanglement-in-prime-marginals)
    - [1.1.7. Emergent Logarithmic Geometry and Asymptotic Separability in Prime-Register Quantum States](#117-emergent-logarithmic-geometry-and-asymptotic-separability-in-prime-register-quantum-states)
    - [1.1.8. Optimal Quantum Information Protection in Truncated Prime-Register Systems](#118-optimal-quantum-information-protection-in-truncated-prime-register-systems)
  - [1.2. Scientific details and supporting lemmas](docs/main-result-details.md#12-scientific-details-and-supporting-lemmas)
    - [1.2.10. Fixed-cutoff covariance and exact spectral correspondence](docs/main-result-details.md#1210-fixed-cutoff-covariance-and-exact-spectral-correspondence)
    - [1.2.11. General covariance inversion and ideal arithmetic spectrometry](docs/main-result-details.md#1211-general-covariance-inversion-and-ideal-arithmetic-spectrometry)
      - [Detailed scientific account](docs/ideal-arithmetic-spectrometer.md)
    - [1.2.12. Correlation, Quantum Coherence, and Multipartite Entanglement in Truncated Möbius Systems](docs/main-result-details.md#1212-correlation-quantum-coherence-and-multipartite-entanglement-in-truncated-möbius-systems)
      - [Arithmetic estimates and multiscale comparison](docs/mobius-correlation-details.md)
      - [Physical cyclic register and cutoff projection](docs/mobius-quantum-register.md)
      - [Prime reduced states, purity and nonseparability](docs/mobius-entanglement-details.md)
      - [Off-diagonal coherence and dephasing](docs/mobius-coherence-details.md)
    - [1.2.13. Entanglement in prime marginals](docs/main-result-details.md#1213-entanglement-in-prime-marginals)
      - [One four-state test](docs/prime-marginal-details.md#12131-one-four-state-test)
      - [Disjoint supports and the logarithmic factor](docs/prime-marginal-details.md#12132-disjoint-supports-and-the-logarithmic-factor)
      - [Separate certificates for two local cutoffs](docs/prime-marginal-details.md#12133-separate-certificates-for-two-local-cutoffs)
      - [A normalized joint marginal](docs/prime-marginal-details.md#12134-a-normalized-joint-marginal)
      - [Counting the rectangles in Lean](docs/prime-marginal-details.md#12135-counting-the-rectangles-in-lean)
      - [From a matrix test to the distance theorem](docs/prime-marginal-details.md#12136-from-a-matrix-test-to-the-distance-theorem)
      - [The physical CRT marginal](docs/prime-marginal-details.md#12137-the-physical-crt-marginal)
      - [The distance bound on the full physical space](docs/prime-marginal-details.md#12138-the-distance-bound-on-the-full-physical-space)
    - [1.2.14. Logarithmic geometry and the separable limit](docs/main-result-details.md#1214-logarithmic-geometry-and-the-separable-limit)
      - [Proof and intermediate results](docs/logarithmic-geometry.md)
    - [1.2.15. Exact protection in prime registers](docs/main-result-details.md#1215-exact-protection-in-prime-registers)
      - [Protection proof and intermediate results](docs/quantum-protection.md)
- [2. Work in progress](docs/work-in-progress.md#2-work-in-progress)
  - [2.1. Current research target](docs/work-in-progress.md#21-current-research-target)
  - [2.2. Intermediate results](docs/work-in-progress.md#22-intermediate-results)
- [3. Scientific audience and possible relevance](docs/scientific-audience.md#3-scientific-audience-and-possible-relevance)
- [4. Building and verification](docs/building-and-verification.md#4-building-and-verification)
  - [4.1. Canonical Lean module catalogue](docs/building-and-verification.md#41-canonical-lean-module-catalogue)
    - [Quantum protection verification and Palomar registration](docs/building-and-verification.md#quantum-protection-verification)
    - [Logarithmic geometry verification and Palomar registration](docs/building-and-verification.md#logarithmic-geometry-verification)
    - [Prime marginal verification](docs/building-and-verification.md#prime-marginal-verification)
    - [Palomar registration — Prime marginals](docs/building-and-verification.md#prime-marginal-candidate)
  - [4.2. Lean toolchain and build commands](docs/building-and-verification.md#42-lean-toolchain-and-build-commands)
  - [4.3. Palomar and independent statement verification](docs/building-and-verification.md#43-palomar-and-independent-statement-verification)
    - [Palomar registration — Quarter-power oscillations](docs/building-and-verification.md#m006-palomar-registration)
  - [4.4. Human direction and AI-generated mathematics](docs/building-and-verification.md#44-human-direction-and-ai-generated-mathematics)
  - [4.5. Running independent verification](docs/building-and-verification.md#45-running-independent-verification)
    - [Ideal arithmetic spectrometer verification](docs/building-and-verification.md#ideal-arithmetic-spectrometer-verification)
    - [Arithmetic–Quantum Correspondence independent comparison candidate](docs/building-and-verification.md#arithmeticquantum-correspondence-independent-comparison-candidate)
    - [Palomar registration — Ideal arithmetic spectrometer](docs/building-and-verification.md#palomar-registration--ideal-arithmetic-spectrometer)
    - [Palomar registration — Correlation, quantum coherence and multipartite entanglement](docs/building-and-verification.md#palomar-registration--correlation-quantum-coherence-and-multipartite-entanglement)
- [5. Research roadmap and open questions](docs/research-roadmap.md#5-research-roadmap-and-open-questions)
  - [Entanglement in prime marginals](docs/research-roadmap.md#m009--entanglement-in-prime-marginals)
  - [Logarithmic geometry — remaining questions](docs/research-roadmap.md#m013--emergent-logarithmic-geometry)
  - [Optimal quantum protection — remaining questions](docs/research-roadmap.md#m014--optimal-quantum-protection)
- [6. Research methodology and maintenance rules](docs/maintenance-rules.md#6-research-methodology-and-maintenance-rules)
- [7. References](#7-references)

## 1. Research overview and main results

[↑ Back to table of contents](#table-of-contents)

The research studies the signed sum of fractional parts of integer quotients, using the Möbius function to determine which terms contribute and with what signs. It aims to understand the size and distribution of the resulting deterministic fluctuations and their arithmetic correlations. The first result determines the leading growth of the variance. The second identifies an unavoidable two-sided fluctuation in its cutoff-averaged remainder. The third recovers the nontrivial zeta zero spectrum from a single covariance with a fixed reference. The fourth establishes universal reference inversion and sparse, stable diagonal reconstruction with an explicit rational inverse and complete spectral correspondence. The fifth principal result connects the same rounding signal to independently constructed finite quantum observables and the entanglement of prime registers. The sixth quantifies entanglement in the reduced states of arbitrary groups of these registers. The seventh recovers a logarithmic geometry from their normalized coherences. The eighth uses the multiplicity of labels at each point to determine how much quantum information can be protected perfectly in one channel use. The [roadmap](docs/research-roadmap.md) records the remaining questions.

### 1.1. Main scientific results

This section is cumulative: each formally established principal result explicitly promoted by the project lead has its own permanent numbered subsection. New scientific results complement rather than replace earlier principal results. Supporting mathematics is in [§1.2](docs/main-result-details.md#12-scientific-details-and-supporting-lemmas).

#### 1.1.1. Positive linear variance law for periodic Möbius rounding errors

**The question.** Dividing an integer by another integer and rounding down loses a fractional part. What happens when many such rounding errors are added together with signs determined by the Möbius function? The errors are deterministic and correlated; it is not justified to assume they behave as independent random variables.

**The mathematical object.** Let B ≥ 1 be an integer cutoff, m ≥ 0 an integer, and μ(d) the Möbius function: zero if a prime square divides d, and otherwise +1 or −1 according to whether the number of distinct prime factors is even or odd (μ(1) = 1). Define the signed rounding error

    E(B, m) = Σ (μ(d) · (m mod d)/d),

where Σ sums over integers d from 1 to B, and m mod d is the nonnegative remainder of division by d. Every positive integer T divisible by 1,…,B is a period. Let Ē(B, T) be the arithmetic mean of E(B, m) for m from 0 to T−1. Define V(B) as the mean of the squared deviations (E(B, m) − Ē(B, T))² over those same integers. Both the mean and variance are independent of the chosen complete common period. See [§1.2](docs/main-result-details.md#12-scientific-details-and-supporting-lemmas) for the exact definitions and a small example.

**The theorem.** There exist real constants C ≥ 1/384 and K ≥ 0 such that, for every positive integer B and every positive common period T,

    |V(B) − C · B| ≤ K · √B.

The constants are independent of B and T. Equivalently, V(B) = C · B + O(√B), where the big-O notation means an error bounded in absolute value by a fixed constant times √B. In particular V(B)/B tends to the strictly positive number C, and the root-mean-square deviation, √V(B), divided by √C · √B tends to 1. The result is unconditional: it assumes neither the Riemann hypothesis nor any other unproved conjecture about prime distribution.

**Proof idea.** For positive integer denominators a and b at most B, the exact covariance of the unsigned fractional parts of m/a and m/b is

    (gcd(a, b)² − 1)/(12 · a · b),

where gcd is the greatest common divisor. Factoring out that common divisor converts a signed double sum into counts of squarefree integers coprime to a parameter. A uniform counting bound and a convergent divisor series give a square-root error for the resulting GCD quadratic form. A bounded harmonic correction transfers the estimate to the variance; a sum-of-squares decomposition using the second Jordan totient proves the positive lower bound for C. All these steps are proved in Lean; the full mathematical account is in [§1.2](docs/main-result-details.md#12-scientific-details-and-supporting-lemmas).

**Why this matters.** The theorem determines the actual leading order of a sum with roughly B² correlated contributions, rather than merely bounding it or expanding it into an exact identity. The relative variance error, |V(B) − C · B|/(C · B), is bounded by a constant times 1/√B. The related GCD-form asymptotic in Azimifard's [preprint](https://arxiv.org/abs/2611.00525) states a remainder bounded by a constant times B raised to the power 2/3 + ε for every real ε > 0 (the constant may depend on ε). The present square-root remainder has the smaller exponent 1/2 for the same form. This is a comparison with a particular reference, not a claim of priority, optimality or publication-level novelty.

**Scope and limits.** The theorem concerns complete-period variance. It does not determine the sharp value of C, establish a Gaussian distribution, estimate errors on arbitrary short intervals, or provide a new estimate for the number of primes. The stronger fourth-moment question remains open. See [Chapter 3](docs/scientific-audience.md) for possible relevance and limits.

**Registry record.** Registered on December 7, 2026: [PALOMAR-2026-12-07-000028 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000028&version=1). The selected theorem is `TruncatedSieveFluxComparator.variance_asymptotic`. Its complete proof passed Lean, NanoDa and con-ron. The [exact Lean proof](VarianceResearch.lean), [preserved Palomar metadata](palomar/theorem-01/formalization.yaml) and [technical evidence](docs/building-and-verification.md#43-palomar-and-independent-statement-verification) are available. The metadata is an immutable historical submission; its wording is preserved separately in the package. Registration is not independent human peer review.

#### 1.1.2. Unconditional two-sided quarter-power oscillations of averaged Möbius rounding variance

**The question.** The first theorem tells us how large the variance of a sum of Möbius-weighted rounding errors becomes. But how accurate is its linear approximation, and can averaging remove the remaining fluctuations? This second theorem answers part of that question: even after averaging over all cutoffs up to a given size, the difference from the expected straight line must repeatedly be large, in both directions.

**The mathematical object.** Let B be a nonnegative integer, and let m be a nonnegative integer. The Möbius function μ(d), for a positive integer d, is zero if d is divisible by a prime square; otherwise it is +1 or −1 according to whether d has an even or odd number of distinct prime factors, including μ(1) = 1. The signed rounding error is

    E(B, m) = Σ μ(d) · (m mod d)/d,

where Σ denotes the sum over d = 1,…,B, and m mod d is the nonnegative remainder when m is divided by d. With B = 0 the sum is empty and equal to zero.

Choose a positive integer T divisible by every integer from 1 to B. One choice is the factorial B! (the product of those integers, with 0! = 1). Let Ē(B,T) be the average of E(B,m) over m = 0,…,T−1. The variance V(B) is

    V(B) = (1/T) · Σ (E(B,m) − Ē(B,T))²,

where the sum is now over m = 0,…,T−1. This is the average squared deviation from the mean, not the variance of a random choice of cutoff. It is independent of the chosen complete common period; V(0) = 0.

The first principal theorem proves that there are constants C ≥ 1/384 and K ≥ 0 such that |V(B) − C · B| ≤ K · √B for every positive integer B. In particular C is uniquely determined by the limit of V(B)/B. In the new theorem C is this same constant, not a separately chosen fitting parameter.

**A second averaging operation.** For a real number X ≥ 1 define

    A(X) = (1/X) · ∫₀ˣ V(⌊t⌋) dt,
    R(X) = A(X) − C · X/2.

Here t is the real variable of integration, ⌊t⌋ is the greatest integer at most t, and the integral uses ordinary Lebesgue measure. A(X) averages the variance across cutoffs, rather than across the argument m of the original rounding error. It is an exact weighted sum of finitely many variances: for N = ⌊X⌋ and r = X − N,

    A(X) = (Σ V(b) + r · V(N))/X,

where b ranges over 0,…,N−1. If X is an integer, this is simply the average of V(0),…,V(X−1). The expected main term is C · X/2 because the average of the continuous linear function C · t from 0 to X is C · X/2.

**The theorem — precise meaning.** There exists a single real constant c > 0 such that, for every real threshold X₀ ≥ 1, there are real numbers X₊ ≥ X₀ and X₋ ≥ X₀ with

    R(X₊) ≥ c · X₊^(1/4),
    R(X₋) ≤ −c · X₋^(1/4).

The notation X^(1/4) denotes the positive fourth root of X. The two witnesses may be different, and can be found beyond any prescribed threshold. The constant c is independent of the threshold. In particular the averaged remainder is unbounded both above and below. In standard asymptotic notation, the result is R(X) = Ω±(X^(1/4)), with Ω± denoting the two quantified inequalities just stated. The theorem is unconditional.

**Relation to the first theorem — upper bound versus lower oscillation bound.** Both theorems use the same variance and leading coefficient C, but they study different errors.

The first theorem controls the pointwise remainder e(B) = V(B) − C · B at every positive integer cutoff B:

    −K · √B ≤ e(B) ≤ +K · √B.

Equivalently, V(B) lies between the two curves C · B − K · √B and C · B + K · √B. These are guaranteed bounds, not the actual maximum upward and downward deviations. The theorem supplies a finite expression for K, but does not determine the sharp constant or prove that either boundary is attained.

![Figure 1. Pointwise variance and its two square-root bounds around the linear main term.](docs/figures/theorem-1-vs-theorem-2.svg)

*Figure 1. The variance at every positive integer cutoff lies inside the blue corridor about the straight line C · B. The dots are synthetic illustrative values, not calculated Möbius variance data.*

The second theorem studies the deviation of the cumulative average A(X) from its own linear main term C · X/2. This is not a fixed constant or a fixed-width moving average. Its averaging interval starts at zero and grows with the real upper cutoff X. For integer X, it averages the X values V(0),…,V(X−1). The averaged remainder R(X) therefore varies with X.

The exact connection between the two remainders is

    R(X) = (1/X) · ∫₀ˣ e(⌊t⌋) dt − (C/X) · ∫₀ˣ (t − ⌊t⌋) dt.

The last term is the floor correction, whose magnitude is bounded by C since 0 ≤ t − ⌊t⌋ < 1. Using the first theorem under the integral, with e(0) = 0 and ⌊t⌋ ≤ X, yields

    |R(X)| ≤ K · √X + C ≤ (K + C) · √X     for X ≥ 1.

The following table summarizes the four constraints on the averaged remainder. Here K ≥ 0 is the error constant from the first theorem, C ≥ 1/384 is the common leading coefficient, and c > 0 is the oscillation constant from the second theorem.

| Boundary or threshold | Formula | Mathematical meaning |
| --- | --- | --- |
| Upper outer bound | +K · √X + C | R(X) never exceeds this bound, for every X ≥ 1. |
| Lower outer bound | −K · √X − C | R(X) never falls below this bound, for every X ≥ 1. |
| Positive inner threshold | +c · X^(1/4) | R(X) reaches or exceeds this threshold at arbitrarily large cutoffs X₊. |
| Negative inner threshold | −c · X^(1/4) | R(X) reaches or falls below this threshold at arbitrarily large cutoffs X₋. |

**The outer bounds must never be violated; the inner thresholds must be reached or crossed at arbitrarily large cutoffs.** The remainder need not stay outside the inner curves, nor attain the outer ones. The two witnesses X₊ and X₋ may differ. No frequency or spacing of excursions is established. Since the oscillation assertion remains true for any smaller positive c, one may choose c sufficiently small that the inner thresholds lie within the outer bounds for all X ≥ 1; this choice does not assert a sharp oscillation constant.

![Figure 2. Averaged remainder inside square-root bounds and reaching both quarter-power oscillation thresholds.](docs/figures/pointwise-to-averaged-remainder.svg)

*Figure 2. The green curve is the exact cutoff-averaged remainder (including the floor correction) of the same synthetic variance sequence as Figure 1. The outer blue curves confine it; the inner orange curves mark the oscillatory lower thresholds. The example illustrates the distinction between the bounds and the existential witnesses; it is not numerical evidence for the theorem.*

The currently established upper exponent for R(X) is 1/2, while a uniform bound with exponent smaller than 1/4 is impossible. Closing this gap is an open scientific question. The second theorem is not a matching quarter-power upper bound and does not determine the sharp constants.

**How the proof works.** The key is to replace the variance temporarily by a closely related arithmetic quantity. Let S(B) be the sum of μ(a)μ(b)gcd(a,b)²/(a b) over all positive integer pairs a,b ≤ B, where gcd denotes the greatest common divisor. Write U(B) = S(B)/12 for the normalized GCD energy. The exact variance identity from the first theorem shows that the difference between the averaged energy remainder and R(X) lies between zero and 1/3. It is enough to prove the required oscillations for the energy and then transfer them to the variance.

For positive integers n define a(n) = U(n) − U(n−1), the increment in energy. The averaged energy is a weighted sum of these increments with weights 1 − n/X for n ≤ X. The complex Dirichlet series D(z) = Σ a(n)n^(−z), summed over n ≥ 1, factorizes for Re z > 1 as

    D(z) = ζ(z) · F(z)/ζ(2z).

Here z is complex, Re z is its real part, ζ is the Riemann zeta function (given by Σ n^(−z) for Re z > 1 and continued meromorphically to the complex plane, with its pole at z = 1), and F is an explicitly defined arithmetic factor. Complex powers of positive reals use the natural logarithm. The factorization comes from the squarefree common divisors in the GCD sum.

A zero ρ of ζ can produce a singularity at z = ρ/2. Such a singularity might disappear through cancellation by ζ(z) or F(z); the proof cannot simply assume otherwise. It controls the number of zeros of F in fixed positive vertical strips by a constant times height, counts zeta zeros with multiplicity using the classical Riemann–von Mangoldt estimate, and compares the counts using the reflection symmetry of the zeros. This establishes that infinitely many genuine poles survive, at arbitrarily large imaginary parts, with real parts at least 1/4 and less than 1/2.

For the centered energy remainder R_U(t), defined like R(t) with U in place of V, the Mellin transform is the integral of R_U(t)t^(−z−1) over 1 ≤ t < ∞. Its meromorphic continuation has those nonreal poles but no positive real poles. The final argument uses positivity: if either the remainder or its negative were eventually bounded above by a sufficiently small positive multiple of t^(1/4), subtracting that signed remainder from the multiple and adding a constant would give a nonnegative weight. Landau's convergence principle and a quantitative comparison at a boundary pole then contradict the pole. The boundary argument covers arbitrary pole multiplicity. This gives both signs of the energy oscillation; the bounded correction gives both signs for the variance. The detailed mathematics and all supporting formal declarations are in [§1.2.4–§1.2.9](docs/main-result-details.md#124-cutoff-averaging-and-transfer).

**Why this theorem matters.** The first result gives an upper bound on the error of the linear variance law. The second gives a lower obstruction of a different kind: it proves that no uniform estimate of the averaged remainder with a power smaller than 1/4 can be true. In fact, if β < 1/4 and a fixed finite K′ ≥ 0 bounded |R(X)| by K′ · X^β for all sufficiently large X, the positive excursions would force c ≤ K′ · X₊^(β−1/4) at arbitrarily large X₊, an impossibility. Even a bound on just one side with a smaller power is ruled out. The result therefore gives a concrete test that any proposed refinement of the first theorem must pass.

The distinction between averaging and pointwise behavior is essential. Integrating across cutoffs smooths individual jumps in the variance, yet the obstruction survives. This identifies a persistent arithmetic feature, rather than an artifact of rounding at isolated integers. It also shows how a finite problem about correlated modular fractions becomes sensitive to nonreal singularities of an analytic function. The quarter exponent is connected to the location of half-scaled zeta zeros, and the proof establishes that cancellation cannot remove every relevant singularity. Classical oscillation results for squarefree counting provide a useful analogy, but the object here is a correlated GCD-weighted variance and its cutoff average. The related literature does not by itself establish the specific conclusion for this object. This is a mathematical contribution within the development; whether it is new in the specialist literature, or useful in further number-theoretic applications, requires independent assessment.

**What is not proved.** There is no matching quarter-power upper bound, no assertion about the frequency or spacing of excursions, no explicit numerical lower bound for c, and no implication of the Riemann hypothesis. The theorem is not a prime-counting estimate or a distribution law for the individual rounding errors. It gives a necessary limitation on approximating the averaged variance, not an optimal asymptotic formula. The remaining questions are recorded in [Chapter 5](docs/research-roadmap.md).

**Independent formal verification.** The selected theorem is `TruncatedSieveFluxOscillationComparator.variance_quarterPower_oscillation`. Its independent [Challenge](palomar/theorem-02/OscillationChallenge.lean) defines the complete-period variance and the integral using only Mathlib. The [Solution](palomar/theorem-02/OscillationSolution.lean) uses the substantive proofs. Lean, NanoDa and con-ron accepted the statement and proof, with only the permitted standard foundations. No Riemann hypothesis, simplicity assumption, or numerical zero certification is used.

**Registry record.** Palomar registered the combined statement on December 12, 2026 as [PALOMAR-2026-12-12-000034 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000034&version=1). The [preserved metadata](palomar/theorem-02/formalization.yaml) and [submission and verification evidence](docs/building-and-verification.md#m006-palomar-registration) identify the exact version. Independent human specialist review remains pending.

<details>
<summary>Exact scientific description preserved in the registered metadata</summary>

The selected theorem jointly establishes a pointwise square-root upper bound and unconditional two-sided quarter-power oscillations for the cumulative cutoff-averaged variance of periodic Möbius rounding errors. There exist real constants C ≥ 1/384, K ≥ 0 and c > 0 such that the complete-period variance V(B) satisfies |V(B) − C B| ≤ K √B for every positive integer cutoff B and every positive common period, meaning a period divisible by every integer from 1 to B. The same coefficient C centers the averaged remainder R(X) = (1/X) ∫₀ˣ V(⌊t⌋) dt − C X/2 for real X ≥ 1, where V(0) = 0 and ⌊t⌋ denotes the greatest integer at most t. Beyond every real threshold X₀ ≥ 1, there exist real X₊ ≥ X₀ and X₋ ≥ X₀ with R(X₊) ≥ c X₊^(1/4) and R(X₋) ≤ −c X₋^(1/4). These are positive and negative oscillation thresholds, not enclosing bounds. As a mathematical consequence of the pointwise estimate, integrating it and accounting for the bounded floor correction gives −K √X − C ≤ R(X) ≤ K √X + C for every X ≥ 1. Thus two outer square-root bounds confine the averaged remainder, whereas the two inner quarter-power thresholds must be reached or crossed at arbitrarily large cutoffs; c may be reduced if necessary to place the thresholds inside the outer bounds. The two outer inequalities are consequences of the selected statement, not additional explicit clauses of the Comparator theorem. The proof uses a Möbius-weighted GCD-energy Dirichlet series, unconditional nonreal poles of its centered Mellin continuation, a positive-measure Landau argument and a quantitative boundary comparison valid for arbitrary pole multiplicity. The bounded harmonic correction transfers the energy excursions to variance. No Riemann hypothesis, zero simplicity, or numerical zero certification is assumed. The result rules out a uniform averaged remainder with exponent below 1/4 but does not establish a matching quarter-power upper bound, sharp constants, excursion frequency, or a converse to the Riemann hypothesis. Mathematical originality and independent specialist review remain open assessments.

</details>

[↑ Back to table of contents](#table-of-contents)

#### 1.1.3. An Exact Arithmetic Spectrograph for the Nontrivial Zeros of the Riemann Zeta Function

**What we measure.** When we divide an integer m by a positive integer d and round down, the fraction lost is (m mod d)/d. The signal E(B,m) adds these fractions for d = 1,…,B, with each term weighted by the Möbius function μ(d) defined in §1.1.1. The nonnegative integer B is the cutoff. At B = 0 the sum is empty. The reference signal uses the same rule with cutoff 2. Because the fraction for d = 1 is zero and μ(2) = −1, the reference is zero at even m and −1/2 at odd m.

Choose a positive integer T divisible by every integer from 1 through max(B,2), the larger of B and 2. Sample both signals at m = 0,…,T−1 and subtract the mean from each. Write Y(B,T,m) for the centered signal. The centered reference takes the value +1/4 at even m and −1/4 at odd m. The covariance is the mean of the products of the two centered signals at matching positions.

    Q(B,2) = (1/T) · Σ Y(B,T,m) · Y(2,T,m),

where the sum is over m = 0,…,T−1. The value is independent of the chosen complete common period. Because half the positions are even and half are odd, Q(B,2) is one eighth of the difference between the average of E(B,m) at the even positions and its average at the odd positions. The reference thus measures exactly the part of the signal visible to a parity comparison.

**A small example.** At B = 2 the signal is the reference itself, so Q(2,2) is its variance, 1/16. Adding denominator 3 changes the signal but leaves the covariance at 1/16. Its contributions to the parity comparison balance over a common period. Denominator 6, whose weight is μ(6) = +1, changes the covariance by −1/48.

| Cutoff B | Q(B,2) | Change from the preceding cutoff |
| --- | ---: | ---: |
| 1 | 0 | 0 |
| 2 | 1/16 | +1/16 |
| 3 | 1/16 | 0 |
| 4 | 1/16 | 0 |
| 5 | 1/16 | 0 |
| 6 | 1/24 | −1/48 |
| 7 | 1/24 | 0 |

Even when the period used to compute a row grows, the measurement for that cutoff is a single number. The spectrograph is constructed from the succession of these numbers. The increment at B = 2k is multiplied by 16k, giving a coefficient c(k) for each positive integer k. In the example the increment at B = 2 gives c(1) = +1 and the increment at B = 6 gives c(3) = −1.

**The theorem.** For a complex variable z, write Re z for its real part. Form the Dirichlet series

    c(k) = 16k · [Q(2k,2) − Q(2k−1,2)],
    H₂(z) = Σ c(k) · k^(−2z),

where the series is over all positive integers k and powers use the real logarithm of the positive base k. For Re z > 1/2, the series converges absolutely and equals

    H₂(z) = 1 / [(1 − 2^(−2z)) · ζ(2z)].

Here ζ is the Riemann zeta function. The formula gives a meromorphic continuation to Re z > 0, meaning that the function extends there with isolated poles. For each point z₀ with Re z₀ > 0 and each positive integer r, H₂ has a pole of order r at z₀ **if and only if** 2z₀ is a nontrivial zero of ζ of multiplicity r. The nontrivial zeros lie in the open strip 0 < Re s < 1, where s is the argument of ζ.

The same spectrum can be read directly as zeros of a holomorphic function, meaning a complex analytic function. Use the normalization

    Z₂(z) = (2z − 1)/H₂(z)
          = (1 − 2^(−2z)) · (2z − 1) · ζ(2z),

with the value Z₂(1/2) = 1/2 at the removable point. In Re z > 0, Z₂(z₀) vanishes exactly when 2z₀ is a nontrivial zeta zero. The order of vanishing, the number of powers of z − z₀ that can be factored out locally before a nonzero value remains, is the same as the multiplicity at 2z₀. Thus every nontrivial zero ρ appears at ρ/2, with no spurious zeros in the stated half-plane. The theorem holds without the Riemann hypothesis or a simplicity assumption on the zeros.

**Why the construction works.** The covariance formula for two denominators from §1.2.2 contains the square of their greatest common divisor minus one. With one denominator fixed at 2, this quantity vanishes for an odd second denominator. At an even cutoff 2k it is 3, and the normalization gives c(k) = −μ(2k). That is μ(k) when k is odd and zero when k is even. The covariance therefore produces exactly the Möbius coefficients on odd integers, which account for every prime except 2 in the classical product for the reciprocal of zeta. Removing the factor at 2 gives the formula above.

The factor 1 − 2^(−2z) cannot vanish when Re z > 0, because 2^(−2z) has modulus strictly smaller than 1. The normalization removes the pole of ζ at argument 1 without creating a zero at z = 1/2. Multiplying by these nonzero factors and rescaling z by 2 preserve zero multiplicity at all other relevant points. The supporting proof and the formal declarations are in [§1.2.10](docs/main-result-details.md#1210-fixed-cutoff-covariance-and-exact-spectral-correspondence).

**Why this matters.** A single reference, the simplest nonconstant signal in the family, extracts enough information to represent every nontrivial zeta zero. The reciprocal-zeta identity is classical. The result identifies the concrete covariance measurement that realizes it and supplies an exact reference spectrum for the earlier variance problem. V(B) compares the centered signal at B with itself. In the Dirichlet series for its associated GCD energy, the factor multiplying 1/ζ(2z) can cancel some candidate poles. The proof of the second principal theorem shows that infinitely many of these poles survive. The fixed-cutoff covariance gives a way to ask exactly which zeros survive on the variance side and whether their full multiplicities are retained. The result concerns the entire covariance sequence and its analytic continuation. Recovering zeros from finitely many observations and determining the spectrum of the original variance remain open. [Proof of pole survival](docs/main-result-details.md#1278-unconditional-poles-at-arbitrarily-large-heights) · [Spectral questions in the roadmap](docs/research-roadmap.md#m005--dirichlet-series-structure-and-spectral-asymptotics)

**Independent formal verification.** The selected declaration is `TruncatedSieveFluxSpectrographComparator.fixed_cutoff_two_spectrograph`. The Mathlib-only Challenge specifies the covariance, Dirichlet series and zero and pole correspondences. Lean, NanoDa and con-ron accepted the proof in strict Comparator. Historical verification evidence and the candidate metadata are linked below. Specialist assessment of originality remains open. [Verification record](docs/building-and-verification.md#m007-independent-comparison-candidate) · [Candidate metadata](palomar/theorem-03/formalization.yaml)

<details>
<summary>Exact scientific description of the third principal result</summary>

The theorem gives an exact way to recover the nontrivial zeros of the Riemann zeta function from periodic Möbius rounding errors. For each nonnegative integer cutoff B, sum the fractional parts of integer divisions by denominators from 1 to B, weighted by the Möbius function. Let Q(B,2) be the covariance of this sum with the same sum at cutoff 2, averaged over any positive common period of the denominators through max(B,2). The covariance is independent of the chosen period. For each positive integer k, set c(k) = 16k · [Q(2k,2) − Q(2k−1,2)]. For complex z with Re z > 1/2, the Dirichlet series H₂(z) with terms c(k) · k^(−2z) converges absolutely and equals 1 / [(1 − 2^(−2z)) · ζ(2z)], where ζ is the Riemann zeta function. Its meromorphic continuation to Re z > 0 has a pole of order r at z exactly when 2z is a nontrivial zero of ζ of multiplicity r. The holomorphic normalization Z₂(z) = (2z − 1)/H₂(z) has the removable value 1/2 at z = 1/2. Its zeros in Re z > 0 are exactly the points ρ/2 for nontrivial zeta zeros ρ, with the same multiplicities and no spurious zeros. The theorem is unconditional. A single covariance with the fixed parity reference supplies the full spectrum and gives an exact reference for studying which zeros survive in the variance of the original rounding signal.

</details>

[↑ Back to table of contents](#table-of-contents)

#### 1.1.4. An Ideal Arithmetic Spectrometer for the Riemann Zeta Function

Can quadratic observations of a deterministic arithmetic signal recover its coefficients and the complete nontrivial zero spectrum of the Riemann zeta function? Eight Lean-verified statements establish two complementary inverse routes: arbitrary-reference covariance inversion and reconstruction from diagonal variance alone. Ideal means exact information recovery and spectral completeness, not localization of infinitely many zeros from finitely many observations.

Observations. For nonnegative integers B and m, and real coefficients a(d) at positive integers d, define Eₐ(B,m)=Σ a(d)(m mod d)/d, summed over 1≤d≤B. Here m mod d is the nonnegative remainder; an empty sum is zero. For cutoffs B,R take any positive common period T divisible by 1,…,max(B,R). Subtract each signal's mean over m=0,…,T−1; the covariance is the mean product of the centered signals. Its diagonal Vₐ(B) is their mean squared deviation at B. The complete-period covariance kernel for denominators i,j is K(i,j)=(gcd(i,j)²−1)/(12ij), where gcd is greatest common divisor. Consequently the covariance equals Σ a(i)a(j)K(i,j) over 1≤i≤B, 1≤j≤R, independently of T. Let μ be the Möbius function: μ(1)=1, μ(n)=0 when a prime square divides n, otherwise μ(n) is −1 to the power of the number of distinct prime factors. Write Q(B,R) for covariance with a=μ.

Covariance route.

1. Universal inversion. For positive integer n and reference cutoff R≥2 let W(n,R)=Σ μ(d)(gcd(n,d)²−1)/d over 1≤d≤R. Then 12n[Q(n,R)−Q(n−1,R)]=μ(n)W(n,R). The arithmetic theorem proves W(2k,R)≠0 and |W(2k,R)|≥1/L(R) for every positive integer k and every R≥2, where L(R) is the least common multiple of 1,…,R. The proof uses small-reference cases and isolation of a prime denominator via Bertrand's postulate to exclude modular cancellation. Thus
       c(k)=−24k[Q(2k,R)−Q(2k−1,R)]/W(2k,R)=−μ(2k).
   References may be chosen independently at each k, even when k shares primes with the reference.

2. Finite noisy recovery. For every 1≤k≤N, with N a positive integer, allow individual absolute errors strictly below 1/(96kL(R)) in the two covariance values, retaining exact W(2k,R). The measured quotient lies strictly within 1/2 of −μ(2k), the unique integer at distance less than 1/2. Hence all coefficients through N are recovered exactly by rounding.

3. Calibrated spectral correspondence. Let z be complex, Re z its real part, and ζ the Riemann zeta function; complex powers of positive integers use the real natural logarithm. The series H_C(z)=Σ c(k)k^(−2z), over k≥1, converges absolutely for Re z>1/2 and equals 1/[(1−2^(−2z))ζ(2z)] for arbitrary choices of references. At fixed R≥2, Q(2,R)≠0 supplies a single exact calibration: let P_R be the product of primes p≤R. For gcd(k,P_R)=1 set b_R(k)=k[Q(2k,R)−Q(2k−1,R)]/Q(2,R), and otherwise set b_R(k)=0. The coefficient is μ(k) on coprime indices. Its series H_R(z)=Σ b_R(k)k^(−2z) equals 1/[F_R(z)ζ(2z)] for Re z>1/2, where F_R(z)=∏(1−p^(−2z)) over primes p≤R. Each factor is nonzero for Re z>0. The entire normalization Z_R(z) extends (2z−1)F_R(z)ζ(2z), with Z_R(1/2)=∏(1−1/p)≠0. The quotient (2z−1)/Z_R(z) is a global meromorphic continuation of H_R. In Re z>0, the zeros of Z_R and poles of H_R are precisely ρ/2 for nontrivial zeta zeros ρ, with identical multiplicities. Nontrivial means 0<Re ρ<1; multiplicity is the order of local analytic vanishing.

Diagonal route.

4. First observable cutoff. Consider an unknown-sign model with a(1)=1, a(2)=−1, a(uv)=a(u)a(v) for coprime positive integers u,v, a(p)∈{−1,+1} at every prime p, and a(n)=0 for nonsquarefree n (integers divisible by a prime square). Odd-prime signs are not supplied to the inverse. For each odd prime p define Mₐ(p)=Σ a(j)/j over positive odd j<p. Two admissible models agreeing on earlier prime signs have identical variances at all B<2p, even if later signs differ. At 2p,
       16p²[Vₐ(2p)−Vₐ(2p−1)]=1+2p a(p)Mₐ(p).
   The response Mₐ(p) never vanishes: at p=3 it is 1, and for larger p a prime in (p/2,p) isolates a nonzero signed numerator. The two possible variance values differ by |Mₐ(p)|/(4p). Thus 2p is the first cutoff that distinguishes the sign, given agreement at earlier primes.

5. Sparse exact identification. The values Vₐ(2p) for odd primes p≤N alone uniquely determine every a(n) with 1≤n≤N. Induction over primes recovers each sign from statement 4, and multiplicativity recovers the other coefficients. No off-diagonal observations are needed.

6. Sparse noisy identification. If two admissible models a,b have a common real observation x(p) with |x(p)−Vₐ(2p)|<|Mₐ(p)|/(8p) and |x(p)−V_b(2p)|<|M_b(p)|/(8p) for every odd prime p≤N, they agree at every positive n≤N. These strict half-gaps are positive and depend only on earlier signs. This is deterministic uniqueness, not a statistical noise assumption.

7. Explicit rational decoder. Initialize the sign at two to −1 and all other prime signs to +1. Process odd primes p≤N in increasing order. Complete the current assignment to f by taking products of prime signs on squarefree integers and zero elsewhere. Compute base A=V_f(2p−1)+1/(16p²) and response C=M_f(p)/(8p). Predict +1 or −1 by choosing whichever of A+C,A−C is nearest to x(p), breaking ties in favor of +1; update the sign at p. The variance computation uses the exact finite kernel sum Σ f(i)f(j)K(i,j) over 1≤i,j≤B. For rational x all operations are executable rational arithmetic. The decoder D(x,N,n) returns the completed coefficient at n. The theorem proves D(x,N,n)=a(n) for 1≤n≤N whenever x meets the strict half-gap conditions for a. Earlier recovered signs are exact, not continuously perturbed values. The proof connects the computational kernel to actual complete-period variance.

8. Ideal arithmetic spectrometer. Exact rational observations of the Möbius signal exist. The same decoder works for every compatible unknown-sign model on every finite range. For any infinite rational sequence x compatible with μ at every cutoff, D(x,n,n)=μ(n) for all positive n. Thus the series H_D(z)=Σ D(x,n,n)n^(−2z) converges absolutely for Re z>1/2 and equals 1/ζ(2z). It has a global meromorphic continuation H_D=(2z−1)/Z, with Z entire and Z(1/2)=1, agreeing with the reciprocal away from 2z=1 as meromorphic functions. In Re z>0, Z vanishes exactly at ρ/2 for nontrivial zeta zeros ρ, preserving their multiplicities; H_D has a pole of order r there exactly when ρ has multiplicity r, for each positive integer r. There are no missing zeros or spurious poles in this half-plane. The analytic function is tied to actual decoder output, not defined by prescribing the unknown coefficients.

Logical structure (mathematical progression, not a claim of direct Lean declaration dependencies):

    Complete-period covariance kernel
      ├─ (1) Universal reference inversion
      │    ├→ (2) Stable integer recovery
      │    └→ (3) Calibrated spectrum
      └─ (4) First observable diagonal cutoff
           ├→ (5) Exact sparse identification
           ├→ (6) Noisy sparse identification
           └→ (7) Rational decoder
                 → (8) Spectrum from decoded Möbius data

    Covariance spectrum ─────┐
                             ├→ All nontrivial zeros with multiplicities
    Decoded diagonal spectrum┘

Conclusion. Both routes give complete spectral information independently. The covariance inverse permits any admissible reference; its c(k) also determine the full Möbius sequence since μ(n)=c(n) for odd n and μ(n)=−c(n/2) for even n. The diagonal inverse identifies unknown odd-prime signs from quadratic observations alone. The functions differ but H_D=(1−2^(−2z))H_C and H_D=F_R H_R as meromorphic functions. The multiplying factors are nonzero on Re z>0, preserving pole orders. Statement 3 establishes the covariance correspondence, statement 8 the diagonal data-to-spectrum theorem; their common outcome is a synthesis, not a ninth selected theorem.

Scientific scope. The known covariance kernel and classical reciprocal-zeta identity are inputs; the contribution is the arithmetic noncancellation, visibility and stable constructive inverse between them. No Riemann hypothesis is assumed. The eight statements passed strict independent comparison with the three standard Lean foundational axioms. The full spectrum requires infinitely many compatible observations, although each coefficient requires finite data. No certified finite-data zero count, unconditional uniform polynomial diagonal precision, absence of cancellation in the raw variance spectrum, or complexity advantage is claimed. Originality, priority and independent specialist assessment remain open.

Earlier registered research: the [positive linear variance law](https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000028&version=1) supplies the covariance foundation; the [two-sided quarter-power oscillation theorem](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000034&version=1) concerns the averaged remainder and surviving poles. Their asymptotic conclusions are not hypotheses of the present inverse.

**Further reading and verification.** The [previous extended description](https://github.com/alexodas/TruncatedSieveFlux/blob/3343535aad9d6ace064f3eaf9c62cd45ccd2a4a2/README.md#114-an-ideal-arithmetic-spectrometer-for-the-riemann-zeta-function) is preserved at the immutable pre-revision commit. The [full scientific account and supporting proofs](docs/ideal-arithmetic-spectrometer.md) explains all eight selected statements, their dependencies and the separately established conditional polynomial precision result. It forms part of [§1.2.11](docs/main-result-details.md#1211-general-covariance-inversion-and-ideal-arithmetic-spectrometry). The [Mathlib-only Challenge](palomar/theorem-04/GeneralSpectrographChallenge.lean), [Solution](palomar/theorem-04/GeneralSpectrographSolution.lean), [substantive Lean proof](GeneralSpectrographResearch.lean), [scientific metadata](palomar/theorem-04/formalization.yaml) and [verification record](docs/building-and-verification.md#ideal-arithmetic-spectrometer-verification) are available. This principal result is promoted by the project lead and has passed independent formal comparison.

**Registry record.** Registered on December 15, 2026: [PALOMAR-2026-12-15-000034 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000034&version=1).

[↑ Back to table of contents](#table-of-contents)

#### 1.1.5. Correlation, Quantum Coherence, and Multipartite Entanglement in Truncated Möbius Systems

These three theorems connect the correlations of a deterministic arithmetic signal to the expectations of two independently defined observables of a coherently prepared finite quantum state and to the entanglement of its prime registers. The signal is built from modular rounding errors; the state is built from a cyclic translation and its period projections. The same arithmetic coefficient emerges from both constructions, without inserting it into the definition of the quantum state.

Let μ be the Möbius function (zero on integers divisible by a prime square, otherwise ±1 according to the parity of the number of distinct prime factors; μ(1)=1) and φ Euler's totient (the number of residues coprime to its positive integer argument). Let B be a positive integer cutoff and n a positive integer scale. Write D(B)=Σ_{1≤d≤B} φ(d), S_q(X)=Σ_{1≤d≤X, gcd(d,q)=1} φ(d) for a positive integer q and a nonnegative integer X, and R(n)=μ(n)/(√n · ∏_{p|n}(p+1)), where the product runs over distinct prime divisors. The physical register has dimension L_B=lcm(1,…,B). The state |Ψ_B⟩ is the normalized projection of its residue-zero ket onto the translation sectors of exact period at most B. The correlation observable O(n,B) and the off-diagonal coherence observable C(n,B) are independently constructed from the local prime-register translations, period projections and transitions.

##### The Multiscale Möbius Correlation Identity

**What is being compared?** The first result asks whether the small-scale fluctuations of the same arithmetic signal, observed at two different denominator scales, have a predictable correlation. This is different from the first principal result, which describes the variance of a sum extending from 1 to an increasing cutoff. Here we retain only the increments between nearby cutoffs. The width of each window grows, but its relative width becomes small.

For a positive integer denominator d and residue m define the centered rounding error

    f_d(m) = (m mod d)/d − (d−1)/(2d).

Its mean over a complete period is zero. Put X(B,m)=Σ_{1≤d≤B} μ(d)f_d(m), with X(0,m)=0. For a positive integer scale r and positive integer window width H, put

    Z_r(B,H;m) = [X(r(B+H),m) − X(rB,m)]/√(rH).

For the comparison take r=1 and r=n. The same integer m is used in each sum. Average uniformly over m=0,…,T−1, where T is any positive common period of the two sets of denominators; the formal statements use T=(n(B+H))!. The means are zero, so the covariance is the mean of Z₁Z_n, and the two variances are the means of their squares. The Pearson coefficient ρ(B,H;n) divides that covariance by the product of the two standard deviations. This measures a deterministic relationship under uniform sampling, not a correlation between independent random sources.

**How the quantum model is constructed.** The coordinate vectors |x⟩, for x modulo L_B, form an orthonormal basis of a complex Hilbert space. The shift T sends |x⟩ to |x+1 mod L_B⟩. Its eigenvalues are roots of unity; their multiplicative orders are the exact periods of the eigenvectors. Denote the orthogonal projection onto period d by P_d. The projections are constructed using differences of congruence-averaging projections, not by using Möbius weights as prescribed expectations. The state is prepared by starting at the localized coordinate ket |0⟩, applying P_{≤B}=Σ_{d≤B}P_d, and normalizing the output. This is a global coherent postselection, with success probability D(B)/L_B. The retained subspace contains φ(d) independent modes for each 1≤d≤B.

The Chinese remainder theorem splits a coordinate modulo L_B into one coordinate modulo p^E_p(B) for every prime p≤B, where E_p(B) is the largest integer e with p^e≤B. It identifies the physical space with the tensor product of these prime registers. In a local register, let T_p be the shift by one, P_{p,k} its projection onto exact period p^k and |k⟩\_p the normalized projection of the localized residue-zero ket onto that sector. These vectors for k=0,…,E_p(B) are orthonormal. In particular |0⟩\_p here is the uniform period-one vector, not the localized coordinate ket. If v_p(d) denotes the exponent of p in d, the actual state has the derived expansion

    |Ψ_B⟩ = Σ_{1≤d≤B} √(φ(d)/D(B)) · ⊗_{p≤B}|v_p(d)⟩_p.

The symbol ⊗ means tensor product. The coefficients are positive, and their squared sum is one. They follow from the physical projector, rather than being assumed as a probability distribution. See the [physical register construction](docs/mobius-quantum-register.md) for all projection, order, normalization and tensor identities.

**The correlation measurement.** Let U_p=(T_p+T_p†)/2, the Hermitian part of translation, where † denotes the conjugate transpose. For n≤B, use e_p=v_p(n) at each prime dividing n. Set P_{p,≥e_p}=Σ_{k≥e_p}P_{p,k}, with k no larger than E_p(B). The correlation operator is

    O(n,B) = ⊗_{p|n}(P_{p,≥e_p} U_p),

with identity at every unselected prime. For n=1 the tensor is the identity on the whole space. The shift commutes with the sector projections, so this is a self-adjoint operator. It is a contraction: it does not increase the Euclidean norm of any ket, including entangled kets. The quantity ⟨O(n,B)⟩_B is its real expectation in the normalized state. The observable measures a translation within selected period sectors, not transitions between sectors.

**The Multiscale Möbius Correlation Identity — statement.** For every B≥n≥1, the physical cutoff state is normalized, the retained dimension is D(B)=S₁(B), O(n,B) is self-adjoint and contractive, and its exact real expectation in |Ψ_B⟩ is μ(n)S_n(⌊B/n⌋)/D(B). Let ρ(B,H;n) be the Pearson correlation of the centered Möbius rounding sums over denominator windows (B,B+H] and (nB,n(B+H)], with the respective sums divided by √H and √(nH) and averaged over a common complete period. For H_B=⌊B^(5/6)⌋, the actual two variances are eventually positive, ρ(B,H_B;n) and √n⟨O(n,B)⟩_B both tend to R(n), and their absolute difference is eventually at most (4A(n)+6K(n))B^(−1/3), with explicit nonnegative constants A(n), K(n). The scaled quantum expectation differs from R(n) by at most K(n)(7/2+log B)/B eventually. More generally, for any eventually positive integer window H(B) with H(B)/B→0 and √B/H(B)→0, both variances are eventually positive and the discrepancy is at most A(n)[B⁻²+H(B)²/B²+√B/H(B)] + K(n)(7/2+log B)/B. R(1)=1; R(n) is nonzero exactly for squarefree n, with sign (−1) raised to the number of its distinct prime factors.

The constants are explicit: write δ(q)=(6/π²)∏_{p|q}p/(p+1), τ(q) for the number of positive divisors of q, c(n)=μ(n)δ(n)/(12n√n), s=c(1)=1/(2π²), and a(q,j)=δ(q)/(δ(1)j²) for positive integers q,j. Then A(n)=(2/s)[n(n+1)+τ(n)+1+4|c(n)|/s] and K(n)=√n|μ(n)|(4/δ(1))[τ(n)+|a(n,n)|]. Here log is the natural logarithm, ⟨A⟩_B is the expectation ⟨Ψ_B|A|Ψ_B⟩ of an operator A, and the floor ⌊x⌋ is the greatest integer at most x. “Eventually” means for all sufficiently large integer B with the other parameters fixed.

**Why the identity holds.** The exact classical covariance of f_a and f_b on a common period is (gcd(a,b)²−1)/(12ab). The double sum of signed covariances separates into the pairs b=na, which are in exact proportion, and all other pairs. Away from this proportionality the greatest common divisor divides b−na and cannot exceed nH. Counting multiples in the two windows bounds the entire off-proportion contribution. On the proportional line the Möbius product reduces to μ(n) times a squarefree coprimality indicator. The difference of two squarefree counts therefore gives the leading covariance, with coefficient c(n). The variance estimate is the same computation at n=1. These estimates give both variances the common positive limit s, and division by their standard deviations produces c(n)/s=R(n). In particular, if r(B,H)=B⁻²+H²/B²+√B/H, each normalized variance differs from s by at most 4r(B,H) for 1≤H≤B. When 4r(B,H)≤s/2, both are positive and |ρ−R(n)|≤A(n)r(B,H). The general window conditions make this inequality applicable eventually. The floor window balances the two window-dependent errors, so r(B,H_B)≤4B^(−1/3).

The quantum calculation is different. In the normalized vector of a local period p^k the translation has expectation μ(p^k)/φ(p^k); this follows by counting roots of unity of exact order p^k, or equivalently from the translated physical projection. The numerator is 1 at k=0, −1 at k=1 and zero for k≥2. Its matrix elements between distinct product period vectors vanish. If n contains a squared prime, all selected terms vanish. Otherwise a term survives only when the exponent at every selected prime is exactly one. Write its total period as d=nm, with m coprime to n. Multiplying the original state weights and the local translation expectations cancels the totient factors on those selected primes. The surviving sum is precisely μ(n)S_n(⌊B/n⌋)/D(B). It is therefore an exact finite identity, not only an asymptotic agreement.

The final connection is arithmetic. Restricted squarefree counts have density δ(q), and the restricted totient sum has leading term δ(q)X²/2 with explicit logarithmic error. The same density appears in these two calculations. In the ratio S_n(⌊B/n⌋)/D(B), the common normalization gives limit δ(n)/(δ(1)n²). Multiplication by √nμ(n) yields R(n). Combining the logarithmic quantum estimate with the classical estimate proves the displayed rates; the proof controls the floor in B/n as well as that in H_B. The [complete arithmetic account](docs/mobius-correlation-details.md) gives the finite bounds, all constants and formal references.

As an illustration, R(2)=−1/(3√2)≈−0.236; R(6)=1/(12√6)≈0.0340; R(4)=0. These are limiting Pearson coefficients, not predictions of individual fluctuations. At n=1 the correlation is self-correlation and the quantum operator is identity. The sign and squarefree support are genuinely arithmetic. The equality relates two independently computed expectations, not an equality of random variables or a claim that the classical signal is quantum mechanical.

**Why this matters.** The theorem establishes a quantitative link between correlations in a deterministic arithmetic signal and the expectation of an observable in an independently constructed quantum register.

![Two independent routes to the same arithmetic correlation limit](docs/figures/mobius-multiscale-correlation.svg)

##### The Möbius-Based Entanglement and Non-Separability Theorem

**What is entangled?** The same cutoff state is a pure state on a tensor product of prime registers. Each prime register contains all its residue coordinates, not only the normalized period-sector vectors used in the expansion. If there are two or more prime registers, a state may or may not be a product across a chosen split. For example, a factorization between one prime and the rest would mean that all amplitudes could be written as the product of a vector on that prime and a vector on its complementary register. The complementary vector is allowed to be entangled internally. This distinction is essential: a statement about one prime and all the others is not a statement about a pair of primes.

The cutoff constraint d≤B is global. In the tensor expansion it becomes a restriction on the product of all local periods p^k. A tuple of periods may be allowed when its entries are used separately but forbidden when they are combined. This restriction is the source of the non-product structure of the coherent state. The theorem quantifies the entanglement of one prime with its complement in the limit and also proves that no nontrivial split of the full pure state factorizes at any B≥3.

**The actual reduced state.** Fix a prime p and B≥p. Write a physical coordinate as (x,y) using the Chinese remainder theorem, with x in the p-register and y in its full complement. Let ψ(x,y) be the amplitude of the normalized ket |Ψ_B⟩ in these coordinates. If we keep the p-register and ignore the complement, its density matrix is the partial trace of |Ψ_B⟩⟨Ψ_B|. Its coordinate entries are

    ϱ_{p,B}(x,x′) = Σ_y ψ(x,y) · conjugate(ψ(x′,y)).

This definition uses physical coordinates. It does not prescribe a matrix from arithmetic expectations. The matrix is a Gram matrix, so it is positive semidefinite (every quadratic form v†ϱv is nonnegative), self-adjoint, and has trace one by normalization of the global ket.

In the normalized period vectors |i⟩\_p its entries are ⟨i|ϱ_{p,B}|l⟩\_p. All directions orthogonal to these period vectors have zero weight. The scalar entry is real and symmetric in i,l. To compare matrices as B grows, pad with zero whenever an exponent is not present at cutoff B. The reduced matrix itself lives in a finite physical space for each B; the zero padding only gives a fixed arithmetic index set for the entrywise limits. It does not identify different physical registers without an explicit construction.

**The Möbius-Based Entanglement and Non-Separability Theorem — statement.** At every positive cutoff the actual reduced physical state ϱ_{p,B} of each prime register present is self-adjoint, positive semidefinite and of trace one; it has the exact expansion ϱ_{p,B}=Σ_{i,l=0}^{E_p(B)} ϱ_{p,B}(i,l)|i⟩\_p⟨l|\_p in the normalized local period-sector vectors, where E_p(B) is the largest exponent with p^E_p(B)≤B. For each prime p≤B its zero-padded real entry at nonnegative exponents i,l is √φ(p^i)√φ(p^l) S_p(⌊B/p^max(i,l)⌋)/D(B). For fixed p,i,l this tends to [p/(p+1)]√φ(p^i)√φ(p^l)/p^(2 max(i,l)). For a fixed prime p, the purity Tr(ϱ_{p,B}²) tends to (p²+1)/(p+1)² and the linear entropy 1−Tr(ϱ_{p,B}²) tends to 2p/(p+1)²=2p²R(p)². Moreover, at every B≥3 the coherent cutoff state is nonseparable across every split of the actual prime registers into two nonempty groups.

Here Tr denotes the trace (the sum of diagonal entries), and purity is the trace of the square of a density matrix. For a reduced state of a globally pure ket, purity equal to one is equivalent to factorization across that bipartition. Linear entropy, the complement of purity, measures the mixedness produced by discarding the other group. It is not the von Neumann entropy.

**Where the entry formula comes from.** Expand the original ket in its orthonormal product-sector vectors. In the partial trace, two terms survive exactly when all their complementary prime exponents agree. Call their common complementary period m, necessarily coprime to p. A pair of local exponents i,l is retained precisely when both p^i m≤B and p^l m≤B. Together these conditions mean m≤⌊B/p^max(i,l)⌋. By multiplicativity of φ at coprime arguments, the product of the two state amplitudes is √φ(p^i)√φ(p^l)φ(m)/D(B). Summation gives the exact entry law. It works even for exponents outside the physical cutoff, because then the arithmetic sum is empty. The ratio theorem from the first section gives the pointwise limit; δ(p)/δ(1)=p/(p+1).

**From entries to purity.** In the selected orthonormal sector basis the reduced matrix is real symmetric, so the trace of its square is the sum of the squares of all its sector-matrix entries. The orthonormal sector expansion justifies making this computation on the smaller sector matrix without dropping any physical contribution. Group exponent pairs by j=max(i,l). Their totient weight is

    W_p(0)=1,
    W_p(j)=p^(2j)−p^(2(j−1))   for j≥1.

Indeed, the sum of φ(p^i) for 0≤i≤j is p^j; taking the difference of the squares of consecutive such sums selects exactly the pairs with maximum exponent j. The finite physical purity is thus the sum of W_p(j)[S_p(⌊B/p^j⌋)/D(B)]² for j up to E_p(B). It can also be viewed as an infinite series with zero terms beyond the cutoff.

It is not enough to take the entrywise limit and simply sum it: the number of terms grows with B. The uniform ratio estimate proved in the arithmetic account bounds S_p(⌊B/p^j⌋)/D(B) by (4/δ(1))p^(−2j) for all j simultaneously at sufficiently large B. Since W_p(j)≤p^(2j), each shell term is bounded by (4/δ(1))²p^(−2j), a summable geometric series. This justifies interchange of sum and limit by dominated convergence for series. The limiting geometric kernel sums to 1+p⁻², as is already seen from the finite formula Σ_{j=0}^r W_p(j)p^(−4j)=1+p⁻²−p^(−2(r+1)). Multiplication by [p/(p+1)]² gives the claimed purity. Subtracting from one gives the linear entropy. At a prime R(p)=−1/(√p(p+1)), so direct substitution gives the identity with 2p²R(p)². Neither purity nor the entropy was defined using the classical correlation.

For p=2, the limiting purity is 5/9 and the linear entropy is 4/9; for p=3 they are 5/8 and 3/8. The limiting entropy is positive at each prime and decreases toward zero as primes increase. These are limits with a fixed chosen prime as B grows, not uniform assertions for primes moving with B.

**Nonseparability at every finite cutoff.** First, for B≥3 and a prime p≤B, S_p(B)>S_p(⌊B/p⌋)>0: a coprime integer among B and B−1 contributes strictly above the smaller cutoff. Write R₀=S_p(B)/D(B) and R₁=S_p(⌊B/p⌋)/D(B). The first two sector entries give a principal two-by-two determinant φ(p)R₁(R₀−R₁)>0. A factorized pure ket would give a rank-one reduced matrix, with all such minors zero. This proves single-prime nonseparability.

A stronger argument treats every split at once. Choose any nonempty proper group of primes and one prime p in it; choose q in the complementary group. Let a and b be their largest powers not exceeding B. Both a and b exceed √B: the next power exceeds B and the maximal power is at least its prime. Therefore a≤B, b≤B but ab>B. Set every other prime exponent to zero. The four product-sector amplitudes, for paired group periods (1,1), (1,b), (a,1), (a,b), form the matrix

    1/√D(B) · [ 1       √φ(b) ]
                [ √φ(a)  0     ].

The last entry is zero because ab is excluded. Its determinant is −√(φ(a)φ(b))/D(B), which is strictly negative. If the physical state factorized across that split, its overlaps with product-sector kets would also factor; every such rectangle would then have determinant zero. This contradiction proves the assertion even when the hypothetical group factors have arbitrary internal structure. As B≥3 guarantees at least two prime registers, the conclusion is not vacuous. See the [reduced-state and nonseparability proofs](docs/mobius-entanglement-details.md) for the coordinate factorization, exact expansion, minor identities, shell estimates and formal references.

Thus the result establishes entanglement across all nontrivial bipartitions of the specified pure state, often called genuine multipartite entanglement for three or more subsystems. It does not establish that the mixed state of every pair of individual primes is entangled, or that a classical covariance alone certifies quantum entanglement in an unknown state.

**Why this matters.** A simple arithmetic restriction on periods produces a quantum state that is entangled across every nontrivial bipartition, with a limiting prime-subsystem linear entropy directly related to the classical correlation coefficient.

![Nonzero amplitude rectangle across every nontrivial split](docs/figures/mobius-bipartition.svg)

##### The Möbius Off-Diagonal Coherence Theorem

**What changes if coherence is removed?** The correlation observable of the first theorem only compares the amplitudes' contributions within the same period sectors. Its expectation can remain unchanged even when interference between different periods is destroyed. The third result constructs a second observable sensitive to those off-diagonal terms. It tests a different property of the same state and has an exact arithmetic expectation related to, but not identical as an operator to, the correlation observable.

A pure quantum state is specified by complex amplitudes. In a fixed orthonormal basis the density matrix |Ψ⟩⟨Ψ| has diagonal entries which are measurement probabilities, and off-diagonal entries which retain information about relative phases. Dephasing in that basis keeps the probabilities but removes the off-diagonal entries. Coherence is therefore always relative to a stated basis or decomposition; its presence is not equivalent to entanglement.

**An independently defined off-diagonal measurement.** For each prime dividing n≥2 and e=v_p(n)≥1, use the normalized local period vectors |0⟩\_p and |e⟩\_p and U_p=(T_p+T_p†)/2 from the first section. Define

    K_{p,e} = |0⟩_p⟨e|_p U_p.

The rank-one map |0⟩\_p⟨e|\_p sends an input vector to the period-one vector multiplied by its inner product with the selected period-p^e vector. Thus K_{p,e} first applies the Hermitian local shift, then extracts this component and transfers it into period one. It acts on the entire local physical space, not just on a chosen subspace. Form K(n,B) as the tensor product of these maps on the prime divisors of n, using identity on all other factors. Its Hermitian part

    C(n,B) = (K(n,B)+K(n,B)†)/2

is the coherence observable. Each local map is contractive, because U_p is a contraction and both vectors in the rank-one map have unit norm. The full physical tensor is contractive even on entangled inputs; its adjoint and their average are also contractive. Hence C(n,B) is a valid bounded self-adjoint observable. Its expectation is real. It connects distinct product-period sectors for n≥2, unlike O(n,B). The restriction n≥2 is essential to the off-diagonal assertion.

**The Möbius Off-Diagonal Coherence Theorem — statement.** For every B≥n≥2, C(n,B) is self-adjoint and contractive, and its exact real expectation in |Ψ_B⟩ is μ(n)S_n(⌊B/n⌋)/(√φ(n)D(B)). The correlation expectation equals √φ(n) times the coherence expectation. The latter is nonzero exactly when n is squarefree; complete dephasing in the normalized product Fourier basis makes it zero while preserving the correlation expectation. For each fixed n≥2 the scaled coherence expectation √(nφ(n))⟨C(n,B)⟩_B tends to R(n). At every positive cutoff the completely dephased state is explicitly a convex mixture of physical normalized Fourier product projectors.

**Why the finite expectation has this form.** In the local period vector |e⟩\_p, the expectation of the Hermitian shift is μ(p^e)/φ(p^e). Its inner products between different sectors vanish. Accordingly the only contributing sector-vector matrix elements of K(n,B) map a product label whose selected exponents equal v_p(n) to the label whose selected exponents are all zero, while leaving exponents in the complement unchanged. This means the two total periods are nm and m with gcd(m,n)=1. Both must occur in the cutoff state, so nm≤B.

Their two positive amplitudes have product √φ(n) · φ(m)/D(B). The product of local shift expectations is μ(n)/φ(n). Their product is therefore μ(n)φ(m)/(√φ(n)D(B)). Summing over the allowed complementary m gives the exact expectation of K, which is real; averaging with the adjoint leaves it unchanged. The correlation formula gives the exact finite relation

    ⟨O(n,B)⟩_B = √φ(n) · ⟨C(n,B)⟩_B.

This is not an operator equality. The correlation operator stays inside the selected sectors, while the coherence operator connects them to distinct sectors. For B≥n the restricted sum is strictly positive because it contains m=1, and D(B), φ(n) are positive. Therefore the expectation has precisely the squarefree support and Möbius sign. At multiples of a prime square the shift average cancels exactly, even though the state itself can have coherence.

**Physical Fourier dephasing.** The cyclic shift on a local register of dimension N_p=p^E_p(B) has an explicit orthonormal Fourier basis. One choice of normalized ket at index j, in coordinate x, has entries N_p^(−1/2) exp(2πijx/N_p), where i in this exponential is the imaginary unit. The shift sends this ket to itself multiplied by exp(−2πij/N_p). Orthogonality follows from the finite geometric-series identity; the outer products of all basis vectors sum to identity. Taking products of these local bases, transported through the physical Chinese remainder map, gives a complete orthonormal basis b_α of the entire register. The label α is a tuple of local Fourier indices.

Complete dephasing in that basis produces the density matrix

    ϱ_dephased = Σ_α w_α |b_α⟩⟨b_α|,
    w_α = |⟨b_α|Ψ_B⟩|² ≥ 0,    Σ_α w_α = 1.

The weights sum to one by completeness and normalization; each b_α is a product of local kets. This is a convex mixture of product states, so it is fully separable for every positive cutoff.

In any product Fourier ket, C(n,B) has zero diagonal expectation: at least one selected prime transition changes the exact eigenvalue order, so its output is orthogonal to the input sector. Hence Tr(C(n,B)ϱ_dephased)=0. In contrast O(n,B) is diagonal in the product Fourier basis, because the threshold projections and local translation share that basis. Dephasing does not change its expectation:

    Tr(O(n,B)ϱ_dephased) = ⟨O(n,B)⟩_B.

For a squarefree n≥2 the first value has changed from a nonzero number to zero while the second is preserved. For a nonsquarefree n both coherence expectations are already zero. The proof also establishes a stronger statement for dephasing by the coarser period projections P_d: it eliminates the coherence expectation and preserves the correlation expectation for arbitrary physical matrices. Coarse period dephasing need not remove coherence within each period sector or produce a fully separable state. The distinction between these two maps matters.

**The arithmetic limit.** Multiplying the exact coherence expectation by √(nφ(n)) gives the scaled correlation expectation of the first theorem at every B≥n. It follows that for every fixed n≥2

    √(nφ(n)) · ⟨C(n,B)⟩_B → R(n).

This is a quantitative link to the same multiscale classical correlation coefficient, even though the coherence measurement is off-diagonal. For n=2, φ(2)=1, and both expectations agree on the coherent state at all B≥2; after Fourier dephasing only the correlation expectation survives. This does not mean the two operators agree. For n=6, φ(6)=2, so the correlation expectation is √2 times the coherence expectation. The different scaling is determined by the totient weight of the transferred period.

The [detailed coherence account](docs/mobius-coherence-details.md) preserves the physical compression, operator support, period and Fourier dephasing identities, convex mixture proof and all substantive declaration references. The example of a separable mixture preserving the correlation while losing the coherence shows why a correlation measurement alone cannot establish entanglement. Conversely, observing nonzero coherence does not exclude arbitrary separable states: some product states have off-diagonal expectations. The theorem describes the stated cutoff preparation and its specified dephasing, not a universal witness.

**Why this matters.** The theorem identifies a Möbius-dependent signature of quantum coherence, distinguishing the off-diagonal expectation erased by complete Fourier dephasing from the correlation expectation that survives.

**Scientific scope.** The three statements concern deterministic second moments and an explicitly prepared finite-dimensional pure state, with no assumption of the Riemann hypothesis. They do not prove a causal quantum origin of the rounding signal, a Gaussian or Brownian limit, a general mixed-state entanglement witness, a Bell violation, experimental advantage or computational speedup. Nonseparability across all bipartitions is a property of the specified pure state, not a claim that every pair of individual primes is entangled. Mathematical priority and independent specialist assessment remain open.

**Intended audience.** The three theorems are primarily intended for researchers in number theory and arithmetic statistics interested in Möbius functions and deterministic correlations, and for quantum information theorists and mathematical physicists interested in explicit multipartite pure states, entanglement, coherence and dephasing. Researchers in formal methods and AI-assisted mathematics may also find the independently checked construction and proofs useful. The results are offered for mathematical scrutiny and reproducibility, not as evidence of a physical implementation or practical quantum advantage.

**Earlier registered research.** The [positive linear variance law](https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000028&version=1) provides the shared complete-period covariance and squarefree counting foundations. The [quarter-power oscillation theorem](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000034&version=1) and the [ideal arithmetic spectrometer](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000034&version=1) are complementary earlier registered results of the same project. None of their registered principal conclusions is an extra hypothesis of these three statements.

**Scientific context.** Cyclotomic quantum phases and Ramanujan sums have been considered by [Planat and Rosu](https://arxiv.org/abs/quant-ph/0304101); [Spector's work on supersymmetry and Möbius inversion](https://empslocal.ex.ac.uk/people/staff/mrwatkin/zeta/spector1.htm) is another relevant arithmetic–quantum connection. The specific contribution to assess here is the quantitative correlation with the original modular rounding signal, the independent prime-reduced purity and all-split nonseparability calculation, and the off-diagonal expectation and dephasing identity in one physical cutoff construction. These references are context, not an exhaustive priority assessment.

**Formal verification.** The [substantive arithmetic proof](ArithmeticQuantumResearch.lean) and [independent physical register construction](QuantumRegisterResearch.lean) passed the pinned Lean build and kernel replay. The three selected statements, including the general mesoscopic bound, passed the strict independent comparison in Lean, NanoDa and con-ron. See the [Mathlib-only Challenge](palomar/theorem-05/AQCChallenge.lean), [Solution](palomar/theorem-05/AQCSolution.lean), [formalization metadata](palomar/theorem-05/formalization.yaml) and [technical evidence](docs/building-and-verification.md#arithmeticquantum-correspondence-independent-comparison-candidate). The selected declarations are `classicalQuantumCorrelationTheorem`, `arithmeticEntanglementTheorem` and `moebiusQuantumCoherenceTheorem` in namespace `TruncatedSieveFluxAQCComparator`. The two substantive modules and the exact compared source are unchanged. The detailed mathematics is an integral part of [§1.2.12](docs/main-result-details.md#1212-correlation-quantum-coherence-and-multipartite-entanglement-in-truncated-möbius-systems).

![Comparison of coherence before and after complete product Fourier dephasing](docs/figures/mobius-fourier-dephasing.svg)

**Registry record.** Registered on December 19, 2026: [PALOMAR-2026-12-19-000250 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000250&version=1). All three selected statements are covered by this single record; see the [submission and verification evidence](docs/building-and-verification.md#palomar-registration--correlation-quantum-coherence-and-multipartite-entanglement). Registration is not independent human peer review.

[↑ Back to table of contents](#table-of-contents)

#### 1.1.6. A Logarithmic Lower Bound for Entanglement in Prime Marginals

Imagine that you can keep just two parts of a quantum system and must give up access to everything else. Can you still tell that the two parts are entangled? Knowing that the whole system was entangled gives surprisingly little guidance. For example, take three qubits in an equal superposition of 000 and 111. If you lose the third qubit, the first two always agree when read in this basis. Yet a fair coin that tells you to prepare either 00 or 11 reproduces their entire remaining state. The remaining pair is separable.

The preceding result in §1.1.5 established entanglement across every division of a particular pure state built from prime numbers. We can now answer the harder question about the parts left behind.

**Keep any two or more of the prime registers. Divide the ones you kept into two nonempty groups in any way you like. The groups are still entangled.** The theorem also gives a positive lower bound on the distance to states that pass a standard test for separability.

**How the primes enter the state**

Think of a clock with L positions. Moving forward one position is a cyclic translation. A mode of the clock has exact period d if d is the smallest positive number of steps after which the mode returns to itself. Several modes can have the same period. We retain all modes up to a chosen period, preserving their relative phases.

Fix an integer cutoff B and a set P of s ≥ 2 distinct primes at most B. Write Q for their product and L for the least common multiple of the integers from 1 through B. In the cyclic register of dimension L, project the basis vector at zero onto the direct sum of the translation sectors of exact periods at most B and normalize it. The Chinese remainder theorem splits the register into prime-power factors. Trace out all factors whose primes lie outside P to obtain the density matrix ρ_B.

Each factor is a register. Tracing out a register means keeping precisely the information needed to predict measurements on the others, without selecting any particular outcome on the discarded register. The resulting state is called a marginal. Each retained period d has weight φ(d) divided by the sum of φ over the retained periods, where φ(d) counts the integers from 1 through d that are coprime to d.

**A small example you can check**

Take B = 5. The clock has 60 positions. A position is uniquely specified by its remainders modulo 4, 3 and 5. Keep the registers for 2 and 3 and discard the one for 5. The period labels tell us which local modes are present. For example, period 4 uses the second power of 2. Period 6 would combine the first powers of 2 and 3.

Periods 1 through 5 have weights 1/10, 1/10, 2/10, 2/10 and 4/10. After tracing out 5, periods 1 and 5 share the observed label 1. Their probabilities add to 1/2. Periods 2 and 3 have the same label in the discarded register. Their interference therefore survives. Its matrix entry is the product of their amplitudes, √2/10. The joint configuration for period 6 has probability zero because it lies beyond the cutoff.

Here is how those two numbers reveal entanglement. Write the matrix of the state using one row label and one column label for each observed register. A partial transpose exchanges the row and column labels on just one side of a split. In the example it moves the entry between periods 2 and 3 to the position between 1 and 6. The diagonal entry at 6 stays zero. A positive semidefinite matrix cannot have a nonzero entry in a row whose diagonal entry is zero. The partial transpose therefore fails this positivity test.

Any mixture of states that factor across the split passes the test. Transposing one factor preserves its positivity, and mixing preserves positivity too. This is the [partial transpose criterion](https://arxiv.org/abs/quant-ph/9604005). Failure proves entanglement even when the observed state is mixed.

**How far from separability?**

For a nonempty proper subset A of P, let PPT(A) be the density matrices whose partial transpose on A is positive semidefinite. Let Sep(P) be the fully separable states on the same registers. Write d₁(ρ,K) for the infimum of ‖ρ − σ‖₁ over σ in K, using the full trace norm, the sum of the singular values. With natural logarithms the theorem gives

> d₁(ρ_B,Sep(P)) ≥ d₁(ρ_B,PPT(A)) ≥ (log B)^(s−1) / (B · Q⁴ · (log(Q³))^(s−1)) > 0.

A fully separable state can be prepared by drawing a shared random instruction and then preparing each register separately. Every such state belongs to PPT(A). Even if we allow the larger class of all states that pass the test, the displayed distance remains positive. The constant depends only on the chosen primes. The same bound works for every split of those primes.

**Where the logarithm comes from**

Pick a prime p on one side and a larger prime q on the other, exchanging the names of the sides if necessary. Find a period m built from observed primes such that qm ≤ B < pqm. Once again three corners of a rectangle fit below the cutoff and the fourth is missing. The corners are now m, pm, qm and pqm.

One rectangle gives a signal of at least a constant times 1/B. To get more, the proof varies the powers of all the observed primes except p. For each choice it takes the largest power of p that still lets qm fit. Each free exponent has roughly log B choices for fixed primes and large B. Spacing the powers of q two steps apart keeps the rectangles from sharing corners. There are s−1 free exponents, which explains the power of the logarithm.

Because their supports are disjoint, the tests can be added without increasing the largest absolute eigenvalue of the combined test. One last step is essential. A competing state could put weight in directions outside the period vectors used in the calculation. Compression into the period coordinates preserves positivity of the partial transpose and cannot increase the trace norm, so the estimate applies to competitors on the entire physical space.

**Why this matters**

The result distinguishes two ways in which information can survive loss. In the three-qubit example, a shared classical instruction explains everything the remaining observers can measure. Here no such explanation by a mixture of product states works, even if the observers retain just two prime registers. They can choose which pair to keep after the state has been prepared. The preparation does not have to be redesigned for the pair.

The size of the gap also has a practical mathematical meaning. Suppose the actual state of the retained registers differs from the ideal one by less than the displayed lower bound in full trace norm. By the triangle inequality it still fails the positivity test across every split. This gives a sufficient tolerance for errors in the reduced state. The estimate can be very small, especially when Q is large. It gives no guarantee that a particular device can meet that tolerance.

There is also a question about scale. For two fixed primes the guarantee is proportional to log B divided by B. For three it contains the square of log B. The extra factor records how many distinct tests the arithmetic construction can support. Since the coefficient also changes with the chosen primes, comparing these powers alone cannot tell us which group has more entanglement.

The bound concerns this preparation at finite cutoff. Its decay leaves open the limiting distance and the optimal rate. Entanglement across each split separately does not exclude mixtures of states separable across different splits.

[Complete proof and supporting results](docs/prime-marginal-details.md) · [Lean theorem](PrimeMarginalCRT.lean) · [Independent verification](docs/building-and-verification.md#prime-marginal-candidate)

![At cutoff five, tracing out the register for five leaves coherence between periods two and three. Partial transpose moves it into a block with a zero diagonal entry and a negative determinant.](docs/figures/prime-marginal.svg)

**Registry record.** Registered on December 22, 2026 as [PALOMAR-2026-12-22-000045 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000045&version=1). See the [verification record](docs/building-and-verification.md#prime-marginal-candidate).

[↑ Back to table of contents](#table-of-contents)

#### 1.1.7. Emergent Logarithmic Geometry and Asymptotic Separability in Prime-Register Quantum States

Keep the registers for the primes 2 and 3 and discard the others. Can someone who sees only the resulting matrix put its occupied rows in order, even if the period labels have been covered up? Can they tell how far apart the rows are? And what happens to that distance as the cutoff grows?

**The theorem.** For any fixed finite set of at least two distinct primes, the normalized coherences of this preparation determine a chain of distinguishable classes, up to reversal. One rule for measuring length works across all cutoffs and is unique up to the choice of unit, provided it is continuous, nonnegative, nontrivial and additive along the chains. In natural units, the distance between fixed represented periods m and n tends to

**d(m,n) = |log m − log n|.**

The reduced states, expressed in common period coordinates, converge in nuclear norm to a fully separable state. Reading the distance directly from that limiting state gives the same answer. In particular, two different fixed periods remain a positive distance apart.

##### What the discarded registers leave behind

The cutoff B is a positive integer. The preparation assigns each period d from 1 to B a positive amplitude √(φ(d)/D), where φ(d) counts the integers from 1 through d coprime to d and D is the sum of these counts over all periods up to B. The phases are aligned. We read the retained registers in the corresponding local period basis. This choice matters because changing the basis can change the coherences.

Write each period as d = m u. The factor m contains all powers of the retained primes and u contains none of them. For instance, if we retain 2 and 3, the period 20 splits into 4 and 5. The observer sees 4. The discarded registers carry 5.

Taking the partial trace means that two observed labels contribute to the same matrix entry only through discarded labels they have in common. Let U(m) be the set of possible discarded labels u for m. Each must satisfy m u ≤ B. Write T(m) for the sum of φ(u) over U(m). If m ≤ n, every discarded label allowed for n is also allowed for m. This nesting is the reason the calculation simplifies.

Write ρ(m,n) for the entry in the reduced matrix. Since m and u are coprime, φ(m u) = φ(m)φ(u). Summing the products of amplitudes over the common labels gives, for m ≤ n,

**ρ(m,n) = √(φ(m)φ(n)) T(n) / D.**

The diagonal entries give the probabilities of the observed labels. To compare rows with different probabilities, divide the magnitude of their shared entry by the geometric mean of those probabilities. On occupied rows this gives the normalized coherence

**K(m,n) = |ρ(m,n)| / √(ρ(m,m)ρ(n,n)) = √(T(n)/T(m)).**

For three occupied periods m ≤ n ≤ k the middle weight cancels. Consequently,

**K(m,n) K(n,k) = K(m,k).**

The partial trace, the positive amplitudes and the nested sets together explain this identity. An arbitrary quantum state need not satisfy it.

##### Reading the order before choosing a ruler

At B = 10, keep the primes 2 and 3. The possible discarded labels for period 1 are 1, 5 and 7. For period 2 they are 1 and 5. For periods 3 and 4 only 1 remains. The four weights are therefore 11, 5, 1 and 1.

The coherence between 3 and 4 is exactly one. This happens precisely when the two sets of discarded labels agree, since every discarded label has positive weight. We group such rows together for the purpose of measuring distance. The rows can still have different probabilities.

Now cover up the period labels. Select one row from each group. Among three distinct groups the middle one is the unique one for which the two adjacent coherences multiply to the outer coherence. In our example √(5/11) times √(1/5) equals √(1/11), so the group containing 2 lies in the middle. An endpoint never lies between two others. Choose either endpoint and list the groups in decreasing order of coherence with it. The other choice reverses the order. The proof shows that this procedure works for the entire chain at once.

##### Why the logarithm is forced

We want the length of a trip through a middle group to equal the sum of the two shorter lengths. Taking the negative natural logarithm of K works because it turns products into sums. Could another continuous rule work just as well?

A single finite matrix tests only finitely many values. The theorem requires the same rule f at every cutoff for the fixed family of primes. As B grows, the weighted counts give K(m,n) → m/n for each fixed pair m ≤ n represented at all sufficiently large cutoffs. Ratios of products of powers of two distinct primes come arbitrarily close to every number in (0,1]. The key is that two desired ratios can be tested **on the same chain**. For represented factors a ≤ b and c ≤ d, the chain ac ≤ bc ≤ bd gives limiting ratios a/b and c/d.

Continuity therefore gives f(xy) = f(x) + f(y) throughout (0,1]. Applying this to x = exp(−t) gives a continuous additive function of t ≥ 0, hence a linear one. Nonnegativity and a nonzero value force its slope λ to be positive. Thus f(x) = −λ log x. With λ = 1, each group has coordinate ½ log(T(1)/T(m)) measured from the group of 1. Distances are absolute coordinate differences. The order came first. The logarithm fixes the spacing.

##### Taking the limit of the whole state

The number of rows grows with B. Even if every fixed entry settles down, weight could in principle move into new rows. To test the whole matrix, index each observed period by its tuple of prime exponents and fill unoccupied coordinates with zeros. All matrices now act on the same space of square-summable sequences. A summable bound controls the tails uniformly. The proof gives convergence in nuclear norm, using the cost of decompositions into rank-one operators.

The limiting state has a simple preparation. Draw one real number t from the standard Cauchy distribution. For each retained prime p, prepare a normalized local superposition whose component at exponent j has phase t j log p. Combine these local states by taking their product. Finally average over the shared draw. The proof approximates this average in nuclear norm by finite probability mixtures of normalized product states. This is the precise sense in which the limit is fully separable.

The shared phase leaves a measurable trace. For periods m and n the phase difference is t(log m − log n). Averaging gives normalized coherence exp(−|log m − log n|). For example, periods 3 and 4, indistinguishable at cutoff 10, have limiting coherence 3/4 and limiting distance log(4/3).

##### Why this matters

The previous result detects entanglement in finite marginals. Its positive lower bound shrinks as the cutoff grows. A shrinking lower bound alone cannot tell us whether the states actually approach a separable state. Here the proof identifies that state and controls the entire difference. It gives neither a finite cutoff at which entanglement disappears nor a rate of convergence.

The distinction matters for interpreting the geometry. A fully separable mixture can retain off-diagonal entries in the chosen basis. Its registers can also share correlations because their local preparations use the same random number. The medium that carries the distance in this example is normalized coherence. Observing that distance alone would be insufficient evidence of entanglement.

There are two ways to obtain the limiting distance. We can measure it at each cutoff and take the limit, or we can first take the limit of the states and then measure it. Their agreement links a finite reconstruction procedure to an explicit infinite-dimensional preparation. The result recovers a set of points on a line. It leaves open whether other observations reveal additional directions or curvature. It makes no claim about physical space or time.

[Complete derivation and intermediate results](docs/logarithmic-geometry.md) · [Lean proof](PrimeMarginalCRT.lean) · [Independent comparison](docs/building-and-verification.md#logarithmic-geometry-verification) · [Formalization](palomar/theorem-07/formalization.yaml)

![At cutoff 10 the weights 11, 5 and 1 give three positions. Periods 3 and 4 share the last position. In the fully separable limit their distance is log(4/3).](docs/figures/logarithmic-geometry.svg)

**Registry record.** Registered on December 23, 2026 as [PALOMAR-2026-12-23-000110 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000110&version=1). See the [verification record](docs/building-and-verification.md#logarithmic-geometry-verification).

[↑ Back to table of contents](#table-of-contents)

#### 1.1.8. Optimal Quantum Information Protection in Truncated Prime-Register Systems

Imagine sending a qubit through a device that leaves every label intact but leaks some information about the label to its surroundings. You can still read any label you put in. Can you also recover a superposition, including the relative phase between its components?

The logarithmic geometry of prime registers gives a clue. At a finite cutoff several different period labels can occupy the same point of the reconstructed geometry. The labels are distinct in the register available to the receiver. The environment gets exactly the same state for each of them. We can use that difference to store a quantum message.

**Count the labels at each point. The largest count is exactly the number of logical basis states that can be protected perfectly in one use of the channel.** Even an encoder that spreads the message over several points and a decoder that actively corrects errors cannot beat this count.

##### A qubit hidden in two periods

Choose the primes 3 and 5 and keep periods up to 10 built from them. The possible periods are 1, 3, 5 and 9. For each period m, ask which positive integers u could multiply m without exceeding 10. Exclude multiples of 3 or 5 because these prime factors already belong to the observed registers. The remaining possibilities form the residual support U(m).

| Period m | Allowed residual labels U(m) | Number of periods with this support |
|---|---|---|
| 1 | 1, 2, 4, 7, 8 | 1 |
| 3 | 1, 2 | 2 |
| 5 | 1, 2 | 2 |
| 9 | 1 | 1 |

Use period 3 for logical zero and period 5 for logical one. An unknown qubit with complex amplitudes α and β, where |α|² + |β|² = 1, becomes **α|3⟩ + β|5⟩**. For either period the environment receives the same vector, (|1⟩ + |2⟩)/√2. It therefore factors out of the entire superposition. Discarding it leaves both amplitudes and their relative phase intact.

There are four available labels, enough room to write two qubits before the channel acts. Only one qubit can be recovered perfectly afterwards. Also, the largest period, 9, has a point all to itself. Looking only at the periods with the shortest residual support would have missed the protected pair.

##### From a fixed state to a channel

Fix a set P of s ≥ 2 distinct primes and let Q be their product. For an integer cutoff B ≥ 1, use exactly one basis vector for each distinct positive integer m ≤ B whose prime factors belong to P. Include 1. The residual support consists of all positive u coprime to Q with m · u ≤ B.

Each allowed u has a weight φ(u), where Euler’s totient φ(u) counts the integers from 1 through u coprime to u. Write T(m) for the sum of those weights over U(m). The normalized environment vector z(m) has amplitude √(φ(u)/T(m)) at an allowed u and zero elsewhere. Every support contains 1, so the normalization is well defined.

We now choose the input freely. Attach z(m) to each basis label m, extend this operation linearly to a superposition and discard the environment. For each residual label u, form a diagonal matrix A(u) with the amplitude of u in z(m) at position m. These are the channel’s Kraus operators. Since each z(m) has unit norm, the sum of A(u)ᴴ A(u) over u is the identity, where ᴴ means conjugate transpose. Thus the channel preserves the trace of every input matrix. The channel multiplies the matrix entry between m and n by the overlap of their environment vectors. For m ≤ n, every residual label allowed for n is allowed for m. The overlap is therefore

**K(m,n) = √(T(n)/T(m)).**

In the period coordinates of the reduced prime-register state this is precisely the normalized coherence of that state. The identification holds whenever the period labels are aligned with the physical registers as specified in the theorem. Such coordinates exist for all sufficiently large cutoffs with the primes fixed. The arithmetic channel itself is defined for every positive cutoff.

The overlap equals one exactly when the two supports agree. This gives a direct way to find the protected groups without computing a logarithmic distance.

##### Why combining groups cannot improve the answer

An encoder may send each logical basis state to any superposition, provided it preserves inner products. The decoder may perform any deterministic quantum operation described by a finite family of Kraus operators. It has no access to the discarded environment. We require it to restore every logical matrix exactly. This also preserves entanglement with an untouched reference.

Call a period active if the encoder uses it for at least one input. Among the active periods, choose one with the largest residual support. Take the last allowed residual label in that support. Since all the supports are nested initial segments of the same list, this last label can come only from active periods in that one group.

Consider the part of the encoding associated with this particular residual outcome. Exact correction forces it to preserve inner products up to a common positive factor. Otherwise the outcome could reveal information about the logical input. To see why, split the recovered channel into its individual error and decoder outcomes. Each combined outcome must map every input vector to a multiple of itself, since the total output for a pure input is that same pure state. Linearity makes this multiple independent of the input. Summing over the decoder outcomes gives the required inner-product condition.

That part of the encoding must therefore have room for the entire logical space. Its output uses only the periods of one group. This proves the upper bound even when the original encoding uses many groups. Choosing any largest group attains it.

##### How many whole qubits fit?

Let M(B) be the largest group size. The label 1 is always available, so this maximum exists and is positive. For any positive integer k, exact recovery in dimension k is possible if and only if k ≤ M(B). Choose any k labels from a largest group to achieve it. A message of n qubits needs 2ⁿ mutually orthogonal basis states. The maximum number of whole qubits is therefore **⌊log₂ M(B)⌋**, where the brackets mean rounding down. A group of size three still holds only one whole qubit. A group of size four holds two.

For fixed primes, M(B) grows between two positive constant multiples of (ln B)⁽ˢ⁻¹⁾, where ln is the natural logarithm. Consequently the number of protected qubits differs from

**(s − 1) log₂(ln B)**

by an amount bounded independently of B for fixed primes and sufficiently large B. This describes the growth of the optimum without predicting exactly where the next whole qubit becomes available.

For explicit bounds, choose any two distinct primes p and q in P. Let R be the product of the remaining primes, with R = 1 if there are none. Put d = s − 1 and L = ln(q³ R). The upper bound holds for every positive cutoff.

**M(B) ≤ Q (⌊log₂ B⌋ + 1)^d.**

For B ≥ q the lower bound is **(ln B / L)^d ≤ (p − 1) M(B)**. In the same range the absolute difference between ⌊log₂ M(B)⌋ and d log₂(ln B) is at most

**max(ln(p − 1) + d ln L + ln 2, ln Q − d ln((ln 2)/2)) / ln 2.**

This constant need not be sharp.

##### Why this matters

In the logarithmic geometry of the prime registers, identifying coincident labels makes it possible to measure distances between points. That step hides a useful piece of information. How many different labels did we identify at each point? Here the answer has an operational meaning. It tells us how large a quantum message can be stored there without the environment learning anything about it.

Finding a protected pair would already give a working encoding in the model. The converse answers a harder design question. Could a clever recovery operation exploit the partial coherence between different points to fit a larger message? For perfect recovery in a single use, the largest group settles that question. One can find the optimum by counting residual supports, without searching through all possible quantum circuits.

There is also a distinction between the fate of a particular state and the ability to preserve an unknown message. The earlier geometry theorem follows a particular family of states towards a separable limit. Here the input can be entangled with another system, and the recovered message must retain that entanglement. As the cutoff increases, the best encoding can use different periods each time. The growth estimate gives no guarantee that a fixed pair of labels stays protected forever.

For a proposed physical implementation, the first question would be whether the environment really receives identical states for the chosen labels. Small differences could spoil exact recovery. Quantifying that sensitivity, accounting for preparation costs and studying repeated uses would require further work. The theorem gives a benchmark for the specified channel.

[Complete proof and intermediate results](docs/quantum-protection.md) · [Lean theorem](PrimeClassBounds.lean) · [Independent verification](docs/building-and-verification.md#quantum-protection-verification)

![For primes 3 and 5 at cutoff 10, periods 3 and 5 share one environment vector. Their two-dimensional span protects exactly one qubit.](docs/figures/quantum-protection.svg)

**Registry record.** Registered on December 24, 2026 as [PALOMAR-2026-12-24-000146 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000146&version=1). See the [verification record](docs/building-and-verification.md#quantum-protection-verification).

[↑ Back to table of contents](#table-of-contents)

## 7. References

[↑ Back to table of contents](#table-of-contents)

- [Variance proof](VarianceResearch.lean), [supporting sieve identities](SieveSupport.lean), [oscillation foundations](OscillationResearch.lean) and [unconditional analytic bridge](OscillationZetaBridge.lean).
- [First Palomar registration](https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000028&version=1) and [preserved variance package](palomar/theorem-01/).
- [Second Palomar registration](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000034&version=1), [preserved oscillation package](palomar/theorem-02/) and [Zeta23 dependency provenance](docs/building-and-verification.md#43-palomar-and-independent-statement-verification).
- [The distribution of k-free numbers](https://arxiv.org/abs/1912.04972) — classical lower-bound context for a different counting problem; not a source for the variance oscillation theorem.
- Ahmadreza Azimifard, [A power-saving asymptotic for a Möbius-weighted GCD quadratic form](https://arxiv.org/abs/2611.00525), 2026 — related result on the identical GCD form.
- Robert Israel, answer to Eric Naslund, [A sum of fractional parts](https://math.stackexchange.com/questions/140499/a-sum-of-fractional-parts), 2012 — known antecedent of the covariance identity.
- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers* — classical arithmetic background.
- Andrew Granville, Dimitris Koukoulopoulos and James Maynard, [Sieve weights and their smoothings](https://arxiv.org/abs/1606.06781) — related sieve-weight moment problems, not the same variance.
- [Zenodo concept DOI](https://doi.org/10.5281/zenodo.23736533); cite the version-specific DOI or exact full Git commit of the snapshot used. [Citation metadata](CITATION.cff).
- [Fixed-cutoff spectrograph proof](SpectrographResearch.lean) and [third Comparator package](palomar/theorem-03/).
- [NIST DLMF §27.4](https://dlmf.nist.gov/27.4) and [§25.15](https://dlmf.nist.gov/25.15) document the classical Möbius Dirichlet series and Dirichlet L-functions.
- H. Davenport, [On some infinite series involving arithmetical functions](https://doi.org/10.1093/qmath/os-8.1.8), 1937, gives related Fourier analysis of arithmetic series.
- [Fourth Palomar registration](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000034&version=1), [general covariance and diagonal inverse proof](GeneralSpectrographResearch.lean), [ideal arithmetic spectrometer package](palomar/theorem-04/) and [detailed scientific account](docs/ideal-arithmetic-spectrometer.md).
- Arnaud Durand and Stéphane Jaffard, [Multivariate Davenport series](https://arxiv.org/abs/1205.2343), related sawtooth series; Christoph Aistleitner, István Berkes and Kristian Seip, [GCD sums and systems of dilated functions](https://arxiv.org/abs/1210.0741), related GCD forms.
- [PALOMAR-2026-12-19-000250 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000250&version=1), [physical quantum register](QuantumRegisterResearch.lean), [arithmetic–quantum proof](ArithmeticQuantumResearch.lean), [three-statement comparison package](palomar/theorem-05/) and [detailed scientific account](docs/main-result-details.md#1212-correlation-quantum-coherence-and-multipartite-entanglement-in-truncated-möbius-systems).
- [PALOMAR-2026-12-22-000045 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000045&version=1), [physical prime marginal proof](PrimeMarginalCRT.lean), [comparison package](palomar/theorem-06/) and [detailed derivation](docs/prime-marginal-details.md).
- [PALOMAR-2026-12-23-000110 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000110&version=1), [logarithmic geometry proof](PrimeMarginalCRT.lean), [technical account and sources](docs/logarithmic-geometry.md) and [comparison package](palomar/theorem-07/).
- [PALOMAR-2026-12-24-000146 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000146&version=1), [quantum protection channel and converse](PrimeEnvironment.lean), [arithmetic bounds and unified theorem](PrimeClassBounds.lean), [proof details](docs/quantum-protection.md), [comparison package](palomar/theorem-08/) and [Knill and Laflamme on quantum error correction](https://arxiv.org/abs/quant-ph/9604034).
- Planat and Rosu, [Cyclotomy and Ramanujan sums in quantum phase locking](https://arxiv.org/abs/quant-ph/0304101) — related finite phase and cyclotomic constructions.
- Spector, [Supersymmetry and the Möbius inversion function](https://empslocal.ex.ac.uk/people/staff/mrwatkin/zeta/spector1.htm), Communications in Mathematical Physics 127 (1990), 239–252 ([DOI](https://doi.org/10.1007/BF02096755)) — related quantum interpretation of Möbius inversion.
- [Apache License 2.0](LICENSE).
