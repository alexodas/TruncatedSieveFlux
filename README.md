# TruncatedSieveFlux

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.23736533.svg)](https://doi.org/10.5281/zenodo.23736533)

**Lean 4 and Mathlib formalization of the arithmetic structure and fluctuations of periodic Möbius rounding errors.**

## Executive summary

Alessandro Odasso conceived and directs this progressive research experiment, exploring the use of large language models in mathematical research. OpenAI ChatGPT (GPT-6 series) developed theorem formulations, mathematical proofs and Lean code under his direction. Lean and independent Comparator kernels verify mathematical statements, not novelty or scientific usefulness; independent assessment belongs to the scientific community. See [§4.4](docs/building-and-verification.md#44-human-direction-and-ai-generated-mathematics).

The first principal theorem proves a positive linear variance law with a square-root remainder, unconditionally. It is registered in the [Palomar Registry (PALOMAR-2026-12-07-000028, version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000028&version=1).

The second principal theorem, [unconditional two-sided quarter-power oscillations of averaged Möbius rounding variance](#112-unconditional-two-sided-quarter-power-oscillations-of-averaged-möbius-rounding-variance), establishes a lower barrier for the averaged remainder and has passed Lean, NanoDa and con-ron in an independent Comparator check. Palomar registered it as [PALOMAR-2026-12-12-000034 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000034&version=1).

The [third principal theorem](#113-an-exact-arithmetic-spectrograph-for-the-nontrivial-zeros-of-the-riemann-zeta-function) obtains the complete nontrivial zeta zero spectrum, with multiplicities, from the covariance with a fixed period-two reference. The [fourth principal theorem](#114-an-ideal-arithmetic-spectrometer-for-the-riemann-zeta-function) establishes an ideal arithmetic spectrometer: every admissible covariance reference gives exact inversion, and an explicit rational decoder recovers unknown multiplicative signs from sparse, sufficiently accurate diagonal variance observations. The resulting Möbius series, formed from an infinite compatible observation sequence, recovers every nontrivial zeta zero with its full multiplicity. All eight selected statements passed independent comparison. Finite zero certification, uniform polynomial diagonal precision, cancellation in the raw variance spectrum and other research questions remain open.

## Table of contents

- [Executive summary](#executive-summary)
- [1. Research overview and main results](#1-research-overview-and-main-results)
  - [1.1. Main scientific results](#11-main-scientific-results)
    - [1.1.1. Positive linear variance law for periodic Möbius rounding errors](#111-positive-linear-variance-law-for-periodic-möbius-rounding-errors)
    - [1.1.2. Unconditional two-sided quarter-power oscillations of averaged Möbius rounding variance](#112-unconditional-two-sided-quarter-power-oscillations-of-averaged-möbius-rounding-variance)
    - [1.1.3. An Exact Arithmetic Spectrograph for the Nontrivial Zeros of the Riemann Zeta Function](#113-an-exact-arithmetic-spectrograph-for-the-nontrivial-zeros-of-the-riemann-zeta-function)
    - [1.1.4. An Ideal Arithmetic Spectrometer for the Riemann Zeta Function](#114-an-ideal-arithmetic-spectrometer-for-the-riemann-zeta-function)
  - [1.2. Scientific details and supporting lemmas](docs/main-result-details.md#12-scientific-details-and-supporting-lemmas)
    - [1.2.10. Fixed-cutoff covariance and exact spectral correspondence](docs/main-result-details.md#1210-fixed-cutoff-covariance-and-exact-spectral-correspondence)
    - [1.2.11. General covariance inversion and ideal arithmetic spectrometry](docs/main-result-details.md#1211-general-covariance-inversion-and-ideal-arithmetic-spectrometry)
      - [Detailed scientific account](docs/ideal-arithmetic-spectrometer.md)
- [2. Work in progress](docs/work-in-progress.md#2-work-in-progress)
  - [2.1. Current research target](docs/work-in-progress.md#21-current-research-target)
  - [2.2. Intermediate results](docs/work-in-progress.md#22-intermediate-results)
- [3. Scientific audience and possible relevance](docs/scientific-audience.md#3-scientific-audience-and-possible-relevance)
- [4. Building and verification](docs/building-and-verification.md#4-building-and-verification)
  - [4.1. Canonical Lean module catalogue](docs/building-and-verification.md#41-canonical-lean-module-catalogue)
  - [4.2. Lean toolchain and build commands](docs/building-and-verification.md#42-lean-toolchain-and-build-commands)
  - [4.3. Palomar and independent statement verification](docs/building-and-verification.md#43-palomar-and-independent-statement-verification)
    - [M006 Palomar registration](docs/building-and-verification.md#m006-palomar-registration)
  - [4.4. Human direction and AI-generated mathematics](docs/building-and-verification.md#44-human-direction-and-ai-generated-mathematics)
  - [4.5. Running independent verification](docs/building-and-verification.md#45-running-independent-verification)
    - [Ideal arithmetic spectrometer verification](docs/building-and-verification.md#ideal-arithmetic-spectrometer-verification)
- [5. Research roadmap and open questions](docs/research-roadmap.md#5-research-roadmap-and-open-questions)
- [6. Research methodology and maintenance rules](docs/maintenance-rules.md#6-research-methodology-and-maintenance-rules)
- [7. References](#7-references)

## 1. Research overview and main results

[↑ Back to table of contents](#table-of-contents)

The research studies the signed sum of fractional parts of integer quotients, using the Möbius function to determine which terms contribute and with what signs. It aims to understand the size and distribution of the resulting deterministic fluctuations and their arithmetic correlations. The first result determines the leading growth of the variance. The second identifies an unavoidable two-sided fluctuation in its cutoff-averaged remainder. The third recovers the nontrivial zeta zero spectrum from a single covariance with a fixed reference. The fourth establishes universal reference inversion and sparse, stable diagonal reconstruction with an explicit rational inverse and complete spectral correspondence. The [roadmap](docs/research-roadmap.md) records the remaining questions.

### 1.1. Main scientific results

This section is cumulative: each formally established principal result explicitly promoted by the project lead has its own permanent numbered subsection. A new result or Comparator candidate does not replace an earlier principal result. Supporting mathematics is in [§1.2](docs/main-result-details.md#12-scientific-details-and-supporting-lemmas).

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
<summary>Exact scientific description for the Palomar candidate</summary>

The theorem gives an exact way to recover the nontrivial zeros of the Riemann zeta function from periodic Möbius rounding errors. For each nonnegative integer cutoff B, sum the fractional parts of integer divisions by denominators from 1 to B, weighted by the Möbius function. Let Q(B,2) be the covariance of this sum with the same sum at cutoff 2, averaged over any positive common period of the denominators through max(B,2). The covariance is independent of the chosen period. For each positive integer k, set c(k) = 16k · [Q(2k,2) − Q(2k−1,2)]. For complex z with Re z > 1/2, the Dirichlet series H₂(z) with terms c(k) · k^(−2z) converges absolutely and equals 1 / [(1 − 2^(−2z)) · ζ(2z)], where ζ is the Riemann zeta function. Its meromorphic continuation to Re z > 0 has a pole of order r at z exactly when 2z is a nontrivial zero of ζ of multiplicity r. The holomorphic normalization Z₂(z) = (2z − 1)/H₂(z) has the removable value 1/2 at z = 1/2. Its zeros in Re z > 0 are exactly the points ρ/2 for nontrivial zeta zeros ρ, with the same multiplicities and no spurious zeros. The theorem is unconditional. A single covariance with the fixed parity reference supplies the full spectrum and gives an exact reference for studying which zeros survive in the variance of the original rounding signal.

</details>

[↑ Back to table of contents](#table-of-contents)

#### 1.1.4. An Ideal Arithmetic Spectrometer for the Riemann Zeta Function

The scientific question is whether a quadratic observation of a deterministic arithmetic signal can retain enough information to recover its coefficients and, ultimately, the entire nontrivial zero spectrum of the Riemann zeta function. The earlier period-two construction obtains a spectrum from a particular covariance column. Here the reference may be arbitrary, and even the diagonal variance alone suffices under an explicitly stated model of unknown multiplicative signs. The inverse is not supplied with the unknown odd-prime signs. The result combines eight independently checked statements into a complementary account of covariance inversion and diagonal reconstruction, culminating in a data-to-spectrum theorem for the explicit diagonal decoder. The word ideal refers to exact information recovery and spectral completeness, not to an instrument that locates infinitely many zeros from finitely many observations.

The observations. Let a be a real-valued function on the nonnegative integers. For a nonnegative integer cutoff B and a nonnegative integer m, let Eₐ(B,m) be the sum of a(d)·(m mod d)/d over positive integers d ≤ B. Here m mod d is the nonnegative remainder of division by d, a(d) is a real coefficient, and an empty sum is zero. For any positive integer T divisible by every denominator through B, average the signal over m = 0,…,T−1. For nonnegative integer cutoffs B and R use a common such period through max(B,R), the larger cutoff. Subtract each signal's own mean over that period. The covariance is the mean product of the two centered signals, and the variance Vₐ(B) is the mean squared centered signal. These quantities do not depend on the chosen complete common period. Write μ for the Möbius function: μ(1)=1, μ(n)=0 when a prime square divides n, and otherwise μ(n) is −1 raised to the number of distinct prime factors of n. Write Q(B,R) for the covariance with a=μ, so Q(B,B)=V_μ(B).

Universal covariance inversion. For every positive integer n and every integer R≥2 define W(n,R) as the sum of μ(d)·(gcd(n,d)²−1)/d over 1≤d≤R, where gcd denotes the greatest common divisor. The covariance identity gives 12n·[Q(n,R)−Q(n−1,R)]=μ(n)W(n,R). The substantive arithmetic result is W(2k,R)≠0 for every positive integer k and every R≥2, including when k shares primes with the reference. If L(R) is the least common multiple of 1,…,R, then |W(2k,R)|≥1/L(R). The proof separates small references and isolates a prime denominator using Bertrand's postulate, then excludes modular cancellation. Thus the quotient −24k·[Q(2k,R)−Q(2k−1,R)]/W(2k,R) equals −μ(2k) for any such reference, including one chosen independently at each k.

Finite noisy covariance recovery. For any positive cutoff N and every 1≤k≤N, choose an integer reference R≥2 and observe the two required covariance values with individual absolute errors strictly less than 1/(96kL(R)). Evaluate the same quotient with the measured difference, keeping the arithmetic weight exact. The result lies strictly within 1/2 of the integer −μ(2k), which is the unique integer at distance less than 1/2. This gives simultaneous exact recovery from a finite set of perturbed measurements, without excluding indices that share primes with the reference.

Calibrated spectral correspondence. Let z be complex, Re z its real part, and ζ the Riemann zeta function, defined by its absolutely convergent Dirichlet series for Re z>1 and meromorphically continued elsewhere. Powers of a positive integer use its real natural logarithm. The series of the decoded coefficients −μ(2k), weighted by k^(−2z) and summed over k≥1, converges absolutely for Re z>1/2 and equals 1/[(1−2^(−2z))ζ(2z)], independently of the selected references. A second construction at fixed integer R≥2 uses just the exact nonzero calibration Q(2,R). Let P_R be the product of primes p≤R. For gcd(k,P_R)=1 the quantity k·[Q(2k,R)−Q(2k−1,R)]/Q(2,R) equals μ(k); set the coefficient to zero otherwise. Its series equals 1/[F_R(z)ζ(2z)], where F_R(z) is the finite product of (1−p^(−2z)) over primes p≤R. Each factor is nonzero for Re z>0. The normalized zero function Z_R(z) is the entire extension of (2z−1)F_R(z)ζ(2z); at z=1/2 it equals the nonzero product of (1−1/p) over the same primes. The meromorphic function (2z−1)/Z_R(z) continues the series globally and equals 1/[F_R(z)ζ(2z)] as a meromorphic expression away from 2z=1. In the positive half-plane its poles, and the zeros of Z_R, occur exactly at ρ/2 for nontrivial zeta zeros ρ, with identical multiplicities. A nontrivial zero means a zero with real part strictly between zero and one.

The unknown-sign model and the first observable cutoff. Now let a(1)=1, a(2)=−1, a(uv)=a(u)a(v) for coprime positive integers u,v, a(p)∈{−1,+1} at every prime p, and a(n)=0 whenever a prime square divides n. The odd-prime signs can vary independently. Define Mₐ(p) as the sum of a(j)/j over positive odd integers j<p. For every odd prime p, two such models agreeing on all prime signs below p give identical variances at all B<2p, even if they differ at p and at later primes. At cutoff 2p one has the exact increment formula 16p²·[Vₐ(2p)−Vₐ(2p−1)]=1+2p·a(p)Mₐ(p). The response Mₐ(p) is never zero: for p=3 it is 1, and for larger p a prime in the upper half of the summation interval isolates a nonzero signed numerator. The two possible variances at 2p have distance |Mₐ(p)|/(4p), so agreement at this cutoff is equivalent to agreement at p, provided the earlier signs agree. This identifies the earliest cutoff at which the sign becomes observable in this model.

Sparse exact and noisy diagonal identifiability. Let N be a positive integer cutoff and x(p) a real observation indexed by the odd primes p≤N. Given only Vₐ(2p) for each odd prime p≤N, every positive coefficient a(n) with n≤N is uniquely determined. No off-diagonal covariance is required. More generally, suppose x(p) is a common measured value for two admissible models a and b. If |x(p)−Vₐ(2p)|<|Mₐ(p)|/(8p) and |x(p)−V_b(2p)|<|M_b(p)|/(8p) for every odd prime p≤N, then a(n)=b(n) for every 1≤n≤N. The bounds are strict half-gaps and depend only on earlier signs. Induction over the primes proves the assertion, including when the signs at later primes are not known.

Explicit rational reconstruction. The inverse processes the positive integers in increasing order, initially assigning −1 at two and +1 to the other primes. At an odd prime p it completes the current assignment multiplicatively on squarefree positive integers (products of distinct primes, including one) and sets nonsquarefree coefficients to zero. Call this temporary completion f. It computes the base V_f(2p−1)+1/(16p²) and the response M_f(p)/(8p). For the two candidate signs it adds or subtracts the response from the base and chooses the prediction closest to x(p), breaking ties in favor of +1. It then replaces the sign at p. The variance used in the computation is the finite double sum of f(i)f(j)(gcd(i,j)²−1)/(12ij) over 1≤i,j≤B at cutoff B, which equals the actual complete-period variance. With rational input x(p), all arithmetic and comparisons in this finite recursion are rational and executable; x need only be evaluated at the indicated primes. After processing through N, the decoder D(x,N,n) returns the product of the reconstructed signs at the distinct prime divisors of n if n is squarefree, and zero otherwise. At n=1 the product is empty and equals 1. The correctness theorem proves D(x,N,n)=a(n) for 1≤n≤N whenever the observations meet the strict half-gap conditions for a. Thus each recovered coefficient is exact; errors do not propagate as continuously perturbed coefficients into later steps. No complexity or running-time advantage is asserted.

The ideal arithmetic spectrometer theorem. Exact rational observations of the Möbius signal exist. The very same rational decoder is correct for every admissible unknown-sign model satisfying the stated finite precision conditions. For any infinite rational observation sequence compatible with μ at every finite cutoff, define the series H from the actual decoder output, with coefficient D(x,n,n) and weight n^(−2z) at each positive n. For Re z>1/2 this series converges absolutely and equals 1/ζ(2z). It admits a global meromorphic continuation H and an entire normalization Z such that H(z)=(2z−1)/Z(z) and Z(1/2)=1, with H(z)=1/ζ(2z) when 2z≠1 (as meromorphic functions, with pole orders understood locally). In Re z>0, Z(z)=0 exactly when 2z is a nontrivial zeta zero; its order of vanishing, the number of powers of the displacement from the zero that can be removed before reaching a nonzero analytic factor, equals the multiplicity of that zero. For every positive integer r, H has a pole of order r (the negative of its meromorphic local order) at z exactly when 2z is a nontrivial zeta zero of multiplicity r. There are no missing zeros, additional zeros of the normalization or spurious poles in this half-plane. The analytic conclusion is obtained from the decoded sequence, not by defining the decoder in terms of ζ or prescribing the Möbius coefficients. No Riemann hypothesis is assumed.

Scientific significance and scope. The known covariance identity and the classical reciprocal-zeta Dirichlet series are inputs, not novelty claims. The mathematical contribution is the intervening inverse theory: universal noncancellation of all even reference weights; precise visibility of an unknown prime sign in a quadratic variance; sparse exact and stable identification; and a concrete rational inverse connecting these finite observations to a complete analytic spectrum. Unlike a parity computation for a fixed reference, this result establishes what information is retained in the diagonal observations within the unknown-sign model. It does not assert that the raw Dirichlet series of variance increments has all those poles, that a finite number of noisy measurements certifies a count of zeta zeros in a bounded region, that the diagonal tolerance is uniformly polynomial for arbitrary cutoffs, or that computing the observations or decoding is faster than established zeta methods. Spectral completeness uses an infinite compatible sequence, although every coefficient uses only a finite prefix. The eight statements have passed independent formal comparison with the standard three Lean foundational axioms. Scientific originality, priority, practical utility and independent specialist acceptance remain open.

Logical structure of the eight statements. The proof has two complementary arithmetic routes, not a single chain in which every numbered statement depends on the preceding one. The numbers below identify the eight selected statements in their formal comparison order.

The covariance route:

1. Universal covariance inversion establishes nonvanishing at every even step for every reference cutoff R≥2 and recovers −μ(2k).
2. Finite noisy covariance recovery adds an explicit error tolerance and exact integer recovery to this inverse.
3. Calibrated exact spectral correspondence connects the recovered coefficients to the reciprocal-zeta series, and proves exact zero and pole multiplicities for the calibrated construction.

The diagonal route:

4. The first observable diagonal cutoff identifies the first measurement that distinguishes an unknown prime sign and proves a strictly positive separation between its two possible values.
5. Sparse exact diagonal identifiability extends this local distinction by induction to the entire finite coefficient prefix.
6. Sparse noisy diagonal identifiability extends the uniqueness guarantee to observations within the strict half-gap.
7. Rational diagonal decoder correctness realizes the local prediction rule as an explicit finite inverse, with exact recovery under the stated error conditions.
8. The ideal arithmetic spectrometer theorem applies that same decoder to compatible Möbius observations at all finite cutoffs. The recovered full Möbius sequence and the reciprocal-zeta identity yield the complete spectrum with exact multiplicities. This last step uses the analytic correspondence for the full reciprocal zeta function, rather than assuming that the raw diagonal spectrum is complete.

The logical picture can be read as follows (arrows indicate mathematical progression, not necessarily direct dependencies between the named Lean declarations):

    Complete-period covariance kernel
      ├─ Covariance observations with arbitrary reference
      │    → (1) Universal inversion
      │       ├→ (2) Stable integer recovery
      │       └→ (3) Calibrated spectral correspondence
      │          → Exact spectrum from covariance
      │
      └─ Diagonal variance observations with unknown signs
           → (4) First observable cutoff and nonzero response
              ├→ (5) Exact sparse identification
              ├→ (6) Noisy sparse identification
              └→ (7) Explicit rational decoder and correctness
                    + compatible Möbius data at every cutoff
                    + reciprocal-zeta identity and analytic order theory
                    → (8) Ideal arithmetic spectrometer theorem
                       → Exact spectrum from decoded variance.

    Exact spectrum from covariance ─────┐
                                        ├→ Common spectral outcome:
    Exact spectrum from decoded variance┘   all nontrivial zeta zeros,
                                            with their full multiplicities.

Earlier registered research. The complete-period covariance kernel is part of the mathematical foundation of the [positive linear variance law](https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000028&version=1), registered on December 7, 2026. The [unconditional two-sided quarter-power oscillation theorem](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000034&version=1), registered on December 12, 2026, studies the averaged remainder of the original variance and establishes a separate analytic consequence of surviving poles. The present inverse theorem addresses a different question: whether the full nontrivial zero spectrum is recoverable from the observations after decoding. The earlier variance asymptotic and oscillation conclusion are not required as hypotheses of the present inverse. These registrations provide scientific context and provenance, not evidence that the present result has itself been registered or scientifically accepted.

Conclusion: two complementary routes to one complete spectrum. The covariance route establishes universality with respect to the choice of reference: any integer reference cutoff R≥2 permits exact recovery of −μ(2k), with an explicit finite precision guarantee. Writing c(k)=−μ(2k), these coefficients also determine the full Möbius sequence by classical parity identities: for positive odd n, μ(n)=c(n), and for positive even n, μ(n)=−c(n/2). In particular c(1),…,c(N) determine μ(n) for every 1≤n≤N. The diagonal route establishes a different form of identifiability on a class of unknown sign models: the unknown odd-prime signs, not supplied to the inverse, are recoverable from sparse quadratic variance observations alone by an explicit rational decoder. Its precision guarantee is response-dependent, whereas the covariance tolerance can be specified from the cutoff indices alone. Neither route requires observations from the other.

The two routes agree on the spectrum, although they produce different analytic functions. Write H_C for the varying-reference covariance series and H_D for the series of the diagonal decoder output on compatible Möbius data. In their common half-plane of absolute convergence, Re z>1/2,

    H_C(z) = 1/[(1−2^(−2z))ζ(2z)],
    H_D(z) = 1/ζ(2z),
    H_D(z) = (1−2^(−2z)) H_C(z).

The finite factor 1−2^(−2z) is analytic and nonzero throughout Re z>0 because |2^(−2z)|=2^(−2 Re z)<1. More generally, the fixed-reference calibrated construction differs from H_D by the finite Euler product F_R defined above: H_D=F_R H_R, where H_R is its calibrated meromorphic continuation. These relations extend meromorphically to the positive half-plane; multiplication by a nonvanishing analytic factor preserves local zero and pole orders. Thus both routes identify exactly the same nontrivial zeros ρ at the rescaled points ρ/2, with no loss of multiplicity. The exact spectral equivalence here is a consequence of the established reciprocal-zeta and order formulas, not an additional independently selected statement.

Taken together, the eight statements establish the ideal arithmetic spectrometer in two complementary senses: freedom of reference in covariance inversion and lossless reconstruction from the diagonal alone within the unknown-sign model. Spectral completeness is their common scientific outcome. In the formal comparison, however, statement (8) specifically proves the diagonal data-to-spectrum theorem, while statement (3) establishes the calibrated covariance correspondence. The common outcome in the diagram summarizes these established results; it is not a ninth theorem or a claim that statement (8) requires covariance observations. Finite coefficient recovery, infinite-data spectral completeness and the unresolved problem of certified finite-data zero counts remain distinct.

**Further reading and verification.** The [full scientific account and supporting proofs](docs/ideal-arithmetic-spectrometer.md) explains all eight selected statements, their dependencies and the separately established conditional polynomial precision result. It forms part of [§1.2.11](docs/main-result-details.md#1211-general-covariance-inversion-and-ideal-arithmetic-spectrometry). The [Mathlib-only Challenge](palomar/theorem-04/GeneralSpectrographChallenge.lean), [Solution](palomar/theorem-04/GeneralSpectrographSolution.lean), [substantive Lean proof](GeneralSpectrographResearch.lean), [scientific metadata](palomar/theorem-04/formalization.yaml) and [verification record](docs/building-and-verification.md#ideal-arithmetic-spectrometer-verification) are available. This principal result is promoted by the project lead; it has passed independent formal comparison but has not been submitted to or registered by Palomar.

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
- [General covariance and diagonal inverse proof](GeneralSpectrographResearch.lean), [ideal arithmetic spectrometer package](palomar/theorem-04/) and [detailed scientific account](docs/ideal-arithmetic-spectrometer.md).
- Arnaud Durand and Stéphane Jaffard, [Multivariate Davenport series](https://arxiv.org/abs/1205.2343), related sawtooth series; Christoph Aistleitner, István Berkes and Kristian Seip, [GCD sums and systems of dilated functions](https://arxiv.org/abs/1210.0741), related GCD forms.
- [Apache License 2.0](LICENSE).
