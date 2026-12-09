# TruncatedSieveFlux

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.23736533.svg)](https://doi.org/10.5281/zenodo.23736533)

**Lean 4 and Mathlib formalization of the arithmetic structure and fluctuations of periodic Möbius rounding errors.**

## Executive summary

Alessandro Odasso conceived and directs this progressive research experiment, exploring the use of large language models in mathematical research. OpenAI ChatGPT (GPT-6 series) developed theorem formulations, mathematical proofs and Lean code under his direction. Lean and independent Comparator kernels verify mathematical statements, not novelty or scientific usefulness; independent assessment belongs to the scientific community. See [§4.4](docs/building-and-verification.md#44-human-direction-and-ai-generated-mathematics).

The first principal theorem proves a positive linear variance law with a square-root remainder, unconditionally. It is registered in the [Palomar Registry (PALOMAR-2026-12-07-000028, version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000028&version=1). The second principal theorem, [unconditional two-sided quarter-power oscillations of averaged Möbius rounding variance](#112-unconditional-two-sided-quarter-power-oscillations-of-averaged-möbius-rounding-variance), establishes a lower barrier for the averaged remainder and has passed Lean, NanoDa and con-ron in an independent Comparator check. It is consolidated at the project lead's direction; external registration and specialist assessment remain separate. Further open questions concern the leading constant, sharper remainder estimates, higher moments, Dirichlet-series structure and possible links with prime counting.

## Table of contents

- [Executive summary](#executive-summary)
- [1. Research overview and main results](#1-research-overview-and-main-results)
  - [1.1. Main scientific results](#11-main-scientific-results)
    - [1.1.1. Positive linear variance law for periodic Möbius rounding errors](#111-positive-linear-variance-law-for-periodic-möbius-rounding-errors)
    - [1.1.2. Unconditional two-sided quarter-power oscillations of averaged Möbius rounding variance](#112-unconditional-two-sided-quarter-power-oscillations-of-averaged-möbius-rounding-variance)
  - [1.2. Scientific details and supporting lemmas](docs/main-result-details.md#12-scientific-details-and-supporting-lemmas)
- [2. Work in progress](docs/work-in-progress.md#2-work-in-progress)
  - [2.1. Current research target](docs/work-in-progress.md#21-current-research-target)
  - [2.2. Intermediate results](docs/work-in-progress.md#22-intermediate-results)
- [3. Scientific audience and possible relevance](docs/scientific-audience.md#3-scientific-audience-and-possible-relevance)
- [4. Building and verification](docs/building-and-verification.md#4-building-and-verification)
  - [4.1. Canonical Lean module catalogue](docs/building-and-verification.md#41-canonical-lean-module-catalogue)
  - [4.2. Lean toolchain and build commands](docs/building-and-verification.md#42-lean-toolchain-and-build-commands)
  - [4.3. Palomar and independent statement verification](docs/building-and-verification.md#43-palomar-and-independent-statement-verification)
  - [4.4. Human direction and AI-generated mathematics](docs/building-and-verification.md#44-human-direction-and-ai-generated-mathematics)
  - [4.5. Running independent verification](docs/building-and-verification.md#45-running-independent-verification)
- [5. Research roadmap and open questions](docs/research-roadmap.md#5-research-roadmap-and-open-questions)
- [6. Research methodology and maintenance rules](docs/maintenance-rules.md#6-research-methodology-and-maintenance-rules)
- [7. References](#7-references)

## 1. Research overview and main results

[↑ Back to table of contents](#table-of-contents)

The research studies the signed sum of fractional parts of integer quotients, using the Möbius function to determine which terms contribute and with what signs. It aims to understand the size and distribution of the resulting deterministic fluctuations and their arithmetic correlations. The first result determines the leading growth of the variance. The second identifies an unavoidable two-sided fluctuation in its cutoff-averaged remainder. The [roadmap](docs/research-roadmap.md) records the remaining questions.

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

**Independent formal verification.** The selected theorem is `TruncatedSieveFluxOscillationComparator.variance_quarterPower_oscillation`. Its independent [Challenge](palomar/theorem-02/OscillationChallenge.lean) defines the complete-period variance and the integral using only Mathlib; its [Solution](palomar/theorem-02/OscillationSolution.lean) uses the substantive proofs. Lean, NanoDa and con-ron accepted the statement and proof, with only the permitted standard foundations. No Riemann hypothesis, simplicity assumption, or numerical zero certification is used. See [Chapter 4](docs/building-and-verification.md#43-palomar-and-independent-statement-verification) for the exact verification evidence. The second candidate has not been submitted to or registered by Palomar. Independent human specialist review remains pending.

<details>
<summary>Exact scientific description preserved in the candidate metadata</summary>

The selected theorem jointly establishes a pointwise square-root upper bound and unconditional two-sided quarter-power oscillations for the cumulative cutoff-averaged variance of periodic Möbius rounding errors. There exist real constants C ≥ 1/384, K ≥ 0 and c > 0 such that the complete-period variance V(B) satisfies |V(B) − C B| ≤ K √B for every positive integer cutoff B and every positive common period, meaning a period divisible by every integer from 1 to B. The same coefficient C centers the averaged remainder R(X) = (1/X) ∫₀ˣ V(⌊t⌋) dt − C X/2 for real X ≥ 1, where V(0) = 0 and ⌊t⌋ denotes the greatest integer at most t. Beyond every real threshold X₀ ≥ 1, there exist real X₊ ≥ X₀ and X₋ ≥ X₀ with R(X₊) ≥ c X₊^(1/4) and R(X₋) ≤ −c X₋^(1/4). These are positive and negative oscillation thresholds, not enclosing bounds. As a mathematical consequence of the pointwise estimate, integrating it and accounting for the bounded floor correction gives −K √X − C ≤ R(X) ≤ K √X + C for every X ≥ 1. Thus two outer square-root bounds confine the averaged remainder, whereas the two inner quarter-power thresholds must be reached or crossed at arbitrarily large cutoffs; c may be reduced if necessary to place the thresholds inside the outer bounds. The two outer inequalities are consequences of the selected statement, not additional explicit clauses of the Comparator theorem. The proof uses a Möbius-weighted GCD-energy Dirichlet series, unconditional nonreal poles of its centered Mellin continuation, a positive-measure Landau argument and a quantitative boundary comparison valid for arbitrary pole multiplicity. The bounded harmonic correction transfers the energy excursions to variance. No Riemann hypothesis, zero simplicity, or numerical zero certification is assumed. The result rules out a uniform averaged remainder with exponent below 1/4 but does not establish a matching quarter-power upper bound, sharp constants, excursion frequency, or a converse to the Riemann hypothesis. Mathematical originality and independent specialist review remain open assessments.

</details>

[↑ Back to table of contents](#table-of-contents)

## 7. References

[↑ Back to table of contents](#table-of-contents)

- [Variance proof](VarianceResearch.lean), [supporting sieve identities](SieveSupport.lean), [oscillation foundations](OscillationResearch.lean) and [unconditional analytic bridge](OscillationZetaBridge.lean).
- [Second Comparator package](palomar/theorem-02/) and [Zeta23 dependency provenance](docs/building-and-verification.md#43-palomar-and-independent-statement-verification).
- [The distribution of k-free numbers](https://arxiv.org/abs/1912.04972) — classical lower-bound context for a different counting problem; not a source for the variance oscillation theorem.
- [Palomar registration](https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000028&version=1) and [preserved candidate package](palomar/theorem-01/).
- Ahmadreza Azimifard, [A power-saving asymptotic for a Möbius-weighted GCD quadratic form](https://arxiv.org/abs/2611.00525), 2026 — related result on the identical GCD form.
- Robert Israel, answer to Eric Naslund, [A sum of fractional parts](https://math.stackexchange.com/questions/140499/a-sum-of-fractional-parts), 2012 — known antecedent of the covariance identity.
- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers* — classical arithmetic background.
- Andrew Granville, Dimitris Koukoulopoulos and James Maynard, [Sieve weights and their smoothings](https://arxiv.org/abs/1606.06781) — related sieve-weight moment problems, not the same variance.
- [Zenodo concept DOI](https://doi.org/10.5281/zenodo.23736533); cite the version-specific DOI or exact full Git commit of the snapshot used. [Citation metadata](CITATION.cff).
- [Apache License 2.0](LICENSE).
