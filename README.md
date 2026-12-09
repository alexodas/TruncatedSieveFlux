# TruncatedSieveFlux

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.23736533.svg)](https://doi.org/10.5281/zenodo.23736533)

**Lean 4 and Mathlib formalization of the arithmetic structure and fluctuations of periodic Möbius rounding errors.**

## Executive summary

Alessandro Odasso conceived and directs this progressive research experiment, exploring the use of large language models in mathematical research. OpenAI ChatGPT (GPT-6 series) developed theorem formulations, mathematical proofs and Lean code under his direction. Lean and independent Comparator kernels verify mathematical statements, not novelty or scientific usefulness; independent assessment belongs to the scientific community. See [§4.4](docs/building-and-verification.md#44-human-direction-and-ai-generated-mathematics).

The first principal theorem proves a positive linear variance law with a square-root remainder, unconditionally. It is registered in the [Palomar Registry (PALOMAR-2026-12-07-000028, version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000028&version=1). The designated research target [M006](docs/work-in-progress.md#21-current-research-target), an unconditional two-sided oscillation theorem for the averaged variance remainder with a quarter-power barrier, has passed Lean compilation and module kernel replay, including the exact integral statement. It remains documented in Chapter 2 pending explicit project-lead consolidation; independent comparison and specialist assessment are separate. Further open questions concern the leading constant, sharper remainder estimates, higher moments, Dirichlet-series structure and possible links with prime counting.

## Table of contents

- [Executive summary](#executive-summary)
- [1. Research overview and main results](#1-research-overview-and-main-results)
  - [1.1. Main scientific results](#11-main-scientific-results)
    - [1.1.1. Positive linear variance law for periodic Möbius rounding errors](#111-positive-linear-variance-law-for-periodic-möbius-rounding-errors)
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

The research studies the signed sum of fractional parts of integer quotients, using the Möbius function to determine which terms contribute and with what signs. It aims to understand the size and distribution of the resulting deterministic fluctuations and their arithmetic correlations. The first result determines the leading growth of the variance. The [roadmap](docs/research-roadmap.md) records the remaining questions.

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

[↑ Back to table of contents](#table-of-contents)

## 7. References

[↑ Back to table of contents](#table-of-contents)

- [Main mathematical proof](VarianceResearch.lean) and [supporting sieve identities](SieveSupport.lean).
- [Palomar registration](https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000028&version=1) and [preserved candidate package](palomar/theorem-01/).
- Ahmadreza Azimifard, [A power-saving asymptotic for a Möbius-weighted GCD quadratic form](https://arxiv.org/abs/2611.00525), 2026 — related result on the identical GCD form.
- Robert Israel, answer to Eric Naslund, [A sum of fractional parts](https://math.stackexchange.com/questions/140499/a-sum-of-fractional-parts), 2012 — known antecedent of the covariance identity.
- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers* — classical arithmetic background.
- Andrew Granville, Dimitris Koukoulopoulos and James Maynard, [Sieve weights and their smoothings](https://arxiv.org/abs/1606.06781) — related sieve-weight moment problems, not the same variance.
- [Zenodo concept DOI](https://doi.org/10.5281/zenodo.23736533); cite the version-specific DOI or exact full Git commit of the snapshot used. [Citation metadata](CITATION.cff).
- [Apache License 2.0](LICENSE).
