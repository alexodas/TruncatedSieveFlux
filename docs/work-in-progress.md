## 2. Work in progress

[↑ Back to table of contents](../README.md#table-of-contents)

### 2.1. Current research target

**M007 — Fixed-cutoff-2 arithmetic spectrograph.** The project lead has designated the spectrograph formula as the next theorem target under [§6.6](maintenance-rules.md#66-research-workflow). The question is whether a single column of the periodic Möbius rounding covariance matrix, with one cutoff fixed at 2, yields every nontrivial zero of the Riemann zeta function with its full multiplicity.

Let B be a nonnegative integer cutoff and m a nonnegative integer. Use the rounding signal E(B,m) of [§1.2.1](main-result-details.md#121-definitions-periodicity-and-centering), with E(0,m) = 0. For a positive integer T divisible by every integer from 1 through max(B,2), define the centered signal Y(B,T,m) = E(B,m) − Ē(B,T), where Ē(B,T) is the mean over m = 0,…,T−1. Define the fixed-cutoff covariance by

    Q(B,2) = (1/T) · Σ Y(B,T,m) · Y(2,T,m),

where the sum ranges over m = 0,…,T−1. The target includes independence from the choice of T. The centered reference takes the value +1/4 at even m and −1/4 at odd m.

For each positive integer k define the rescaled covariance increment c(k). For complex z with real part Re z > 1/2, define its Dirichlet series H₂ by

    c(k) = 16k · [Q(2k,2) − Q(2k−1,2)],
    H₂(z) = Σ c(k) · k^(−2z),

where the series runs over k ≥ 1 and complex powers use the real logarithm of their positive base.

**Proposed theorem.** On Re z > 1/2 the series converges absolutely and satisfies

    H₂(z) = 1 / [(1 − 2^(−2z)) · ζ(2z)],

where ζ is the Riemann zeta function. The right-hand side gives the meromorphic continuation to Re z > 0. For any point z₀ in that half-plane and any positive integer r, H₂ has a pole of order r at z₀ if and only if 2z₀ is a nontrivial zero of ζ of multiplicity r. This is the intended meaning of an exact spectrograph. The theorem is to be proved unconditionally.

To represent the same spectrum by zeros, use the holomorphic extension of

    Z₂(z) = (2z − 1)/H₂(z) = (1 − 2^(−2z)) · (2z − 1) · ζ(2z).

At z = 1/2 use the removable value Z₂(1/2) = 1/2, given by the residue of ζ at 1. The zeros of Z₂ on Re z > 0 are then exactly the half-scaled nontrivial zeta zeros, with their multiplicities.

**Proof route.** Apply `empiricalModularCovariance_gcd_general` from [VarianceResearch.lean](../VarianceResearch.lean) with one denominator equal to 2. Establish that odd cutoff increments vanish and c(k) = −μ(2k), where μ is the Möbius function. Thus c(k) = μ(k) when k is odd and c(k) = 0 when k is even. Apply the classical Möbius Dirichlet series and remove the Euler factor at 2. For continuation and pole orders, use the local-order framework of [§1.2.7.1](main-result-details.md#1271-meromorphic-local-orders-and-a-conditional-non-cancellation-criterion), the simple pole of ζ at 1, and the inequality |2^(−2z)| < 1 on Re z > 0.

**Scope and status.** The target is awaiting Lean formalization. Exactness concerns the full covariance sequence and its analytic continuation. Numerical recovery from a finite sequence and the pole correspondence for the original variance remain open questions. The Dirichlet series identity on the zeta side is classical. The scientific question of distinctiveness concerns its realization through the single covariance with the period-two reference. [NIST DLMF §27.4](https://dlmf.nist.gov/27.4) · [Davenport (1937), related Fourier analysis of arithmetic series](https://doi.org/10.1093/qmath/os-8.1.8)

### 2.2. Intermediate results

There are no acquired intermediate results awaiting consolidation. All 41 M006 entries have been preserved in [§1.2.4–§1.2.9](main-result-details.md#124-cutoff-averaging-and-transfer); the [original research record](https://github.com/alexodas/TruncatedSieveFlux/blob/400bd2e745d8637308d2a9690a94760c5683d4c3/docs/work-in-progress.md) remains available at its immutable revision. Technical evidence and the second Comparator package are documented in [Chapter 4](building-and-verification.md#43-palomar-and-independent-statement-verification).

[↑ Back to table of contents](../README.md#table-of-contents)
