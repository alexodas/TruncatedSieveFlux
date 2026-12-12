## 2. Work in progress

[↑ Back to table of contents](../README.md#table-of-contents)

### 2.1. Current research target

**M008 — A general arithmetic spectrograph for Riemann zeros from covariance and variance.** The project lead has designated this extension of [§1.1.3](../README.md#113-an-exact-arithmetic-spectrograph-for-the-nontrivial-zeros-of-the-riemann-zeta-function) under [§6.6](maintenance-rules.md#66-research-workflow). The question is what one can recover from a single reference other than 2, or even from the diagonal alone. A useful answer must say how many observations suffice, what precision they need and what can be certified about zeros.

**Observations.** For integers B, R ≥ 0 let E(B,m) be the [Möbius rounding signal](main-result-details.md#121-definitions-periodicity-and-centering), with E(0,m) = 0. Write Q(B,R) for the covariance of E(B,m) and E(R,m), averaging the product of their deviations from their means over m = 0,…,T−1. The positive integer T must be divisible by 1,…,max(B,R). Write V(B) = Q(B,B). An observation is one complete-period value. A bound on the number of observations does not bound the cost of generating them.

**Proposed theorem.** For any integer N ≥ 2, recover the coefficients c(k) = −μ(2k) for 1 ≤ k ≤ N in either of two ways.

- At each k choose **any** integer R ≥ 2, even a different one for each k. Use only Q(2k,R) and Q(2k−1,R) from that column, with the reference known.
- Use only the diagonal V(B) through B = 2N. Require a genuine inverse result also for unknown multiplicative signs on squarefree numbers. Prove when a sign becomes identifiable and give a quantitative tolerance for errors in the observations.

For exact data over all k the decoded series must satisfy

    H(z) = Σ c(k) · k^(−2z) = 1 / [(1 − 2^(−2z)) · ζ(2z)]     for Re z > 1/2.

Here ζ denotes the Riemann zeta function and the sum runs over all positive integers. Require the same exact correspondence as in [M007](main-result-details.md#1210-fixed-cutoff-covariance-and-exact-spectral-correspondence). In Re z > 0 the only poles of the continuation of H and the only zeros of the holomorphic extension of (2z − 1)/H(z) must be ρ/2 for nontrivial zeros ρ of ζ, with their full multiplicities. At z = 1/2 the extension has value 1/2. For finite N, seek an explicit error bound that can certify the number of zeros inside a specified contour, counting multiplicity. None of these objectives assumes the Riemann hypothesis.

**A separate test on the original variance.** Recovering coefficients by processing V(B) is different from finding poles in the Dirichlet series of its unprocessed increments. Compare that series with the exact reference by bounding the total multiplicity lost to cancellation. A bound on the total loss leaves open the fate of an individual zero.

**Scientific context.** The [two-denominator covariance](main-result-details.md#122-proof-of-the-variance-asymptotic) and the [reciprocal zeta series](https://dlmf.nist.gov/27.4) are inputs. [Durand and Jaffard](https://arxiv.org/abs/1205.2343) study sawtooth series and their regularity. [Aistleitner, Berkes and Seip](https://arxiv.org/abs/1210.0741) study GCD sums and systems of dilated functions. The points to assess here are identifiability from incomplete covariance data, finite precision and spectral loss on the diagonal. Priority, comparative efficiency and independent scientific assessment remain open.

### 2.2. Intermediate results

M008 is a research target. The previous five M007 results are preserved in [§1.2.10](main-result-details.md#1210-fixed-cutoff-covariance-and-exact-spectral-correspondence). The [original M007 research record](https://github.com/alexodas/TruncatedSieveFlux/blob/0724f0b5df6f09ff82dd408d4b28fb17a44628d3/docs/work-in-progress.md) and its [verification record](building-and-verification.md#m007-independent-comparison-candidate) remain available.

[↑ Back to table of contents](../README.md#table-of-contents)
