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

The arguments below are mathematical drafts for independent review and Lean formalization. Their status is separate from the [five established M007 results](main-result-details.md#1210-fixed-cutoff-covariance-and-exact-spectral-correspondence), the [original M007 record](https://github.com/alexodas/TruncatedSieveFlux/blob/0724f0b5df6f09ff82dd408d4b28fb17a44628d3/docs/work-in-progress.md) and its [verification record](building-and-verification.md#m007-independent-comparison-candidate).

#### 2.2.1. Every reference works at every even step

Fix integers R ≥ 2 and n ≥ 1. Let ΔQ(n,R) = Q(n,R) − Q(n−1,R). Define the reference weight W by

    W(n,R) = Σ μ(d) · (gcd(n,d)² − 1)/d,     1 ≤ d ≤ R.
    12n · ΔQ(n,R) = μ(n) · W(n,R).

The second line follows by expanding the reference and applying [the complete-period covariance formula](main-result-details.md#122-proof-of-the-variance-asymptotic) term by term. It proves period independence as well. If the moving signal uses an unknown coefficient b(n) in place of μ(n), the right side is b(n) · W(n,R), provided the reference still uses μ.

**Nonvanishing claim.** W(n,R) ≠ 0 for every even n. Thus the same two successive observations yield

    c(k) = −24k · ΔQ(2k,R) / W(2k,R).

This includes all k sharing primes with the reference. For R = 2 the weight is −3/2 and the formula reduces to M007. For R = 1 every observation vanishes. At an odd step n coprime to every d ≤ R the weight also vanishes.

**Why cancellation cannot occur.** For 2 ≤ R ≤ 5 all contributions are nonpositive and d = 2 contributes −3/2. For 6 ≤ R ≤ 9 the terms at 2, 3 and 6 sum to 5/3 if 3 divides n and to −1 otherwise. Each remaining nonzero term is either −24/5 or −48/7, so the sum cannot vanish.

For R ≥ 10 choose a prime q with 2q ≤ R < 4q. Use q = 5 for 10 ≤ R ≤ 13, q = 7 for 14 ≤ R ≤ 19 and Bertrand's postulate applied to ⌊R/4⌋ thereafter. In the last case q ≥ 7. Reduce 6q · W modulo q, interpreting fractions with denominator prime to q by modular inversion. Only d = q, 2q and possibly 3q contribute, since all other denominators are prime to q. Write h = ⌊R/q⌋. Substitution gives the following residues.

| Condition | h = 2 | h = 3 |
| --- | ---: | ---: |
| q divides n | 3 | 1 |
| q does not divide n and 3 divides n | 9 | 25 |
| Neither q nor 3 divides n | 9 | 9 |

For example, when q does not divide n, the term at 2q gives 9 and the term at 3q adds 16 exactly when present and 3 divides n. When q divides n, each relevant squared gcd vanishes modulo q. The entry 25 cannot occur for q = 5. All residues are nonzero.

**Precision.** If the two observed values each have absolute error less than |W(2k,R)|/(96k), rounding the decoded value to the nearest integer is exact. The factor 96 accounts for two input errors and a half-unit rounding margin. Since the least common multiple L of 1,…,R clears the denominators of W, the smaller tolerance 1/(96kL) always suffices. Large R can make this guarantee costly. This bound assumes exact reference weights.

#### 2.2.2. The first observable cutoff on the diagonal

To test whether the data really determine unknown signs, replace μ by a multiplicative function a. This means a(1) = 1 and a(uv) = a(u)a(v) for coprime positive integers u,v. Set a(2) = −1, let each odd prime have an independently chosen sign ±1 and put a(n) = 0 whenever a prime square divides n. Write Vₐ for the variance of this signal and ΔVₐ(n) = Vₐ(n) − Vₐ(n−1). The sign at 2 is part of the assumptions. No odd prime sign is supplied to the reconstruction.

**Claim.** For each odd prime p the first cutoff at which its sign can affect the variance is exactly 2p. In increasing order of p, just the values Vₐ(2p) for odd primes p ≤ N suffice to recover every a(n) for n ≤ N.

For any n ≥ 1, adding the last row and column of the quadratic form gives

    12n² · ΔVₐ(n) = (n² − 1) · a(n)²
                     + 2n · a(n) · Σ a(d) · (gcd(n,d)² − 1)/d,     1 ≤ d < n.

Before 2p the only possible multiple of p is p itself. Its cross terms vanish and its square is known. In particular Vₐ(2p−1) is computable from earlier signs, since every prime at least p in that range is equally isolated. At n = 2p the only contributing earlier denominators are p and the even numbers 2j with j < p. Define M(p) = Σ a(j)/j over odd positive j < p. The row formula simplifies to

    16p² · ΔVₐ(2p) = 1 + 2p · a(p) · M(p).

For p = 3, M(p) = 1. For p ≥ 5 apply Bertrand's postulate to (p−1)/2 to get an odd prime q strictly between p/2 and p. Only j = q has denominator divisible by q, so qM(p) equals a(q) modulo q. Hence M(p) never vanishes. The two possible values of Vₐ(2p) differ by |M(p)|/(4p). This proves both the recovery and the impossibility of earlier recovery, even with exact observations. For example, Vₐ(5) is independent of a(3), whereas 144 · ΔVₐ(6) is either −5 or 7.

**A trade between cutoff and precision.** The preceding gap depends on the earlier signs. There is also a uniform guarantee. Observations through N² with individual absolute errors strictly below 1/(160N²) suffice. At each p ≤ 11 use the preceding rule. For these odd primes |M(p)| ≥ 1 − 1/3 − 1/5 − 1/7 > 3/10, since a(9) = 0. For p ≥ 13 choose two primes p/2 < u < v < p with p(1/u − 1/v) > 1/5.

For p ≥ 53, [Nagura's theorem](https://doi.org/10.3792/pja/1195570997) gives one prime in each of (p/2, 3p/5) and (4p/5, 24p/25), which gives a difference greater than 5/12 after scaling by p. For p = 13,17,19,23,29,31,37,41,43,47 respectively, use (7,11), (11,13), (11,13), (13,17), (17,23), (17,23), (19,23), (23,29), (23,29), (29,37).

For ℓ equal to u or v, put S(t) = Σ a(j)/j over 1 ≤ j < t and M(ℓ,p) = S(p) − a(ℓ)/ℓ. Only ℓ itself is omitted from S(p) when multiples of ℓ are excluded. The two values of M(ℓ,p) differ in absolute distance by at least 1/u − 1/v. Choose the larger in absolute value, so |M(ℓ,p)| > 1/(10p). Separating the multiples of ℓ and p in the row formula gives

    12ℓ²p² · ΔVₐ(ℓp) = ℓ²p² − 1 + 2p(ℓ² − 1) · a(p) · M(ℓ,p)
                                  + 2ℓ(p² − 1) · a(ℓ) · S(ℓ).

All terms except a(p) are known from previous steps. The two predicted increments differ by (1 − 1/ℓ²) · |M(ℓ,p)|/(3p) > 1/(40p²). Subtraction at most doubles the measurement error, so the nearest prediction is unique. The induction uses previously recovered discrete signs, preventing accumulation of rounding errors. These bounds concern the unknown-sign model. They do not measure the cost of computing a complete-period variance.

**Finite checks.** Run `python3 experiments/check_m008.py` from the repository root with Python 3.10 or later. [Source](../experiments/check_m008.py). It compares actual period averages through cutoff 12 with the row and column formulas, checks 65,280 even-step weights for 2 ≤ R ≤ 256, decodes all 256 prime-sign assignments through 23 from their eight diagonal samples, and tests 80 two-prime identities. These are finite checks of the arithmetic, with no numerical claim about zeta zeros.

[↑ Back to table of contents](../README.md#table-of-contents)
