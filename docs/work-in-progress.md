## 2. Work in progress

[↑ Back to table of contents](../README.md#table-of-contents)

### 2.1. Current research target

**M008 — A general arithmetic spectrograph for Riemann zeros from covariance and variance.** The project lead has designated this extension of [§1.1.3](../README.md#113-an-exact-arithmetic-spectrograph-for-the-nontrivial-zeros-of-the-riemann-zeta-function) under [§6.6](maintenance-rules.md#66-research-workflow). The question is what one can recover from a single reference other than 2, or even from the diagonal alone. A useful answer must say how many observations suffice, what precision they need and what can be certified about zeros.

**Observations.** For integers B, R ≥ 0 let E(B,m) be the [Möbius rounding signal](main-result-details.md#121-definitions-periodicity-and-centering), with E(0,m) = 0. Write Q(B,R) for the covariance of E(B,m) and E(R,m), averaging the product of their deviations from their means over m = 0,…,T−1. The positive integer T must be divisible by 1,…,max(B,R). Write V(B) = Q(B,B). An observation is one complete-period value. Generating one such value may itself require a very long period.

**Proposed theorem.** For any integer N ≥ 2, recover the coefficients c(k) = −μ(2k) for 1 ≤ k ≤ N in either of two ways.

- At each k choose **any** integer R ≥ 2, even a different one for each k. Use only Q(2k,R) and Q(2k−1,R) from that column, with the reference known.
- Use only the diagonal V(B) through B = 2N. Require a genuine inverse result also for unknown multiplicative signs on squarefree numbers. Prove when a sign becomes identifiable and give a quantitative tolerance for errors in the observations.

For exact data over all k the decoded series must converge absolutely and satisfy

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

**Formalization status.** The initial [M008 Lean module](../GeneralSpectrographResearch.lean) implements the rectangular covariance formula, period independence, the scaled increment identity and coefficient recovery conditional on a nonzero reference weight. Compilation and kernel replay of these initial declarations passed on [the verified snapshot](https://github.com/alexodas/TruncatedSieveFlux/commit/d56ed0df20ae87ebe8ef239743002fcc610c7cf2), as recorded in [Chapter 4](building-and-verification.md). The next formal step implements the exact weight at R = 2, the nonpositive-coefficient step inequality, and unconditional recovery for 2 ≤ R ≤ 5. Compilation and kernel replay of those declarations passed on [commit ae48fc8](https://github.com/alexodas/TruncatedSieveFlux/commit/ae48fc867dd8984df517018599caac020f9d1156), including unconditional recovery for 2 ≤ R ≤ 5. The subsequent formal step implements the exact decomposition for 6 ≤ R ≤ 9 and combines both finite ranges to recover coefficients for 2 ≤ R ≤ 9; these declarations passed compilation and kernel replay on [commit 7983382](https://github.com/alexodas/TruncatedSieveFlux/commit/79833822afa30bcd4c2cb25ef03bfc57c7f605b3). For the unbounded reference range R ≥ 10, the next Lean step implements the Bertrand prime selection and the classification of its positive multiples in the reference sum. Those prime-selection and multiple-classification declarations passed the same verification run. The next step formalizes integer summand numerators, the common denominator not divisible by the isolating prime, the exact prime filter, and the scaled decomposition into an integer isolated numerator and a prime-free denominator term. The denominator-isolation declarations passed compilation and kernel replay on [commit 9f9522a](https://github.com/alexodas/TruncatedSieveFlux/commit/9f9522a726cf3ef60fb13f84fdef02661dabc215). The next formal step implements noncancellation of the isolated numerator in ZMod q, transfer to the full weight, universal nonvanishing and unconditional recovery at every reference cutoff R ≥ 2. These declarations passed compilation and kernel replay on [commit e368412](https://github.com/alexodas/TruncatedSieveFlux/commit/e368412100399caef5befcbeb565ca9d1ee4e1f9), establishing universal nonvanishing and coefficient recovery. The finite-precision extension below implements the half-unit error bound and unique integer recovery; that extension passed compilation and kernel replay on [commit 6c4206b](https://github.com/alexodas/TruncatedSieveFlux/commit/6c4206b630c70e1451d6a7ece1a1cf0cd0ba1b6b). The next formal step implements the common-denominator integer identity, the reciprocal lower bound for the weight, and unique recovery using the least common multiple tolerance. Those declarations passed compilation and kernel replay on [commit 511962d](https://github.com/alexodas/TruncatedSieveFlux/commit/511962d58e5f8e2a32a506da4e99daa1449b32b8). The next formal step implements the restricted Möbius recovery using a single nonzero covariance calibration; that step passed compilation and kernel replay on [commit 5ed4a53](https://github.com/alexodas/TruncatedSieveFlux/commit/5ed4a53efd51ebf212dd21173dd9333f3be53d6b). The next formal step implements the principal-character coefficient identity, absolute convergence and exact finite Euler product for the calibrated Dirichlet series, and nonvanishing of that product on the positive half-plane. These declarations passed compilation and kernel replay on [commit 1e3cf21](https://github.com/alexodas/TruncatedSieveFlux/commit/1e3cf213fe6aa749933ff4d95e77bc92a8774c92). The concluding analytic step implements the holomorphic zero representation, its nonzero value at one half, the meromorphic continuation and its agreement with the calibrated Dirichlet series, and the zero and pole correspondence with exact orders. This final analytic step passed compilation and kernel replay on [commit d0a05fe](https://github.com/alexodas/TruncatedSieveFlux/commit/d0a05fed2d24c84c85533ae4c150330a013a8cb6). The unified research statement `general_arithmetic_spectrograph` now collects these results, explicitly including the varying-reference series and identification of the unique rounded integer with −μ(2k). The unified statement and those two explicit corollaries passed compilation and kernel replay on [commit 8f17d65](https://github.com/alexodas/TruncatedSieveFlux/commit/8f17d65fd476b4213e683f6824e4b28604ee054f). The universal inversion, finite noisy recovery and calibrated spectral correspondence statements have been selected for independent comparison in [the new candidate package](building-and-verification.md#general-reference-independent-comparison-candidate). The three-statement independent package passed strict Comparator; the other M008 objectives remain open.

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

**An alternative using only one measured calibration.** For fixed R let P_R be the product of the primes at most R. If gcd(k,P_R) = 1, every d ≤ R satisfies gcd(2k,d) = gcd(2,d). Thus W(2k,R) = W(2,R) and ΔQ(2,R) = Q(2,R) ≠ 0, since Q(1,R) = 0. Consequently

    k · ΔQ(2k,R) / Q(2,R) = μ(k)     when gcd(k,P_R) = 1.

Define the coefficient to be zero at all other k. The Dirichlet series of these coefficients with weights k^(−2z), initially for Re z > 1/2, is

    H_R(z) = 1 / [ζ(2z) · ∏ (1 − p^(−2z))],     product over primes p ≤ R.

Each factor of the finite product is nonzero for Re z > 0. The normalized zero function (2z − 1)/H_R(z) therefore preserves all nontrivial zeta zeros with multiplicity and has no additional zeros there. Its value at z = 1/2 is ∏ (1 − 1/p) over the same primes. At R = 2 this gives precisely the original normalization. This version avoids evaluating W but discards the indices sharing a prime with the reference. The earlier formula retains them and also works for changing R. Neither statement identifies the spectrum of the raw, unscaled column.

#### 2.2.2. The first observable cutoff on the diagonal

To test whether the data really determine unknown signs, replace μ by a real multiplicative function a. This means a(1) = 1 and a(uv) = a(u)a(v) for coprime positive integers u,v. Set a(2) = −1, let each odd prime have an independently chosen sign ±1 and put a(n) = 0 whenever a prime square divides n. Write Vₐ for the variance of this signal and ΔVₐ(n) = Vₐ(n) − Vₐ(n−1). The sign at 2 is part of the assumptions. No odd prime sign is supplied to the reconstruction.

**Formalization status.** The new Lean development introduces arbitrary real coefficients and the unknown multiplicative-sign model, proves the complete-period quadratic form and row-and-column increment, and implements prime invisibility below twice the prime and a half-gap sign discrimination lemma. These declarations passed compilation and kernel replay on the verified research snapshot. The next step formalizes the integer-valuedness of the unknown-sign coefficients and the universal noncancellation of the odd reciprocal response by isolating a prime denominator using Bertrand's postulate. These declarations passed compilation and kernel replay. The next step implements the specialized first-visible row and increment, the exact response formula, and uniqueness of a sign from one perturbed variance observation when the lower-cutoff variance and response are known. These declarations passed compilation and kernel replay. The next step implements agreement of lower coefficients from earlier prime signs, independence of the lower-cutoff variance from all later signs, and exact and noisy sparse diagonal identifiability by strong induction. These declarations passed compilation and kernel replay on [commit 21f4dde](https://github.com/alexodas/TruncatedSieveFlux/commit/21f4ddedb28188111666cb64319c7a35f2bd667a). The first observable cutoff and sparse exact and response-dependent noisy identifiability passed strict independent comparison in theorem-04 on [run 49016391448](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/49016391448). The uniform polynomial precision tradeoff is under formal development: the auxiliary reciprocal response, pairwise separation, large-response selection and prime-product row and increment passed compilation and kernel replay in run 49018340039. The next step implements the strict product-cutoff gap and local polynomial-noise uniqueness conditional on a separated prime pair. In parallel it defines a data-only noncomputable inverse by the compatible-model constraint and links the decoded Möbius sequence to the full reciprocal-zeta Dirichlet series and exact meromorphic spectrum in a unified statement. These declarations passed compilation and full kernel replay in [run 49020976952](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/49020976952). A separate explicit sequential decoder now implements finite prime-sign products, deterministic nearest-prediction comparisons and recursion through the cutoff, with a correctness theorem and agreement with the compatible-model inverse. A rational realization now uses the finite quadratic covariance kernel and exact rational comparisons, with cast-compatibility and coefficient-correctness declarations and the reciprocal-zeta Dirichlet series of its output. The real-valued completion proof was repaired after a dependent conditional rewrite failure. The rational definitions and correctness proofs passed the same full verification run. The two new selected statements in theorem-04 are rational diagonal decoder correctness and the ideal zeta spectrometer directly linked to the rational decoder output, including existence of exact rational observations. Their strict comparison is pending; no runtime or complexity claim is made. The global polynomial identification step is implemented using strong induction and the verified local product gap, with an explicit finite check for primes 13 through 52 and a direct response lower bound for primes through 11. The resulting conditional theorem requires separated auxiliary primes only for primes p ≥ 53 up to N; in particular the unconditional finite-range corollary covers N < 53. These new declarations await verification. The prime-distribution tail and an executable polynomial-tolerance decoder remain open in Lean.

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

#### 2.2.3. A finite test for zero counts

Now specialize to a = μ. The previous reconstructions give exactly the coefficients of [M007](main-result-details.md#1210-fixed-cutoff-covariance-and-exact-spectral-correspondence), so its continuation and both multiplicity statements apply to the decoded infinite series. For finite observations there is a different question. Can they certify a zero count in a bounded region without assuming a lower bound on the spacing between zeros?

**Proposed certificate.** From c(1),…,c(N) recover μ(n) for n ≤ N by taking c(n) for odd n and −c(n/2) for even n. For a complex variable s define the following functions using the data cutoff N.

    M_N(s) = Σ μ(n) · n^(−s),     1 ≤ n ≤ N.
    g(s) = s(s−1) · π^(−s/2) · Γ(s/2) / 2.
    ξ(s) = g(s) · ζ(s), continued to an entire function.

Here Γ is the gamma function. The zeros of the completed function ξ are exactly the nontrivial zeta zeros, with their multiplicities. Choose a real height t and a positive integer j. Set A = 4j + 2, w = A + it and m = ⌊j · log₂ N⌋. Compute the degree-at-most-m Taylor polynomial P of g/M_N at w. Only the derivatives at w are used. In particular this construction never divides by M_N near the unknown zeros.

Put b = 3A/2 and define the explicit constant

    C = 1/2 + (|w| + 2A)(|w−1| + 2A) · Γ(b) / [π^b · (1 − exp(−π))].

The proposed uniform error bound is

    |P(s) − ξ(s)| ≤ 6C / N^j     whenever |s − w| ≤ A.

For a simple closed contour with its interior in this disk, certify that the minimum of |P| on the contour is strictly greater than 6C / N^j. Rouché's theorem then gives exactly as many nontrivial zeta zeros inside as roots of P, counting multiplicity. For the spectrograph divide the locations by two. With fixed j and t, the test eventually passes on every such fixed contour free of zeros of ξ. A failed test gives no zero count.

**Error calculation.** On the disk of radius 2A about w, the classical theta integral for ξ gives |ξ| ≤ C. Indeed, for x ≥ 1 write θ₊(x) = Σ exp(−πn²x) over n ≥ 1. In the identity

    ξ(s) = 1/2 + [s(s−1)/2] · ∫₁^∞ θ₊(x) · [x^(s/2) + x^((1−s)/2)] dx/x,

each power has modulus at most x^b. Bound θ₊(x) by exp(−πx)/(1 − exp(−π)) and extend the resulting gamma integral to start at zero.

On the disk of radius A/2, Re s ≥ 2j + 1. The absolutely convergent reciprocal-zeta series gives |1/ζ(s) − M_N(s)| ≤ N^(−2j)/(2j) by the integral test. Also |M_N(s) − 1| ≤ Σ n⁻² over n ≥ 2, which is less than 3/4. Hence

    |g(s)/M_N(s) − ξ(s)| ≤ 2C · N^(−2j) / j.

Apply Cauchy's coefficient estimate on this smaller circle to compare the first m + 1 Taylor coefficients. Evaluating at distance at most A amplifies their combined error by at most 1 + 2 + … + 2^m < 2N^j. The tail of the Taylor series of ξ, bounded on the circle of radius 2A, contributes at most C · 2^(−m) ≤ 2C / N^j. Adding the two errors proves the proposed bound.

**Scope.** The inputs beyond the recovered coefficients are universal analytic functions and explicit bounds. A numerical application needs certified arithmetic for the coefficients, the boundary inequality and the polynomial root count. No such numerical localization is claimed here. The constant grows rapidly with j and height. This is a sufficient test, with no assertion of practical superiority to direct zeta evaluation. Background on ξ and its functional equation is in [DLMF §25.4](https://dlmf.nist.gov/25.4) and Titchmarsh, revised by Heath-Brown, *The Theory of the Riemann Zeta-Function*, second edition, Chapter II.

#### 2.2.4. How much multiplicity can the variance lose?

This comparison uses the original variance increments, with no sign recovery. For Re z > 1 define

    Dᵥ(z) = Σ [V(n) − V(n−1)] · n^(−z),     n ≥ 1.

Let ρ = β + iγ, with real β and γ, run over **distinct** nontrivial zeta zeros with γ > 0. Write m(ρ) for the multiplicity of ρ and p(ρ) for the pole order of the continuation of Dᵥ at ρ/2, taken as zero at a regular point. For real T ≥ 0 and H > 0 define the total loss

    L(T,H) = Σ [m(ρ) − p(ρ)]     over T < γ ≤ T + H.

**Proposed bound.** There is an absolute constant K such that, writing N(σ,U) for the number of zeta zeros with β ≥ σ and 0 < γ ≤ U counted with multiplicity,

    0 ≤ L(T,H) ≤ K(H + 1) + 3N(2/3,T + H).

In particular, summing over 0 < γ ≤ X gives L(0,X) = O(X). The fraction of the full multiplicity lost is O(1/log X) as X tends to infinity. This sharpens the [existence of surviving poles at arbitrarily large heights](main-result-details.md#1278-unconditional-poles-at-arbitrarily-large-heights) at the level of aggregate counts. No individual zero is guaranteed to survive by this estimate.

**Passage to the variance.** By [§1.2.4.1](main-result-details.md#1241-canonical-variance-and-bounded-averaged-harmonic-correction) the difference between the normalized energy and V(n) is h(n)²/12, where h(n) = Σ μ(d)/d for 1 ≤ d ≤ n and |h(n)| ≤ 2. Its increments are bounded by 1/(3n) in absolute value, so the resulting Dirichlet series is holomorphic on Re z > 0. Adding this correction cannot change a pole or its order. The [energy factorization](main-result-details.md#1257-factorization-of-the-energy-dirichlet-series) and [local order identity](main-result-details.md#1271-meromorphic-local-orders-and-a-conditional-non-cancellation-criterion) therefore give

    m(ρ) − p(ρ) = min{m(ρ), ord_(ρ/2) ζ + ord_(ρ/2) F}.

Here F is the holomorphic arithmetic factor of the energy series and ord is the order of vanishing, zero at a nonzero analytic value.

**Counting the possible losses.** For β outside [1/3,2/3] charge the full multiplicity. Reflection about the critical line preserves height and multiplicity, so the two outer ranges together cost at most 2N(2/3,T + H). In the middle range, 1/6 ≤ Re(ρ/2) ≤ 1/3. Reflecting any numerator zeta zero at ρ/2 charges at most another N(2/3,T + H) in total, since distinct points remain distinct. The zeros of F in this fixed strip over a height interval of length H/2 cost at most K(H + 1) by covering it with the [uniform Jensen disks of §1.2.6.5](main-result-details.md#1265-uniform-local-zero-count-bound-from-jensens-inequality). This proves the claimed inequality.

**Classical input for the rate.** [Ingham's density estimate](https://doi.org/10.1093/qmath/os-11.1.201) gives N(2/3,X) = O(X^(3/4) · (log X)⁵). Use the full classical Riemann–von Mangoldt formula (Titchmarsh, Chapter IX), N(0,X) = (X/(2π)) · log(X/(2π)) − X/(2π) + O(log X), whose [dyadic consequence](main-result-details.md#1277-exact-reduction-from-the-classical-riemannvon-mangoldt-estimate) was used in M006. Together these imply the claimed fraction. For any fixed 0 < ε < 1/4 they also give a lost fraction O(1/log T) uniformly for T^(3/4 + ε) ≤ H ≤ T as T tends to infinity, by subtracting the classical count at the two endpoints. The density estimate and these deductions are additional proof obligations for M008. The existing Lean result on F supplies only its part of the bound.

[↑ Back to table of contents](../README.md#table-of-contents)
