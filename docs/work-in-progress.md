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

At z = 1/2 use the removable value Z₂(1/2) = 1/2, given by the residue of ζ at 1. For every complex z₀ with Re z₀ > 0, the target states that Z₂(z₀) = 0 if and only if 2z₀ is a nontrivial zeta zero. The vanishing orders must agree at all such zeros. Thus the intended zero spectrum has no spurious zeros and omits no nontrivial zeta zeros.

**Proof route.** Apply `empiricalModularCovariance_gcd_general` from [VarianceResearch.lean](../VarianceResearch.lean) with one denominator equal to 2. Establish that odd cutoff increments vanish and c(k) = −μ(2k), where μ is the Möbius function. Thus c(k) = μ(k) when k is odd and c(k) = 0 when k is even. Apply the classical Möbius Dirichlet series and remove the Euler factor at 2. For continuation and pole orders, use the local-order framework of [§1.2.7.1](main-result-details.md#1271-meromorphic-local-orders-and-a-conditional-non-cancellation-criterion), the simple pole of ζ at 1, and the inequality |2^(−2z)| < 1 on Re z > 0.

**Scope and status.** The designated formula and both spectral correspondences have been formalized. The acquired results and their verification status are recorded in §2.2. Exactness concerns the full covariance sequence and its analytic continuation. Numerical recovery from a finite sequence and the pole correspondence for the original variance remain open questions. The Dirichlet series identity on the zeta side is classical. The scientific question of distinctiveness concerns its realization through the single covariance with the period-two reference. [NIST DLMF §27.4](https://dlmf.nist.gov/27.4) · [Davenport (1937), related Fourier analysis of arithmetic series](https://doi.org/10.1093/qmath/os-8.1.8)

### 2.2. Intermediate results

The full-configuration build and kernel replay for the five M007 results are recorded in [Chapter 4](building-and-verification.md#m007-fixed-cutoff-spectrograph-verification). The [independent comparison candidate](building-and-verification.md#m007-independent-comparison-candidate) bundles these results in a single statement.

#### 2.2.1. Complete-period covariance at cutoff two

<!-- Stable M007 intermediate result 01 -->

For each nonnegative integer B, the empirical covariance of the centered rounding signals at B and 2 is the same on every positive common period. Indeed, the centered signal at cutoff 2 is the negative of the centered modular fraction with denominator 2. Expanding the other signal and applying the established two-modulus covariance identity gives

    Q(B,2) = −Σ μ(d) · [gcd(d,2)² − 1]/(24d).

Here the sum ranges over d = 1,…,B, μ is the Möbius function and gcd is the greatest common divisor. The formula includes Q(0,2) = 0. The canonical covariance uses the factorial of max(B,2) as its period.

Lean elaboration and kernel replay passed in the targeted local Mathlib environment at the pinned revision. See `empiricalFixedCutoffCovariance_eq_gcd_sum` and `fixedCutoffCovariance_eq_common_period` in [SpectrographResearch.lean](../SpectrographResearch.lean).

#### 2.2.2. The rescaled increments recover odd Möbius coefficients

<!-- Stable M007 intermediate result 02 -->

Subtracting the covariance formulas at B+1 and B leaves the summand with denominator B+1. If B+1 is odd, its greatest common divisor with 2 is 1 and the increment is zero. At an even cutoff 2k with k ≥ 1, the greatest common divisor is 2. The rescaled increment c(k) of §2.1 therefore equals −μ(2k). Multiplicativity gives c(k) = μ(k) when k is odd. If k is even, 4 divides 2k and c(k) = 0.

Lean elaboration and kernel replay passed in the targeted local Mathlib environment at the pinned revision. See `fixedCutoffCovariance_succ_sub`, `fixedCutoffCovariance_succ_eq_of_odd` and `spectrographCoefficient_eq_odd_moebius` in [SpectrographResearch.lean](../SpectrographResearch.lean).

#### 2.2.3. Absolutely convergent spectrograph formula

<!-- Stable M007 intermediate result 03 -->

For complex z with Re z > 1/2, the series H₂(z) of §2.1 converges absolutely and equals

    H₂(z) = 1 / [(1 − 2^(−2z)) · ζ(2z)].

The coefficients from §2.2.2 are the product of the Möbius function and the principal Dirichlet character modulo 2. At the argument 2z the two relevant series are absolutely convergent. Mathlib's Dirichlet convolution theorem identifies the series of these coefficients as the reciprocal of the principal character's L-series. The latter is ζ(2z) multiplied by the single Euler factor 1 − 2^(−2z). This step establishes the identity on the initial half-plane.

Lean elaboration and kernel replay passed in the targeted local Mathlib environment at the pinned revision. See `spectrographDirichletSeries_hasSum` and `spectrographDirichletSeries_eq_zeta` in [SpectrographResearch.lean](../SpectrographResearch.lean).

#### 2.2.4. Holomorphic zero spectrum without spurious zeros

<!-- Stable M007 intermediate result 04 -->

Let ζ₁(s) be the entire function that equals (s − 1) · ζ(s) for s ≠ 1 and has the value 1 at s = 1. Define Z₂(z) = (1 − 2^(−2z)) · ζ₁(2z). This is holomorphic on the complex plane and has value 1/2 at z = 1/2. For Re z > 0, the factor 1 − 2^(−2z) has no zeros. Away from z = 1/2, the factor 2z − 1 is also nonzero. These factors preserve the vanishing order, as does substitution by 2z, whose derivative is 2. Nonvanishing of ζ for Re s ≥ 1 confines the zeros of Z₂ on Re z > 0 to half the nontrivial zeta zeros. For every such point the two analytic orders agree.

Lean elaboration and kernel replay passed in the targeted local Mathlib environment at the pinned revision. See `spectrographZeroFunction_analyticAt`, `spectrographZeroFunction_half`, `spectrographZeroFunction_eq_zero_iff` and `spectrographZeroFunction_zero_order_iff` in [SpectrographResearch.lean](../SpectrographResearch.lean).

#### 2.2.5. Meromorphic continuation and exact pole orders

<!-- Stable M007 intermediate result 05 -->

The function (2z − 1)/Z₂(z) is meromorphic and agrees with H₂(z) on Re z > 1/2. At z = 1/2 its germ is analytic because Z₂(1/2) is nonzero. At every other point of Re z > 0 the numerator is nonzero, so the meromorphic order is the negative of the vanishing order of Z₂. Consequently, for each positive integer r, the continuation has a pole of order r at z exactly when 2z is a nontrivial zeta zero of multiplicity r.

Lean elaboration and kernel replay passed in the targeted local Mathlib environment at the pinned revision. The transitive axiom audit of the covariance, coefficient, series, zero and pole theorems reports only `propext`, `Classical.choice` and `Quot.sound`. See `spectrographContinuation_meromorphicAt`, `spectrographContinuation_eq_dirichletSeries`, `spectrographContinuation_analyticAt_half` and `spectrographContinuation_pole_order_iff` in [SpectrographResearch.lean](../SpectrographResearch.lean).

[↑ Back to table of contents](../README.md#table-of-contents)
