## 2. Work in progress

[↑ Back to table of contents](../README.md#table-of-contents)

### 2.1. Current research target

**Designated target: M006 — Unconditional two-sided oscillations and the quarter-power barrier.** The project lead has explicitly selected this objective. The first principal result remains consolidated in [Chapter 1](../README.md#1-research-overview-and-main-results).

**Current status.** The exact designated theorem is proved unconditionally in Lean, including the integral representation and a common positive coefficient for both signs; see [§2.2.41](#2241-unconditional-oscillation-of-the-energy-and-variance) and the successful verification in [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). Retain the designation and acquired results in Chapter 2 until the project lead explicitly authorizes consolidation. The project lead has explicitly selected a separate M006 Comparator candidate in [palomar/theorem-02](../palomar/theorem-02/). Its independent comparison, external registration, and specialist assessment of mathematical distinctiveness have not yet been completed.

**Scientific question and designated theorem.** Does the averaged remainder of the original periodic Möbius rounding variance necessarily oscillate in both directions on at least the quarter-power scale? Let V(B) and C be the variance and its positive leading coefficient from [§1.1.1](../README.md#111-positive-linear-variance-law-for-periodic-möbius-rounding-errors), for positive integer cutoff B, and extend V by V(0) = 0. For a real X ≥ 1 define

    R(X) = (1/X) · ∫₀ˣ V(⌊t⌋) dt − C · X/2,

where the integral is over real t from 0 to X and ⌊t⌋ is the greatest integer at most t.

The target is to prove that there exists a real c > 0 such that, for every real threshold X₀ ≥ 1, there exist real X₊ ≥ X₀ and X₋ ≥ X₀ satisfying

    R(X₊) ≥ c · X₊^(1/4),
    R(X₋) ≤ −c · X₋^(1/4).

The intended conclusion is unconditional, with no assumption of the Riemann hypothesis, simplicity of zeta zeros, or numerical zero certification. It concerns the averaged remainder, not a matching upper bound or a proof of the Riemann hypothesis.

**Development plan and prerequisites.** First audit the exact available Lean statements and dependencies for the zeta zero-counting asymptotic, symmetry of zeros, Jensen's formula and the requisite analytic continuation. Then develop the GCD-energy Dirichlet-series factorization, holomorphy and uniform bounds for its arithmetic factor, the remainder's Mellin transform, the multiplicity-sensitive non-cancellation argument, and the two-sided oscillation argument. The relevant analytic foundations of M005.1 are supporting work within M006; the other M005 objectives remain open. Record each acquired and verified intermediate result below. External formalizations may be reused only after checking their mathematical statements, license, toolchain compatibility and proof dependencies; no additional unproved axioms or proof holes are permitted.

**Intended outcome and limits.** Aim for an independent principal theorem and, subject to complete verification, specialist-literature assessment and separate project-lead authorization, a possible second Palomar submission in a new package. The first registered package must remain immutable. The full analytic dependency closure is now verified on the pinned toolchain. Distinctiveness and independent human review remain separate questions; neither is established by formal verification.

### 2.2. Intermediate results

The numbered entries preserve the progressive scientific development. Statements about obligations remaining at earlier stages describe those stages; the current completion status is in §2.1 and §2.2.39–41.

#### 2.2.1. Canonical variance and bounded averaged harmonic correction

Let B be a nonnegative integer. The canonical variance V(B) is defined using the positive factorial period B!. It agrees with the variance on any positive complete common period, and V(0) = 0. Write E(B) = S(B)/12 for the normalized GCD energy and H(B) for the harmonic Möbius sum defined in §1.2.2. The exact identity is

    E(B) − V(B) = H(B)²/12.

For a function f from the nonnegative integers to the reals, a nonnegative integer N and a real r ≥ 0 with N + r > 0, define the finite cutoff average

    A(f, N, r) = (Σ f(b) + r · f(N))/(N + r),

where the sum is over b = 0,…,N−1. This average is linear, preserves nonnegativity and preserves uniform upper bounds.

For real X > 0, set N = ⌊X⌋ and r = X − N. With C the established variance coefficient, define the finite-cell remainders

    R_V(X) = A(V, N, r) − C · X/2,
    R_E(X) = A(E, N, r) − C · X/2.

The bound H(B)² ≤ 4 yields the exact uniform comparison

    0 ≤ R_E(X) − R_V(X) ≤ 1/3.

Thus the harmonic correction stays bounded under cutoff averaging, independently of X. This provides the arithmetic comparison needed for transferring unbounded oscillations from the energy to the variance. The explicit integral identity and the analytic oscillation argument are separate obligations; neither is asserted by this result.

**Formal references and status.** Verified by Lean compilation and module kernel replay (CI [#250](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48063856505)); the previously selected Comparator statement also passes. Declarations in [OscillationResearch.lean](../OscillationResearch.lean), namespace `TruncatedSieveFlux`: `canonicalVariance_eq_common_period`, `canonicalVariance_zero`, `scaledEnergy_sub_canonicalVariance`, `cutoffAverage_sub`, `cutoffAverage_nonneg`, `cutoffAverage_le_const` and `averagedRemainders_comparison`. These are supporting results, not a new selected Comparator claim.

#### 2.2.2. Exact integral representation

For every real X ≥ 0 and every real-valued sequence f on the nonnegative integers, the function t ↦ f(⌊t⌋) is interval integrable on [0, X]. Set N = ⌊X⌋ and r = X − N. Then

    ∫₀ˣ f(⌊t⌋) dt = Σ f(b) + r · f(N),

where the sum ranges over b = 0,…,N−1. On each whole or partial unit cell the integrand is constant except possibly at the endpoints, which have Lebesgue measure zero. Additivity of interval integration and induction over the whole cells give the identity. No regularity assumption on f is required.

For X > 0, division by X identifies the cutoff average A(f, N, r) of §2.2.1 with the normalized integral. In particular, both R_V and R_E in that section coincide exactly with the corresponding integral remainders. The bound 0 ≤ R_E(X) − R_V(X) ≤ 1/3 therefore holds for the integral remainders themselves. This closes the representation gap in the proposed statement of §2.1; it does not yet prove any unbounded oscillation.

**Formal references and status.** Lean compilation and module kernel replay passed (verification evidence in [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification)). Declarations in [OscillationResearch.lean](../OscillationResearch.lean), namespace `TruncatedSieveFlux`: `floorSequence_integrable_integral_nat`, `floorSequence_integrable_integral`, `cutoffAverage_eq_integral`, `averagedVarianceRemainder_eq_integral` and `averagedEnergyRemainder_eq_integral`. These are supporting results, not a separately selected Comparator statement.

#### 2.2.3. Transfer of two-sided quarter-power oscillations

Use the integral remainders R_E and R_V established in §2.2.2. Suppose there is a real c > 0 such that, for every real threshold X₀ ≥ 1, there exist real X₊ and X₋ at least X₀ with

    R_E(X₊) ≥ c · X₊^(1/4),
    R_E(X₋) ≤ −c · X₋^(1/4).

Then the same conclusion holds for R_V with the positive constant c/2. Indeed, apply the premise at the larger threshold max(X₀, (2/c)^4). The positive excursion then absorbs the bounded loss of at most 1/3, since (c/2) · X₊^(1/4) ≥ 1. The negative excursion transfers directly because R_V ≤ R_E. The two witnesses need not coincide.

This is a proved conditional implication. It reduces M006 to establishing the two-sided oscillations of the normalized GCD energy; the premise is not yet established. No hypothesis about the zeta zeros is used for this transfer.

**Formal reference and status.** `TruncatedSieveFlux.variance_quarterPower_oscillation_of_energy` in [OscillationResearch.lean](../OscillationResearch.lean), verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). Not a separately selected Comparator statement.

#### 2.2.4. First Riesz sum of the energy increments

Let E(B) be the normalized GCD energy of §2.2.1. The zero cutoff satisfies E(0) = 0. For every positive integer n, define the real coefficient a(n) = E(n) − E(n−1).

Finite summation by parts gives, for every real X ≥ 0,

    ∫₀ˣ E(⌊t⌋) dt = Σ a(n) · (X − n),

where the sum ranges over positive integers n ≤ X. Dividing by X for X > 0 gives the exact first Riesz sum representation of the remainder:

    R_E(X) = Σ a(n) · (1 − n/X) − C · X/2.

Here C is the positive leading variance coefficient. This expresses the same remainder as in §2.2.2 in terms of the increments, with no error or limiting approximation. It is the finite starting point for the prospective Dirichlet series of these coefficients; no infinite-series convergence, factorization or analytic continuation is asserted by this result.

**Formal references and status.** Verified by Lean compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In [OscillationResearch.lean](../OscillationResearch.lean), namespace `TruncatedSieveFlux`: `scaledGcdEnergy_zero`, `energyDirichletCoefficient` (indexed by n−1), `sum_cutoffIncrement_riesz`, `scaledEnergy_integral_eq_rieszSum` and `averagedEnergyRemainder_eq_rieszSum`. These are supporting results, not a separately selected Comparator statement.

#### 2.2.5. Arithmetic formula for the Dirichlet coefficients

Let a(n) be the increment of the normalized GCD energy at the positive integer n, as in §2.2.4. For positive integers g, r, s define w(g,r,s) to be 1 when g is squarefree and coprime to both r and s, and 0 otherwise.

The exact coefficient identity is

    a(n) = (1/12) · Σ [μ(r)μ(s)/(rs)] · w(g,r,s),

where the finite sum ranges over positive triples (g,r,s) satisfying gcd(r,s) = 1 and g · max(r,s) = n. In particular every index is at most n. The identity follows by subtracting the finite squarefree triple-sum expressions at cutoffs n and n−1. The triples that enter at the new cutoff are exactly those with boundary index n.

This supplies the arithmetic coefficients needed for the common-factor expansion of the Dirichlet series. It does not by itself establish convergence or an Euler-product factorization.

**Formal references and status.** Verified by Lean compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux`: `mem_gcdEnergyTriples_iff` in [VarianceResearch.lean](../VarianceResearch.lean), and `gcdEnergyTriples_sdiff_succ` and `energyDirichletCoefficient_eq_boundary_sum` in [OscillationResearch.lean](../OscillationResearch.lean). These are supporting results, not a separately selected Comparator statement.

#### 2.2.6. Absolute convergence of the common-factor expansion

Write z for a complex variable and σ for its real part. On positive triples (g,r,s) with gcd(r,s) = 1, define the unnormalized complex term

    T(z;g,r,s) = [μ(r)μ(s)/(rs)] · w(g,r,s) · g^(−z) · max(r,s)^(−z).

Outside that domain the term is zero. Complex powers of positive integers use the real logarithm of the base. The split complex weight agrees with (g · max(r,s))^(−z).

For every σ > 0 and positive r,s the reduced-pair majorization is

    max(r,s)^(−σ)/(rs) ≤ r^(−1−σ/2) · s^(−1−σ/2).

The product on the right is summable over positive pairs, by the p-series test. Using |μ| ≤ 1 and 0 ≤ w ≤ 1 yields a summable separable majorant for the triple terms when σ > 1:

    |T(z;g,r,s)| ≤ g^(−σ) · r^(−1−σ/2) · s^(−1−σ/2).

The formal triple family, including zero-index conventions, is therefore summable in the complex numbers throughout Re z > 1. This establishes the absolute convergence needed for rearranging the common-factor expansion. The identification with the coefficient series, the Euler-product factorization and continuation outside this half-plane are separate obligations.

**Formal references and status.** Verified by Lean compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationResearch.lean](../OscillationResearch.lean): `energyDirichletTripleTerm_eq_unsplit`, `energyReducedPair_majorization`, `energyTripleMajorant_summable`, `energyDirichletTripleTerm_norm_le` and `energyDirichletTripleTerm_summable`. These are supporting results, not a separately selected Comparator statement.

#### 2.2.7. Identification and regrouping of the Dirichlet series

Let a(n) be the coefficients of §2.2.5 and T(z;g,r,s) the unnormalized terms of §2.2.6. For Re z > 1, the coefficient series

    D(z) = Σ a(n) · n^(−z),  n ≥ 1,

is summable and has the exact value

    D(z) = (1/12) · Σ T(z;g,r,s),

where the latter sum ranges over positive triples, with T zero on inadmissible triples. Indeed, the absolute convergence of the triple family permits grouping by the index g · max(r,s); each positive-index fibre is supported on the finite boundary set of §2.2.5 and yields the corresponding weighted coefficient. The formal indexing starts at zero and represents the positive index n by n−1; all terms with a zero modulus vanish.

The same absolute convergence permits another grouping, by the reduced pair:

    D(z) = (1/12) · Σ [μ(r)μ(s)/(rs)] · max(r,s)^(−z) · Σ w(g,r,s) · g^(−z),

where the outer sum is over positive coprime r,s and the inner sum is over positive g. The formal equality uses the iterated sum of T, which includes the pair factor inside the inner sum. This is the exact starting point for the Euler product of the squarefree common-factor series. No factorization by zeta functions or continuation to a larger domain is asserted here.

**Formal references and status.** Verified by Lean compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationResearch.lean](../OscillationResearch.lean): `energyDirichletSeries`, `energyBoundaryIndex`, `energyDirichletTripleTerm_tsum_fiber`, `energyDirichletSeries_hasSum`, `energyDirichletSeries_summable`, `energyDirichletSeries_eq_triple_tsum` and `energyDirichletSeries_eq_pair_tsum`. These are supporting results, not a separately selected Comparator statement.

#### 2.2.8. Euler product for the squarefree common factor

For fixed positive reduced moduli r,s, let w(g,r,s) be the indicator of §2.2.5. For Re z > 1, the common-factor series

    Q(z;r,s) = Σ w(g,r,s) · g^(−z),  g ≥ 1,

has the convergent Euler product

    Q(z;r,s) = ∏ (1 + p^(−z)),

where the product ranges over primes p not dividing rs. Indeed the indicator is multiplicative in g, its value at 1 is 1, and its values at prime powers with exponent at least 2 are zero. At an excluded prime the local factor is 1. The Dirichlet terms are absolutely summable by comparison with the convergent p-series of exponent Re z. This proves the product using Mathlib's general Euler-product theorem, without any condition on zeta zeros.

The extraction of the quotient of zeta functions and the resulting reduced-pair factor are separate subsequent obligations.

**Formal references and status.** Verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationResearch.lean](../OscillationResearch.lean): `coprimeSquarefreeWeight_mul`, `commonFactorDirichletTerm_mul`, `commonFactorDirichletTerm_norm_summable`, `commonFactorDirichletTerm_prime_pow_eq_zero`, `commonFactorDirichletTerm_local_sum`, and `commonFactorDirichletSeries_hasProd`. Not a separately selected Comparator statement.

#### 2.2.9. The zeta quotient and finite prime correction

Let Q(z;r,s) be the restricted squarefree series of §2.2.8, with r,s positive integers. For Re z > 1, the unrestricted squarefree Euler product is

    ∏ₚ (1 + p^(−z)) = ζ(z)/ζ(2z),

where ζ is the Riemann zeta function and p ranges over primes. This follows by dividing the two convergent zeta Euler products, using the nonvanishing of ζ on Re z > 1 and the local identity 1 − p^(−2z) = (1 − p^(−z))(1 + p^(−z)).

Define the finite correction

    P(z;r,s) = ∏_{p | rs} (1 + p^(−z)),

over the distinct prime divisors of rs, with the empty product equal to 1. Each factor is nonzero for Re z > 0, since |p^(−z)| = p^(−Re z) < 1. Thus P is nonzero on that half-plane. Multiplying the restricted product by the finite product at the excluded primes restores the unrestricted Euler product. Consequently, on Re z > 1,

    Q(z;r,s) = [ζ(z)/ζ(2z)] / P(z;r,s).

No assumption on the nontrivial zeros of ζ is used. This identifies the analytic factor for each fixed reduced pair; the factorization of the full outer series and its continuation remain separate steps. In particular, nonvanishing of each finite correction does not imply nonvanishing of their weighted infinite sum.

**Formal references and status.** Verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationResearch.lean](../OscillationResearch.lean): `prime_neg_cpow_norm_lt_one`, `prime_one_add_neg_cpow_ne_zero`, `squarefree_zeta_quotient_hasProd`, `energyExcludedPrimes`, `mem_energyExcludedPrimes_iff`, `not_mem_energyExcludedPrimes_iff`, `energyExcludedPrimeProduct`, `energyExcludedPrimeProduct_ne_zero`, and `commonFactorDirichletSeries_eq_zeta_quotient`. Not a separately selected Comparator statement.

#### 2.2.10. Factorization of the energy Dirichlet series

Let D be the normalized energy-increment Dirichlet series of §2.2.7 and P the finite prime correction of §2.2.9. For Re z > 1, define the arithmetic factor by the convergent series

    F(z) = (1/12) · Σ [μ(r)μ(s)/(rs)] · max(r,s)^(−z) / P(z;r,s),

where the sum ranges over positive coprime integers r,s. The formal series is indexed by all natural pairs with inadmissible terms zero. Separating the reduced-pair weight from the inner common-factor series and applying §2.2.9 gives the identity

    D(z) = [ζ(z)/ζ(2z)] · F(z).

The corrected reduced-pair series is summable in this initial half-plane: the iterated common-factor expansion is summable by §2.2.6–§2.2.7, and its individual inner sums equal the corrected pair terms multiplied by the same nonzero zeta quotient. Cancelling that fixed nonzero multiplier preserves summability.

The definition of F uses only the explicit arithmetic terms, independently of the quotient of zeta functions. This makes it possible to investigate F on a larger half-plane. The identity here does not yet assert convergence, holomorphy or boundedness of F on Re z > 0, nor the existence of uncancelled poles of the continuation of D.

**Formal references and status.** Verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationResearch.lean](../OscillationResearch.lean): `energyReducedPairTerm`, `energyDirichletTripleTerm_eq_pair_mul_common`, `energyArithmeticFactorTerm`, `energyArithmeticFactor`, `energyDirichletTripleTerm_inner_eq`, `energyArithmeticFactorTerm_summable`, and `energyDirichletSeries_eq_zeta_mul_arithmeticFactor`. Not a separately selected Comparator statement.

#### 2.2.11. Uniform subpolynomial bound for the finite prime correction

For every δ > 0 and ε > 0, there is a constant K(δ,ε) > 0 such that, for all positive integers r,s and all complex z with Re z ≥ δ,

    |1/P(z;r,s)| ≤ K(δ,ε) (rs)^ε,

where P is the finite excluded-prime product of §2.2.9.

Indeed, each local inverse factor is bounded in modulus by A = (1 − 2^(−δ))⁻¹ ≥ 1, uniformly in z. Choose an integer N > A^(1/ε). For each prime p ≥ N this local bound is at most p^ε; for p < N it is at most A p^ε. The small-prime contribution is bounded by A^N. The product of distinct prime divisors of rs divides rs and is at most rs, yielding the bound with K(δ,ε) = A^N. No estimate for the distribution of primes is required.

This bound allows the finite correction to be absorbed into the decaying reduced-pair weight with an arbitrarily small loss of exponent. It is an ingredient for absolute and uniform convergence of the arithmetic factor on each closed positive half-plane, not by itself a proof of holomorphy or noncancellation of poles.

**Formal references and status.** Verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationResearch.lean](../OscillationResearch.lean): `primeCorrection_inv_norm_le`, `primeCorrection_bound_one_le`, `energyExcludedPrimeProduct_eq_nat_prod`, and `energyExcludedPrimeProduct_inv_subpolynomial`. Not a separately selected Comparator statement.

#### 2.2.12. Absolute and uniform convergence of the arithmetic factor

For every δ > 0, the estimate of §2.2.11 with ε = δ/4 and the separable reduced-pair bound of §2.2.6 give a constant Kδ > 0 such that

    |f(r,s;z)| ≤ Kδ · r^(−1−δ/4) · s^(−1−δ/4)

for positive r,s and Re z ≥ δ. Here f(r,s;z) is the corrected pair term defining F in §2.2.10, before the constant multiplier 1/12; inadmissible indices contribute zero. The product of the two convergent p-series is summable. Consequently the corrected series converges absolutely for Re z > 0 and uniformly (as a limit of finite sums) on each closed half-plane Re z ≥ δ > 0.

Furthermore, for every δ > 0 there is Mδ ≥ 0 such that |F(z)| ≤ Mδ for all Re z ≥ δ, including arbitrarily large imaginary parts. These estimates do not require cancellation between Möbius terms. They establish the convergence and boundedness needed for the analytic study of F; they do not themselves establish holomorphy, nonvanishing or uncancelled poles of D.

**Formal references and status.** Verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationResearch.lean](../OscillationResearch.lean): `energyReducedPairTerm_norm_le`, `energyArithmeticMajorant`, `energyArithmeticMajorant_summable`, `energyArithmeticFactorTerm_uniform_majorant`, `energyArithmeticFactorTerm_norm_summable`, `energyArithmeticFactorTerm_summable_of_pos`, `energyArithmeticFactorTerm_hasSumUniformlyOn`, and `energyArithmeticFactor_bounded_halfPlane`. Not a separately selected Comparator statement.

#### 2.2.13. Holomorphy of the arithmetic factor

The arithmetic factor F is holomorphic throughout the open half-plane Re z > 0. For every fixed positive integer n, the complex function z ↦ n^(−z) is entire. The excluded-prime product and the uncorrected reduced-pair terms are therefore entire, including the identically zero terms at inadmissible indices. The finite excluded-prime product is nonzero for Re z > 0, so its quotient with the reduced-pair term is holomorphic there. The summable uniform majorant of §2.2.12 and the Weierstrass theorem for holomorphic series establish holomorphy of F, with no hypothesis about zeta zeros.

This establishes the analytic regularity required for the proposed meromorphic continuation and for Jensen's formula on disks contained in the positive half-plane. It does not assert nonvanishing of F in that half-plane or the existence of uncancelled poles.

**Formal references and status.** Verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationResearch.lean](../OscillationResearch.lean): `differentiable_natCast_neg_cpow`, `energyExcludedPrimeProduct_differentiable`, `energyReducedPairTerm_differentiable`, `energyArithmeticFactorTerm_differentiableAt`, `energyArithmeticFactor_differentiableOn`, and `energyArithmeticFactor_analyticOnNhd`. Not a separately selected Comparator statement.

#### 2.2.14. Uniform approach to a nonzero constant on the right

There is a constant K ≥ 0 such that

    |F(z) − 1/12| ≤ K · 2^(1−Re z)     for Re z ≥ 1.

The corrected pair (1,1) contributes exactly one to the unnormalized series. All other admissible pairs have max(r,s) ≥ 2. Splitting the power at real exponent 1 extracts the factor 2^(1−Re z), while the finite prime correction is controlled by the bound in §2.2.11 with δ = 1 and ε = 1/4. The resulting majorant is summable by §2.2.12. This gives a rate of convergence to 1/12 independent of the imaginary part.

In particular, for every ε > 0 there is R ≥ 1 such that |F(z) − 1/12| < ε whenever Re z ≥ R. Taking ε = 1/24 also gives a threshold R ≥ 1 such that |F(z)| ≥ 1/24 throughout Re z ≥ R. Together with the half-plane bound and holomorphy, this supplies centers for Jensen's inequality at arbitrary heights. It does not exclude zeros further to the left in Re z > 0.

**Formal references and status.** Verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationResearch.lean](../OscillationResearch.lean): `energyArithmeticFactorTerm_one_one`, `energyReducedPairTerm_norm_le_right`, `energyArithmeticFactorTerm_tail_majorant`, `energyArithmeticFactor_right_decay`, `energyArithmeticFactor_uniform_right_limit`, and `energyArithmeticFactor_right_norm_lower`. Not a separately selected Comparator statement.

#### 2.2.15. Uniform local zero-count bound from Jensen's inequality

Let δ > 0. There are constants A ≥ 1 and M ≥ 1 such that, if the center c satisfies Re c ≥ A, the inner and outer radii satisfy 0 < r < R, and the outer disk satisfies R ≤ Re c − δ, the sum of the zero divisor of F on the closed inner disk is bounded by

    N_F(c,r) ≤ log(24 M) / log(R/r).

The bound counts zeros with their analytic multiplicities. Indeed, the uniform bound on the outer circle is M, while the modulus at the center is at least 1/24 by §2.2.14. Jensen's inequality applies because F is holomorphic throughout the outer disk. All constants are independent of the height of the center.

For a fixed strip δ ≤ Re z ≤ b with b ≥ δ, choose a ≥ max(A,b,δ+1), r = a − 3δ/4 and R = a − δ/2, using the constants for the half-plane Re z ≥ δ/2. Then for every real t, the closed inner disk centered at a + it contains the part of the strip with |Im z − t| ≤ δ/4 and its zero count is bounded uniformly in t. The outer disk remains in the positive half-plane. This establishes the local bound and the geometric cover, not yet the global count or a comparison with the zeta zero divisor.

**Formal references and status.** Verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationResearch.lean](../OscillationResearch.lean): `energyArithmeticDiskZeroCount`, `energyClosedBall_re_lower`, `energyArithmeticDiskZeroCount_jensen`, and `energyArithmeticDiskZeroCount_strip_cover`. Not a separately selected Comparator statement.

#### 2.2.16. Global linear zero-count bound in fixed vertical strips

For every fixed 0 < δ ≤ b there exists C(δ,b) ≥ 0 such that, for every T ≥ 0, the sum of the zero divisor of F in the compact rectangle δ ≤ Re z ≤ b, 0 ≤ Im z ≤ T satisfies

    N_F(δ,b,T) ≤ C(δ,b) · (T+1).

The cover of §2.2.15 can be chosen with its entire inner disk in Re z ≥ δ/2. A grid of heights jδ/4, with j from zero to the ceiling of 4T/δ, covers the rectangle by these disks. The divisor of F is nonnegative, agrees with its local order wherever the domains overlap, and has finite support on each compact domain in the positive half-plane. Thus summing the uniformly bounded disk counts yields an upper bound for the rectangle count even when disks overlap. The number of disks is at most 4T/δ + 2. The count is with multiplicity, not merely the number of distinct zero locations.

This supplies the O(T) budget for cancellation by F in the strip where denominator zeros are to be compared with numerator zeros. The comparison with the zeta zero count and the existence of an uncancelled pole are separate obligations.

**Formal references and status.** Verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationResearch.lean](../OscillationResearch.lean): `energyArithmeticDiskZeroCount_strip_cover_inside`, `energyArithmeticStrip`, `energyArithmeticStrip_isCompact`, `energyArithmeticStripZeroCount`, `energyDivisor_finset_sum_le`, `energyHeightGrid_cover`, `energyArithmeticZeroCount_le_disk_cover`, and `energyArithmeticStripZeroCount_linear`. Not a separately selected Comparator statement.

#### 2.2.17. Meromorphic local orders and a conditional non-cancellation criterion

Write D for the Dirichlet series of §2.2.10 and G(z) = ζ(z) F(z)/ζ(2z) for its quotient expression, agreeing with D when Re z > 1. In the region Re z > 0, Im z > 0, the quotient expression is meromorphic. Its local order is the integer

    ord_z G = ord_z ζ − ord_(2z) ζ + ord_z F.

Here the local order of a meromorphic germ is positive at a zero, zero at a regular nonzero germ, and negative at a pole. The three factor orders are finite: each analytic factor is nonzero somewhere in its connected domain. The substitution z ↦ 2z preserves the local order because its derivative is nonzero. The totalized value of a quotient at a denominator zero is not the meromorphic germ's order.

There is a constant C ≥ 0 such that, for every T ≥ 0 and every finite set S of complex points with 1/4 ≤ Re z ≤ 1/2 and 0 < Im z ≤ T, the strict inequality

    Σ_(z∈S) ord_(2z) ζ > Σ_(z∈S) ord_z ζ + C(T+1)

implies that at least one z in S satisfies ord_z G < 0. Indeed, the sum of orders of F on S is bounded by the strip count of §2.2.16. If every point had nonnegative quotient order, summing the exact local order identities would contradict the strict inequality. This is a proved conditional implication. It requires no simplicity of zeros or Riemann hypothesis, but it does not yet establish the required strict inequality for a particular set of zeta zeros. The zeta zero-counting and symmetry results must still be connected to the formal criterion.

**Formal references and status.** Verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationResearch.lean](../OscillationResearch.lean): `energyZetaContinuation`, `energyZetaContinuation_eq_dirichletSeries`, `analytic_meromorphicOrderAt_ne_top_of_nonzero`, `energyArithmeticFactor_order_ne_top`, `energyZeta_analytic_upper`, `energyZeta_order_ne_top`, `energyZeta_double_order`, `energyZetaContinuation_meromorphicAt`, `energyLocalOrder`, `energyZetaContinuation_order`, `energyArithmeticLocalOrder_sum_le_strip`, and `energyZetaContinuation_pole_of_count_gap`. Not a separately selected Comparator statement.

#### 2.2.18. Finite zeta zero windows and half-strip multiplicity comparison

For real 0 ≤ L and U, let Z(L,U) be the set of zeros of ζ in 0 ≤ Re z ≤ 1 and L < Im z ≤ U. This set is finite by compactness of the enclosing closed rectangle and Mathlib's finiteness of zeta zeros on compact sets. Mathlib's nonvanishing for Re z ≥ 1 also excludes the right boundary. At positive heights the integer local order of ζ is nonnegative, finite, and zero when ζ does not vanish. Define N(L,U) as the sum of those orders over Z(L,U).

For a finite set with nonnegative weights, suppose each point strictly to the left of Re z = 1/2 has its reflected point in the set with equal weight. The reflection z ↦ (1 − Re z) + i Im z is injective and maps the open left half into the closed right half. Consequently the left-half weight is at most half the total, and the closed right-half weight is at least half the total.

Applying this finite argument to Z(L,U) proves the same inequalities for N(L,U), conditional on reflection symmetry of the actual zeta zeros and equality of their local orders. This is not a claim that the analytic symmetry premise or the Riemann–von Mangoldt estimate has already been formalized in this project. The split assigns critical-line zeros only to the closed right half.

**Formal references and status.** Verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationResearch.lean](../OscillationResearch.lean): `energyZetaWindow_rectangle_compact`, `energyZetaWindowSet`, `energyZetaWindowSet_finite`, `energyZetaWindow`, `mem_energyZetaWindow`, `energyZetaWindow_re_lt_one`, `energyZetaLocalOrder_nonneg`, `energyZetaLocalOrder_eq_zero_of_ne_zero`, `energyZetaReflect`, `energyZetaReflect_injective`, `energyZetaWindow_half_counts`, `energyZetaWindowCount`, and `energyZetaWindowCount_half_counts`. Not a separately selected Comparator statement.

#### 2.2.19. Conditional existence of uncancelled poles at unbounded heights

For T ≥ 0 let S(T) consist of the points ρ/2 obtained from the distinct zeta zero locations ρ satisfying 1/2 ≤ Re ρ ≤ 1 and 2T < Im ρ ≤ 4T. Halving is injective, and nonvanishing on Re ρ = 1 gives 1/4 ≤ Re(ρ/2) < 1/2. All candidate points have T < Im z ≤ 2T.

The sum of denominator orders on S(T) equals the right-half multiplicity in Z(2T,4T). The numerator zeta orders on S(T) are bounded by the left-half multiplicity in Z(T,2T), since nonzero values have order zero. Under the reflection symmetry premise of §2.2.18, these two bounds are respectively at least N(2T,4T)/2 and at most N(T,2T)/2.

Consequently, for the constant C from §2.2.17, a strict gap

    N(2T,4T) − N(T,2T) > 2C(2T+1)

forces a genuine pole of the quotient expression G at a candidate point. A leading dyadic-window asymptotic of the form N(T,2T) = A T log T + O(T), with A > 0, implies this strict gap for every sufficiently large T. The proof uses the elementary growth of log T and the uniform linear error bound. In particular the full logarithmic error in the classical Riemann–von Mangoldt estimate is not required for this step.

The resulting verified conditional implication asserts that for every real H there exists a pole z with 1/4 ≤ Re z < 1/2 and Im z > H. The two premises are represented by explicit propositions: reflection symmetry with local orders and the leading dyadic asymptotic for the actual window count. Neither premise has yet been discharged. No Riemann hypothesis, simplicity assumption or numerical zero certification is used. This is not yet a proof of the unconditional pole claim or of M006.

**Formal references and status.** Verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationResearch.lean](../OscillationResearch.lean): `energyZetaHalf_injective`, `energyZetaCandidates`, `energyZetaCandidates_location`, `energyZetaCandidates_denominator_count`, `energyZetaCandidates_numerator_le`, `energyZetaMultiplicitySymmetry`, `energyZetaContinuation_pole_of_dyadic_gap`, `energyZetaDyadicAsymptotic`, `energyZetaDyadicAsymptotic_gap`, and `energyZetaContinuation_unbounded_poles_of_zeta_inputs`. Not a separately selected Comparator statement.

#### 2.2.20. Preservation of local orders by the functional equation

For Im z > 0, Mathlib's functional equation for the uncompleted zeta function reads

    ζ(1−z) = E(z) ζ(z),

where E(z) = 2(2π)^(−z) Γ(z) cos(πz/2). The multiplier is analytic and nonzero throughout this upper half-plane: the base of the complex power is nonzero, the exceptional Gamma arguments are nonpositive integers, and the zeros of the cosine factor occur only at real arguments z. The map z ↦ 1−z is analytic with derivative −1. Therefore multiplication by E and composition with this map preserve the local order, giving

    ord_(1−z) ζ = ord_z ζ.

This transfers the multiplicity to the point 1−z, which lies in the lower half-plane. The additional conjugation symmetry is needed to transfer it to 1−conj(z), at the original height. The functional-equation order result itself has no additional analytic premise.

**Formal references and status.** Verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationResearch.lean](../OscillationResearch.lean): `energyZetaFunctionalFactor`, `energyZeta_two_pi_ne_zero`, `energyZeta_ne_neg_nat_of_im_pos`, `energyZeta_ne_one_of_im_pos`, `energyZetaFunctionalFactor_ne_zero`, `energyZetaFunctionalFactor_analyticAt`, `energyZeta_functionalEquation`, and `energyZeta_order_one_sub`. The functional-equation proof uses Mathlib, with the reflection strategy also informed by [Zeta23/ZetaReflect.lean](https://github.com/PalomarArchive/anthropics--zeta-23-lean--94784dd69547/blob/cec57f919ccf34e5fa5372b4ba332f7c848bbb6e/Zeta23/ZetaReflect.lean) (Apache-2.0); no external module is imported. Not a separately selected Comparator statement.

#### 2.2.21. Unconditional zeta reflection symmetry with multiplicity

The Dirichlet series of ζ in Re z > 1 is invariant under simultaneous conjugation of the argument and the value. The analytic identity theorem extends that equality to the connected punctured plane excluding z = 1. Thus ζ(conj(z)) = conj(ζ(z)) away from the pole.

Conjugating a local analytic factorization preserves its vanishing order, including the case of an identically zero germ. For ζ the analytic and meromorphic orders agree at the analytic points used here. Combining this conjugation result with §2.2.20 gives equality of the orders at z and 1−conj(z), for positive heights, and transports zero locations under the same reflection.

The proposition expressing the actual window multiplicity symmetry of §2.2.19 is therefore proved unconditionally. The unbounded-pole implication now has only one remaining premise: the leading dyadic-window asymptotic. The actual Riemann–von Mangoldt estimate has not yet been imported or certified in this project.

**Formal references and status.** Verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationResearch.lean](../OscillationResearch.lean): `energyZeta_conj_right`, `energyZeta_conj_ne_one`, `energyZeta_conj`, `energyConj_tendsto`, `energyAnalyticAt_conj_conj`, `energyAnalyticOrderAt_conj_conj`, `energyZeta_analyticOrder_conj`, `energyZeta_order_conj`, `energyZetaReflect_eq_conj_one_sub`, `energyZetaMultiplicitySymmetry_proved`, and `energyZetaContinuation_unbounded_poles_of_count`. The proof strategy is adapted from [Zeta23/ZetaReflect.lean](https://github.com/PalomarArchive/anthropics--zeta-23-lean--94784dd69547/blob/cec57f919ccf34e5fa5372b4ba332f7c848bbb6e/Zeta23/ZetaReflect.lean) (Anthropic, PBC, Apache-2.0) using only Mathlib imports. Not a separately selected Comparator statement.

#### 2.2.22. Compatibility with the classical open-strip zero count

For L ≥ 0, the zero window of §2.2.18 has no points on either real-part boundary: nonvanishing for Re z ≥ 1 excludes the right boundary, and the proved reflection symmetry excludes the left boundary. Hence the closed-strip window coincides exactly with the classical window of zeros in 0 < Re z < 1 and L < Im z ≤ U.

At every positive-height point the integer meromorphic order of ζ equals the natural analytic order (which is finite). Consequently the real-valued count N(L,U) is exactly the cast of the natural multiplicity sum over the classical open-strip window. There is no discrepancy in window endpoints or multiplicities.

For constants A > 0, k, C and T₀, a bound

    |N(T,2T) − A T (log T + k)| ≤ C log T     (T ≥ T₀, T ≥ 0)

implies the leading dyadic asymptotic of §2.2.19, with linear error constant |C| + A|k| and threshold max(T₀,1). This supplies the interface to Riemann–von Mangoldt but does not prove that estimate. The external count theorem still requires a verified integration.

**Formal references and status.** Verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationResearch.lean](../OscillationResearch.lean): `energyZetaWindow_re_pos`, `energyZetaWindowSet_eq_open`, `energyZetaLocalOrder_eq_analyticOrder_toNat`, `energyZetaWindowCount_eq_open_finsum`, and `energyZetaDyadicAsymptotic_of_log_error`. Not a separately selected Comparator statement.

#### 2.2.23. Exact reduction from the classical Riemann–von Mangoldt estimate

Let N_cl(L,U) be the natural sum of analytic vanishing orders over the classical open-strip window of §2.2.22. The equality N(L,U) = N_cl(L,U), with the natural count cast to a real number, holds for L ≥ 0. If constants C and T₀ satisfy

    |N_cl(T,2T) − (T/(2π))(log(T/(2π)) + 2 log 2 − 1)| ≤ C log T

for all T ≥ T₀, then the required leading dyadic asymptotic follows by the logarithm identity and §2.2.22. In particular for every real H the quotient expression G has a genuine pole z with 1/4 ≤ Re z < 1/2 and Im z > H. This is a verified implication from the exact classical dyadic estimate, not a proof of the estimate itself. The analytic input must still be supplied by a compatible, independently checked formal proof.

**Formal references and status.** Verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationResearch.lean](../OscillationResearch.lean): `energyZetaClassicalCount`, `energyZetaWindowCount_eq_classical`, `energyZetaDyadicAsymptotic_of_classical_RvM` and `energyZetaContinuation_unbounded_poles_of_classical_RvM`. Not a separately selected Comparator statement.

#### 2.2.24. Unconditional poles at arbitrarily large heights

The classical dyadic Riemann–von Mangoldt estimate of §2.2.23 is now supplied by the verified Zeta23 port. Its zero window and natural analytic multiplicities agree exactly with those of the project's classical count. The imported theorem `Zeta23.RvM.rvM_main`, applied to the unconditionally constructed `Zeta23.gammaFacts`, therefore discharges the remaining premise of the non-cancellation argument.

Consequently, for every real H there exists a complex point z such that

    1/4 ≤ Re z < 1/2,    Im z > H,    ord_z G < 0,

where G(z) = ζ(z) F(z)/ζ(2z) is the continued energy Dirichlet series and ord_z G is its meromorphic local order. Thus infinitely many genuine poles survive cancellation, with unbounded positive imaginary parts. This result is unconditional, counts multiplicities, and uses neither the Riemann hypothesis nor simple or numerically certified zeta zeros.

The existence of these poles does not itself establish oscillations of the averaged variance. The remaining analytic obligations include identifying the Mellin transform of the averaged energy remainder, cancelling the principal pole at z = 1 with the correct leading coefficient, establishing regularity on the relevant positive real axis, and proving the two-sided Landau oscillation argument.

**Formal references and status.** Verified by compilation, module kernel replay and transitive axiom inspection; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationZetaBridge.lean](../OscillationZetaBridge.lean): `energyZetaClassicalCount_eq_zeta23`, `energyZetaClassical_RvM`, `energyZetaDyadicAsymptotic_proved`, and `energyZetaContinuation_unbounded_poles`. Not a separately selected Comparator statement.

#### 2.2.25. Square-root growth of the averaged energy remainder

Write C for the established positive variance coefficient and K = 8 D/12, where D is the convergent nonnegative divisor majorant of §1.2.2. For every nonnegative integer B, the normalized GCD energy E satisfies

    |E(B) − C B| ≤ K √B + 2/3.

This follows from the established variance estimate and the bounded harmonic correction. For real 0 ≤ t ≤ X, the floor inequalities 0 ≤ t − ⌊t⌋ < 1 and monotonicity of the square root imply

    |E(⌊t⌋) − C t| ≤ K √X + 2/3 + C.

Integrating this uniform bound over [0,X] and dividing by X gives, for every X > 0,

    |R_E(X)| ≤ K √X + 2/3 + C.

Here R_E is the normalized integral remainder of §2.2.2. In particular R_E(X) = O(√X) as X tends to infinity. This is a growth estimate for the prospective Mellin transform; absolute integrability, holomorphy and its exact representation are separate obligations. It is not a quarter-power upper bound.

**Formal references and status.** Verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationResearch.lean](../OscillationResearch.lean): `scaledGcdEnergy_sub_linear_le`, `scaledGcdEnergy_floor_sub_linear_le`, and `averagedEnergyRemainder_growth`. Not a separately selected Comparator statement.

#### 2.2.26. Mellin integral of a single first-Riesz kernel

Let n > 0 be a real cutoff and z a complex number with Re z > 0. Both complex power functions in the expanded kernel are absolutely integrable on (n,∞). Their difference has the exact integral

    ∫ₙ^∞ [t^(−z−1) − n · t^(−z−2)] dt = n^(−z) / [z(z+1)].

Complex powers of positive reals use the real logarithm. The proof evaluates the two improper power integrals separately and combines them algebraically, using the nonvanishing of z and z+1 in the stated half-plane.

This is the single-term Mellin kernel for the first Riesz mean in §2.2.4. The exchange of the infinite coefficient sum with integration, the subtraction of the leading term and the holomorphic continuation of the remainder transform are separate obligations.

**Formal references and status.** Verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationResearch.lean](../OscillationResearch.lean): `energyRieszKernel_integrableOn` and `energyRieszKernel_integral`. Not a separately selected Comparator statement.

#### 2.2.27. Absolute integral control of the first-Riesz kernel

Let n > 0 be a real cutoff, z a complex number, and σ = Re z > 0. For every real t ≥ n, the expanded kernel factors as (1 − n/t) times t^(−z−1). Its modulus is therefore at most t^(−σ−1). Integrating this bound gives

    ∫ₙ^∞ |t^(−z−1) − n · t^(−z−2)| dt ≤ n^(−σ)/σ.

Define the extended kernel to be zero for t ≤ n and equal to the expanded kernel for t > n. This extension is integrable over the real line. Its integral is the value proved in §2.2.26, and its integral of the norm satisfies the same upper bound. These facts supply the individual absolute integral estimates required for the prospective exchange of the coefficient series with integration; that exchange is not yet asserted here.

**Formal references and status.** Verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationResearch.lean](../OscillationResearch.lean): `energyRieszKernel_norm_le`, `energyRieszKernel_integral_norm_le`, `energyRieszKernel_integrable`, `energyRieszKernel_integral_univ`, and `energyRieszKernel_integral_norm_univ_le`. Not a separately selected Comparator statement.

#### 2.2.28. Absolute coefficient convergence and termwise Mellin–Riesz integration

Let z be complex with σ = Re z > 1, and let a(n) = E(n) − E(n−1) for positive integers n, where E is the normalized GCD energy. The nonnegative summable majorant of the triple expansion controls the norm of the sum on each boundary fibre. Summing these bounds proves

    ∑ₙ≥₁ |a(n) n^(−z)| < ∞.

Let K_n(t,z) be the zero-extended first-Riesz kernel of §2.2.27. Every weighted kernel a(n) K_n(·,z) is integrable. The sum of their absolute integrals is finite, by the bound

    ∫_ℝ |a(n) K_n(t,z)| dt ≤ |a(n) n^(−z)| / σ.

Consequently, the theorem on exchanging summation and integration for a series of integrable functions with summable norm integrals applies. Using the individual integral from §2.2.26 gives the exact identity

    ∫_ℝ ∑ₙ≥₁ a(n) K_n(t,z) dt = D(z) / [z(z+1)],

where D is the energy Dirichlet series of §2.2.4. The pointwise identification of the kernel sum with the normalized Riesz mean, subtraction of the leading term, and analytic continuation of the remainder transform remain separate obligations.

**Formal references and status.** Verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationResearch.lean](../OscillationResearch.lean): `energyDirichletSeries_norm_summable`, `energyRieszWeightedKernel_integrable`, `energyRieszWeightedKernel_integral_norm_summable`, and `energyRieszWeightedKernel_tsum_integral`. Not a separately selected Comparator statement.

#### 2.2.29. Exact Mellin representation of the centered averaged energy

Write C for the positive variance density, R_E for the averaged energy remainder, D for the energy Dirichlet series, and z for a complex variable with Re z > 1.

At every positive real argument t, the zero-extended weighted kernel series reduces to the finite Riesz sum over positive integers n ≤ t. The endpoint term, when t is an integer, vanishes. The series equals

    [R_E(t) + C t/2] t^(−z−1).

It vanishes for t ≤ 1. The summability of the absolute integrals established in §2.2.28 implies genuine Lebesgue integrability of the summed kernel, not just an equality of totalized integrals. The linear main term is also integrable for Re z > 1 and satisfies

    ∫₁^∞ (C t/2) t^(−z−1) dt = C/[2(z−1)].

Subtracting this integral from the termwise Mellin–Riesz identity proves both absolute integrability of the centered integrand and the exact representation

    ∫₁^∞ R_E(t) t^(−z−1) dt = D(z)/[z(z+1)] − C/[2(z−1)].

The identity is unconditional on the initial half-plane Re z > 1. Holomorphy on the larger half-plane permitted by the square-root growth estimate, removability of the principal singularity, and the oscillation argument are not asserted by this result.

**Formal references and status.** Verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationResearch.lean](../OscillationResearch.lean): `energyRieszWeightedKernel_tsum_eq_mean`, `energyRieszMean_mellin`, `energyLinearTerm_mellin`, `energy_integrable_tsum_of_summable_integral_norm`, `energyRieszMean_mellin_integrable`, `energyLinearTerm_mellin_integrable`, and `averagedEnergyRemainder_mellin`. Not a separately selected Comparator statement.

#### 2.2.30. Holomorphy of the remainder Mellin transform

Let R_E be the averaged energy remainder and let C be the variance density. The square-root growth bound of §2.2.25 implies that, for t ≥ 1,

    |R_E(t)| ≤ (8D₀/12 + 2/3 + C) √t,

where D₀ denotes the finite GCD-energy majorant total. Define f(t) = R_E(t)t^(−3) for t > 1 and f(t) = 0 otherwise. The initial Mellin identity of §2.2.29 at z = 2 gives integrability of f. At infinity f(t) = O(t^(−5/2)); near zero it vanishes, and hence satisfies every power bound there.

The shifted Mellin transform M(z) = mellin(f, 3−z) is holomorphic throughout Re z > 1/2 by the differentiability theorem for Mellin transforms with power bounds. Its integral expression is

    M(z) = ∫₁^∞ R_E(t)t^(−z−1) dt.

In the initial half-plane Re z > 1 it agrees with the Dirichlet expression of §2.2.29. In particular M is holomorphic in a neighborhood of z = 1. Identification of the explicit meromorphic continuation across that point, and the subsequent oscillation argument, remain separate obligations.

**Formal references and status.** Verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationResearch.lean](../OscillationResearch.lean): `energyMellinInput_integrable`, `averagedEnergyRemainder_sqrt_bound`, `energyMellinInput_isBigO_top`, `energyMellinInput_isBigO_zero`, `energyRemainderMellin_eq_integral`, `energyRemainderMellin_differentiableAt`, and `energyRemainderMellin_eq_dirichlet`. Not a separately selected Comparator statement.

#### 2.2.31. Meromorphic continuation and preservation of nonreal poles

Let F be the arithmetic factor of the energy Dirichlet series, C the variance density, and M the centered remainder Mellin transform of §2.2.30. Define the meromorphic expression

    G(z) = ζ(z) F(z) / [z(z+1) ζ(2z)] − C/[2(z−1)].

For Re z > 1 this expression agrees with M. The verified residue of ζ at one, together with the removable singularity theorem applied to its normalized numerator with its value repaired at one, establishes meromorphy of ζ at every complex point. The arithmetic factor is holomorphic on Re z > 0, so G is meromorphic throughout that half-plane, in the sense of punctured germs even at singular points.

If Re z > 0, Im z > 0, and the uncentered energy continuation has negative local order at z, then the centered continuation has exactly the same order: division by z(z+1) changes no order there, and subtraction of the principal term, which is analytic at z, cannot cancel a pole. Thus the previously established nonreal poles of the energy continuation survive centering.

The Mellin transform M is analytic at every point with Re z > 1/2. The identity of the meromorphic germs of G and M on that larger half-plane, removability at one, and real-axis regularity needed for the oscillation argument remain separate obligations.

**Formal references and status.** Verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationResearch.lean](../OscillationResearch.lean): `energyRemainderContinuation_eq_mellin`, `energyRemainderContinuation_meromorphicAt_upper`, `energyRemainderContinuation_order_of_pole`, `energyRemainderMellin_analyticAt`, `energyZeta_meromorphicAt_all`, and `energyRemainderContinuation_meromorphicAt`. Not a separately selected Comparator statement.

#### 2.2.32. Meromorphic uniqueness and removal of the exceptional real singularities

Write G for the centered meromorphic continuation of §2.2.31 and M for the holomorphic Mellin transform of §2.2.30. Since G and M coincide on Re z > 1, the meromorphic identity principle on the connected half-plane Re z > 1/2 proves equality of their punctured germs at every point of that half-plane.

Consequently G has nonnegative meromorphic order throughout Re z > 1/2. In particular its apparent principal singularity at z = 1 is removable. This argument identifies the germ, rather than asserting equality of the totalized function values at a singular point.

At z = 1/2, the reciprocal of ζ(2z) admits an analytic representative. Indeed, the normalized zeta function ζ₁(w) = (w−1)ζ(w), analytically repaired at w = 1, has ζ₁(1) = 1. Thus (2z−1)/ζ₁(2z) represents the reciprocal on a punctured neighborhood of one half. Substitution in G proves nonnegative order at z = 1/2.

At every point with Re z > 0, z ≠ 1, 2z ≠ 1 and ζ(2z) ≠ 0, the explicit expression G is analytic. To obtain unconditional regularity on the entire positive real axis, it remains to exclude real zeta zeros in (0,1). The Landau oscillation argument has not yet been established.

**Formal references and status.** Verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationResearch.lean](../OscillationResearch.lean): `energyRemainderContinuation_eventuallyEq_mellin`, `energyRemainderContinuation_order_nonneg_right`, `energyRemainderContinuation_principal_removable`, `energyRemainderContinuation_half_removable`, and `energyRemainderContinuation_analyticAt_regular`. Not a separately selected Comparator statement.

#### 2.2.33. Positive real-axis regularity and unbounded centered poles

For a real argument u with 0 < u < 1, the Euler–Maclaurin representation at cutoff one gives

    ζ(u) = 1/2 − 1/(1−u) + u ∫₁^∞ (⌊t⌋+1/2−t)t^(−u−1) dt.

The absolute value of the last term is at most 1/2, by the pointwise bound |⌊t⌋+1/2−t| ≤ 1/2 and the convergent power integral. Consequently Re ζ(u) ≤ 1−1/(1−u) < 0. Together with the nonvanishing theorem for Re u > 1, this excludes zeros at positive real arguments other than the principal pole. The Euler–Maclaurin identity is supplied by the already verified Zeta23 port.

Let G be the centered continuation of §2.2.31. Combining the regular-point criterion with the two removable exceptional points of §2.2.32 yields

    ord G(u) ≥ 0 for every real u > 0.

Here nonnegative order asserts the existence of an analytic representative of the punctured germ, not necessarily equality with the totalized value at a removable singularity.

Moreover, pole-order preservation and the unconditional zero-count argument of §2.2.24 give, for every real H, a complex point z satisfying

    1/4 ≤ Re z < 1/2,   Im z > H,   ord G(z) < 0.

Thus the centered continuation has arbitrarily high nonreal poles in the target strip and no positive real poles. This establishes the spectral hypotheses needed for the planned Landau argument. It does not by itself establish the two-sided oscillation bound, a complete characterization of which zeta zeros survive cancellation, or the Riemann hypothesis.

**Formal references and status.** Verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationZetaBridge.lean](../OscillationZetaBridge.lean): `energyZeta_real_re_neg`, `energyZeta_real_ne_zero`, `energyRemainderContinuation_real_order_nonneg`, and `energyRemainderContinuation_unbounded_poles`. Not a separately selected Comparator statement.

#### 2.2.34. Positive exponential transforms and the moment convergence criterion

Let μ be a positive measure and let X be a real-valued measurable function that is nonnegative almost everywhere. Define the convergence set

    S = {v ∈ ℝ : ∫ exp(v X) dμ is absolutely integrable}.

This set is downward closed: if b ∈ S and a ≤ b, then a ∈ S. In particular every a < b belongs to the interior of S. The complex exponential transform

    L(z) = ∫ exp(z X) dμ

is analytic at every point with Re z < b whenever b ∈ S. No probability normalization is required.

For v in the interior of S, all exponentially weighted moments

    mₙ(v) = ∫ Xⁿ exp(v X) dμ

are integrable, and they equal the corresponding real derivatives of the exponential transform. If d ≥ 0, the weighted moments are integrable, and the series

    ∑ₙ [dⁿ/n!] mₙ(v)

is summable, then v+d ∈ S. Indeed, each term of the pointwise exponential series is nonnegative almost everywhere; summability of the integrals of the norms implies integrability of the sum, which is exp((v+d) X). This is a genuine convergence conclusion rather than an identity of totalized integrals.

These results supply the positivity and moment-series step of the planned Landau argument. The contradiction at a finite regular convergence boundary, the identification with the particular centered Mellin continuation, and the quantitative two-sided oscillation conclusion remain to be established.

**Formal references and status.** Verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationResearch.lean](../OscillationResearch.lean): `energyLandau_integrableExpSet_mono`, `energyLandau_mem_interior`, `energyLandau_complexMGF_analyticAt`, `energyLandau_weighted_moments`, `energyLandau_integrable_tsum`, and `energyLandau_exp_integrable_of_moment_series`. Not a separately selected Comparator statement.

#### 2.2.35. Landau's finite convergence boundary principle

Retain the positive measure μ, the almost everywhere nonnegative real function X, and the exponential convergence set S of §2.2.34. Suppose b is a finite real boundary such that every v < b belongs to S and every v > b lies outside S.

There cannot exist a real analytic function f at b agreeing with the real exponential transform on an interval (b−ε,b), with ε > 0. To prove this, choose a sufficiently small δ > 0 and shift the analytic power series centered at b to the interior exponent v = b−δ. Its shifted radius contains the positive displacement 2δ. Local equality with the exponential transform identifies its coefficients uniquely as the weighted moments divided by factorials. Convergence of this Taylor series at displacement 2δ, together with the positive-moment criterion of §2.2.34, then gives

    v + 2δ = b + δ ∈ S,

contradicting the upper boundary property.

This establishes the finite-boundary singularity principle for arbitrary positive measures, without probability normalization. Application to the specific nonnegative modified energy remainder, and the quantitative comparison at a nonreal pole lying exactly on the target boundary, remain separate obligations.

**Formal references and status.** Verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationResearch.lean](../OscillationResearch.lean): `energyLandau_exp_integrable_of_powerSeries` and `energyLandau_no_analytic_boundary`. Not a separately selected Comparator statement.

#### 2.2.36. Forced convergence up to a regular real threshold

Retain the positive measure μ, the almost everywhere nonnegative real function X, the exponential convergence set S, and the complex exponential transform L of §2.2.34.

Suppose c ∈ S, c < a, and a function G is meromorphic throughout Re z < a, has nonnegative meromorphic order at every real u < a, and agrees with L as a punctured germ at some point z₀ with Re z₀ < c. Then

    v ∈ S for every real v < a,
    ord G(z) ≥ 0 whenever Re z < a.

The first assertion follows by contradiction. If some v < a does not belong to S, downward closure and c ∈ S imply a finite upper convergence boundary b = sup S ≤ v. Meromorphic uniqueness identifies G and L as punctured germs throughout Re z < b. Since b < a, nonnegative order at b provides an analytic representative, whose real restriction agrees with the real exponential integral on an interval immediately below b. The boundary principle of §2.2.35 excludes this situation. The second assertion follows from analyticity of the convergent exponential transform and meromorphic uniqueness.

In particular, the germ formulation does not require the totalized value of a meromorphic expression at a removable singularity to equal its analytic representative. These general results supply the mechanism for excluding poles strictly inside the forced half-plane of convergence. Identification of the specific modified energy remainder with a positive exponential integral, and the quantitative pole comparison on the boundary itself, remain separate obligations.

**Formal references and status.** Verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationResearch.lean](../OscillationResearch.lean): `energyLandau_eventuallyEq_on_left`, `energyLandau_convergent_below_of_regular`, and `energyLandau_order_nonneg_below`. Not a separately selected Comparator statement.

#### 2.2.37. The positive measure associated with a one-sided remainder bound

Let R_E denote the centered averaged energy remainder. Fix a real exponent α, a nonnegative coefficient c, and a sign e with |e| = 1. Suppose that for some T ≥ 1,

    e R_E(t) + c t^α ≥ 0 for every t ≥ T.

The square-root bound of §2.2.25 gives a nonnegative constant d such that

    W(t) = e R_E(t) + c t^α + d ≥ 0 for every t > 1.

In particular, one may take d = K√T, where K = 8D/12 + 2/3 + C is the square-root bound coefficient of §2.2.30. The finite-cell remainder and this modified weight are measurable.

Define the positive measure μ on the real line by the density W(t)/t relative to Lebesgue measure restricted to t > 1 (formally using the nonnegative extended-real density). The variable log t is nonnegative μ-almost everywhere. For every complex w its exponential transform satisfies the identity

    ∫ exp(w log t) dμ(t) = ∫₁^∞ W(t) t^(w−1) dt.

The complex exponential integrand is integrable with respect to μ if and only if the weighted Mellin integrand on the right is integrable with respect to restricted Lebesgue measure. Thus the bridge controls genuine convergence as well as equality of totalized integrals.

The constant correction avoids a separate finite-interval continuation. The explicit continuation of the modified transform, its initial convergence domain, the application of Landau's principle, and the quantitative comparison at a boundary pole remain to be established.

**Formal references and status.** Verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationResearch.lean](../OscillationResearch.lean): `averagedEnergyRemainder_measurable`, `energyLandau_exists_global_shift`, `energyLandauWeight`, `energyLandauMeasure`, `energyLandauWeight_measurable`, `energyLandauMeasure_log_nonneg`, `energyLandau_density_smul_exp`, `energyLandau_complexMGF_eq_integral`, and `energyLandau_complexExp_integrable_iff`. Not a separately selected Comparator statement.

#### 2.2.38. Explicit continuation of the positive exponential transform

Retain the sign e, coefficients c and d, real exponent α, nonnegative modified weight W, and positive measure μ of §2.2.37. Let M_E denote the centered meromorphic Mellin continuation of the averaged energy remainder. Define

    G(w) = e M_E(−w) + c/(−w−α) + d/(−w).

For Re w < −1 and Re w + α < 0, the weighted Mellin integral is genuinely integrable. The power correction and the constant correction have respective integrals c/(−w−α) and d/(−w). Consequently the exponential transform of log t with respect to μ agrees with G(w) throughout this initial domain. In particular every real exponent u satisfying u < −1 and u + α < 0 belongs to the exponential integrability set.

The function G is meromorphic throughout Re w < 0. Reflection w ↦ −w preserves the meromorphic order of M_E: the order of the reflected remainder at w equals the order of M_E at −w. These statements provide the initial convergence, identity and continuation required for the general Landau results of §2.2.36. The regularity of the modified continuation on the appropriate real interval and the quantitative bound at its boundary still need to be combined with those results.

**Formal references and status.** Verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationResearch.lean](../OscillationResearch.lean): `energyLandau_power_mellin`, `energyLandau_constant_mellin`, `energyLandauContinuation`, `energyLandauWeight_mellin`, `energyLandau_initial`, `energyLandau_initial_real`, `energyLandauContinuation_meromorphicAt`, and `energyLandau_reflected_order`. Not a separately selected Comparator statement.

#### 2.2.39. Direct Landau convergence and exclusion of interior poles

Retain the positive measure μ and the modified continuation G of §2.2.37–38, with real exponent α > 0, sign e satisfying |e| = 1, nonnegative coefficient c and auxiliary constant d chosen so that the weight W is nonnegative. Let L(w) be the exponential integral ∫ exp(w log t) dμ(t), wherever it is genuinely integrable.

For each real u < −α the two rational corrections in G are analytic at u. The reflected centered Mellin continuation has nonnegative meromorphic order there by §2.2.33, since −u > 0; multiplication by the nonzero sign e does not change that order. Their sum therefore has nonnegative order. The initial convergence and equality of §2.2.38 supply a point of agreement strictly to the left of −α. The general Landau theorem of §2.2.36 yields genuine convergence for every real u < −α and agreement of G and L as punctured germs throughout Re w < −α.

At each analytic point of G in this half-plane, equality of the germs gives equality of the actual function values by continuity. Since μ is positive and |exp(w log t)| = exp((Re w) log t), the triangle inequality for the integral gives

    |G(w)| = |L(w)| ≤ L(Re w),

where |·| is complex modulus. This pointwise statement is used only at analytic points, so it does not identify a totalized value at a removable singularity with its analytic representative.

At a nonreal point w with Re w < 0, both rational corrections are analytic. Any genuine pole of the reflected centered transform M_E(−w) therefore retains its negative order in G, because e ≠ 0 and adding a regular germ cannot cancel the principal part. Consequently an eventual bound e R_E(t) + c t^α ≥ 0 excludes all nonreal poles of M_E at z with Re z > α: the corresponding w = −z would be strictly inside the forced half-plane, where the genuine transform is analytic.

**Formal references and status.** Verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). In namespace `TruncatedSieveFlux` in [OscillationZetaBridge.lean](../OscillationZetaBridge.lean): `energyLandauContinuation_real_order_nonneg`, `energyLandau_convergence_and_agreement`, `energyLandau_pointwise_of_analytic`, `energyLandau_norm_le_real_mgf`, `energyLandauContinuation_order_of_nonreal_pole`, and `energyLandau_no_interior_pole`. Not a separately selected Comparator statement.

#### 2.2.40. Quantitative comparison at a nonreal boundary pole

Fix α > 0 and a nonreal complex point p with Re p = −α such that F(w) = M_E(−w) has a pole at p. The order of F at p is a negative integer m. The meromorphic function (w−p)F(w) has order m+1 ≤ 0. If that order is zero, the product tends to a nonzero complex value along the punctured neighborhood; if negative, its modulus tends to infinity. In either case there is a real k > 0, depending only on F and p, with

    k ≤ |(w−p) F(w)|

throughout some punctured neighborhood of p. No simplicity assumption is needed.

Suppose an eventual one-sided bound as in §2.2.37 holds for some e and c, with |e| = 1 and c ≥ 0. Construct d and the positive measure as before. Set q = −α, regarded as a real point of the complex plane, and write

    D(w) = c/(−w−α) + d/(−w),
    G(w) = e F(w) + D(w).

Approach the two boundary points horizontally from the left: for real r > 0, put w₁ = p−r and w₂ = q−r. They have the same real part and lie in Re w < −α. Meromorphicity ensures analyticity of G at these points for all sufficiently small r > 0. By §2.2.39, |G(w₁)| ≤ |G(w₂)|, because both values agree with the genuinely convergent positive-measure transform and its real-axis value is nonnegative.

The lower bound at p gives k ≤ r |F(w₁)|. The two triangle inequalities, |e| = 1, and −w₂−α = r give

    k ≤ r |F(w₁)|
      ≤ r (|G(w₁)| + |D(w₁)|)
      ≤ c + r (|F(w₂)| + |d/(−w₂)| + |D(w₁)|).

As r decreases to zero, F(w₂) has a finite limit by real-axis regularity at q (§2.2.33 and reflection), d/(−w₂) has a finite limit because α > 0, and D(w₁) has a finite limit because p is nonreal. Hence the right side tends to c, proving k ≤ c.

The lower bound k was obtained before choosing e, c, the cutoff T, or the shift d. In particular neither sign can satisfy an eventual bound with coefficient c = k/2. This closes the critical-boundary case, including higher-order poles, using only the already verified Mellin and positive-measure machinery.

**Formal reference and status.** `TruncatedSieveFlux.energyLandau_boundary_coefficient_lower` in [OscillationZetaBridge.lean](../OscillationZetaBridge.lean), verified by compilation and module kernel replay; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). Not a separately selected Comparator statement.

#### 2.2.41. Unconditional oscillation of the energy and variance

Apply §2.2.33 to choose one nonreal pole z of M_E with 1/4 ≤ Re z < 1/2 and Im z > 0. Put α = 1/4. If Re z > α, §2.2.39 rules out any eventual one-sided bound e R_E(t) + c t^α ≥ 0, in particular with c = 1. If Re z = α, use p = −z in §2.2.40 and choose c = k/2 > 0. The coefficient in either case works for both e = −1 and e = +1.

Negating the excluded eventual bounds gives, for every real threshold X₀ ≥ 1, real witnesses X₊ ≥ X₀ and X₋ ≥ X₀ satisfying

    R_E(X₊) ≥ c · X₊^(1/4),
    R_E(X₋) ≤ −c · X₋^(1/4).

The bounded-correction transfer of §2.2.3 then proves the two-sided quarter-power oscillation of R_V with a common positive coefficient (one may halve the energy coefficient). By §2.2.2 this is exactly the integral statement in §2.1 with the original canonical complete-period variance V and its established leading coefficient C:

    R_V(X) = (1/X) · ∫₀ˣ V(⌊t⌋) dt − C · X/2.

In particular, no uniform bound |R_V(X)| ≤ K · X^β for all sufficiently large real X can hold with finite K ≥ 0 and β < 1/4: dividing the positive excursions by X^(1/4) would give a bound tending to zero. This last observation is the direct mathematical interpretation of the proved oscillation statement, not an additional separately formalized declaration. The theorem supplies no matching upper bound, no frequency of excursions, no explicit numerical lower bound on c, and no implication of the Riemann hypothesis. Neither that hypothesis nor simplicity or numerical certification of any zeta zero is assumed.

**Formal references and status.** In namespace `TruncatedSieveFlux` in [OscillationZetaBridge.lean](../OscillationZetaBridge.lean): `energy_quarterPower_oscillation`, `variance_quarterPower_oscillation`, and `variance_quarterPower_oscillation_integral`. Compilation and module kernel replay passed. The transitive dependencies of the energy and exact integral variance statements contain only the three permitted foundational axioms; see [§4.3](building-and-verification.md#43-palomar-and-independent-statement-verification). This establishes the designated M006 mathematical target at the Lean verification level. Independent Comparator selection, scientific consolidation, registry submission, and human specialist assessment remain separate and have not been completed.

**Selected candidate scientific description (pending consolidation).** The complete-period variance of periodic Möbius rounding errors has an unconditional two-sided oscillation on the quarter-power scale after averaging over the cutoff. The same coefficient C ≥ 1/384 that gives the positive linear variance law with square-root remainder also centers the averaged remainder R(X) = (1/X) ∫₀ˣ V(⌊t⌋) dt − C X/2, where V is the complete-period variance and V(0) = 0. There is a common c > 0 such that beyond every real threshold X₀ ≥ 1 there are X₊ and X₋ with R(X₊) ≥ c X₊^(1/4) and R(X₋) ≤ −c X₋^(1/4). The proof uses a Möbius-weighted GCD-energy Dirichlet series, unconditional nonreal poles of its centered Mellin continuation, a positive-measure Landau argument and a quantitative boundary comparison valid for arbitrary pole multiplicity. The bounded harmonic correction transfers the energy excursions to variance. No Riemann hypothesis, zero simplicity, or numerical zero certification is assumed. The result rules out a uniform averaged remainder with exponent below 1/4 but does not prove a matching upper bound or a converse to the Riemann hypothesis. Mathematical originality and independent specialist review remain open assessments.

The independently selected statement in [OscillationChallenge.lean](../palomar/theorem-02/OscillationChallenge.lean) explicitly includes the previously established full-period variance bound, using the same leading coefficient C as the integral remainder. This prevents a statement with an arbitrary centering constant from satisfying the intended target. The scientific description above matches the candidate metadata; it is retained here until consolidation is explicitly authorized.
