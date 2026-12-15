# General covariance inversion and ideal arithmetic spectrometry

[Principal theorem (§1.1.4)](../README.md#114-an-ideal-arithmetic-spectrometer-for-the-riemann-zeta-function) · [Supporting mathematics (§1.2.11)](main-result-details.md#1211-general-covariance-inversion-and-ideal-arithmetic-spectrometry) · [Verification](building-and-verification.md#ideal-arithmetic-spectrometer-verification) · [Table of contents](../README.md#table-of-contents)

This is the detailed scientific account of the fourth principal result. All eight selected statements are explained below, in their mathematical dependency order. The account also preserves the established intermediate results on auxiliary prime products and conditional polynomial precision. Those additional results are supporting mathematics, not additional independently compared statements. Unresolved research questions are listed in [Chapter 5](research-roadmap.md#5-research-roadmap-and-open-questions).

## 1. The inverse problem

The earlier fixed-reference theorem in [§1.1.3](../README.md#113-an-exact-arithmetic-spectrograph-for-the-nontrivial-zeros-of-the-riemann-zeta-function) recovers a rescaled reciprocal-zeta series from covariances with cutoff two. The present question is whether that spectrum depends on the specially chosen reference and, more fundamentally, whether a quadratic variance measurement can determine the signs of an unknown arithmetic signal. An identity involving the zeta function alone is not sufficient to answer either question.

Let a be a function from the nonnegative integers to the reals. Only its values at positive integers enter the signal. For nonnegative integers B and m put

    Eₐ(B,m) = Σ a(d) · (m mod d)/d,       1 ≤ d ≤ B.

Here B is the cutoff, d a positive integer denominator, m the argument of the signal, and m mod d the nonnegative remainder. At B=0 the sum is zero. A complete period for cutoff B is any positive integer T divisible by every integer from 1 to B. Define the mean

    Ēₐ(B,T) = (1/T) · Σ Eₐ(B,m),       0 ≤ m < T.

For two cutoffs B and R take T divisible by the denominators through max(B,R), the larger of B and R. Their covariance is

    Qₐ(B,R) = (1/T) · Σ [Eₐ(B,m) − Ēₐ(B,T)]
                            · [Eₐ(R,m) − Ēₐ(R,T)],       0 ≤ m < T.

The diagonal Vₐ(B)=Qₐ(B,B) is the mean squared centered signal. These are averages over m at fixed cutoffs, not averages across cutoffs. The factorial of max(B,R) is a possible period, but it is unnecessary to enumerate a factorial number of summands to predict a variance. All quantities here are dimensionless.

For positive integers i,j let gcd(i,j) denote their greatest common divisor. The covariance of the two unsigned fractional parts of m/i and m/j is

    K(i,j) = [gcd(i,j)² − 1]/(12ij).

This identity is established in the variance development; see [§1.2.2](main-result-details.md#122-proof-of-the-variance-asymptotic). Expanding the centered signals gives the rectangular identity

    Qₐ(B,R) = Σ Σ a(i)a(j)K(i,j),       1 ≤ i ≤ B, 1 ≤ j ≤ R.

Each term is independent of T. Thus the covariance and the diagonal are independent of the chosen complete common period, including the empty-cutoff cases. The matrix is symmetric, and its diagonal entries are quadratic forms in the signed coefficients. The exact finite kernel is the foundation of both inverse constructions.

Let μ be the Möbius function: μ(1)=1, μ(n)=0 when a prime square divides n, and μ(n)=(-1) raised to the number of distinct prime divisors otherwise. In the following covariance sections Q denotes Q_μ. We return to genuinely unknown a in Section 5.

**Formal references.** All substantive declarations named in this document are in [GeneralSpectrographResearch.lean](../GeneralSpectrographResearch.lean), namespace `TruncatedSieveFlux`. The basic rectangular formulas are `empiricalGeneralCovariance_eq_pairwise_sum`, `empiricalGeneralCovariance_eq_covariance_sum`, `empiricalGeneralCovariance_eq_gcd_sum`, `generalCovariance_eq_gcd_sum`, `generalCovariance_eq_common_period`, `empiricalGeneralCovariance_diagonal` and `generalCovariance_two`. For general coefficients see `signedErrorMean_eq_sum`, `signedCentered_eq_sum`, `signedEmpiricalCovariance_eq_pairwise_sum`, `signedEmpiricalCovariance_eq_covariance_sum`, `signedEmpiricalCovariance_eq_gcd_sum`, `signedCovariance_eq_gcd_sum`, `signedCovariance_eq_common_period`, `signedVariance_eq_empirical_second_moment` and `signedVariance_eq_kernel_sum`.

## 2. Universal covariance inversion (selected statement 1)

### 2.1. Extracting a single coefficient

Fix a reference cutoff R≥2. For each positive integer n, put

    ΔQ(n,R) = Q(n,R) − Q(n−1,R),
    W(n,R) = Σ μ(d) · [gcd(n,d)² − 1]/d,       1 ≤ d ≤ R.

Adding one row to the rectangular covariance sum proves

    12n · ΔQ(n,R) = μ(n) W(n,R).

By the same bilinear expansion, if the moving signal has coefficients b while the reference still uses μ, the right side is b(n)W(n,R). This is an elementary consequence of the covariance kernel; the selected covariance theorem itself concerns the Möbius signal. At an even index n=2k, where k≥1 is an integer, the objective is to recover −μ(2k) by division by W(2k,R). The difficulty is that W is a signed sum; a nonzero individual summand is not sufficient to ensure that it survives cancellation.

### 2.2. Why every reference works

**Theorem.** For all integers k≥1 and R≥2, W(2k,R) is nonzero. No restriction on the common prime divisors of k and R, or of k and the integers through R, is required.

For 2≤R≤5, the only nonzero contributions beyond the term d=1 arise from the primes 2, 3 and 5 that are present. They are nonpositive, and d=2 contributes −3/2 because n is even. For 6≤R≤9 the terms at d=2,3,6 together give 5/3 if 3 divides n and −1 otherwise. Terms at 4,8,9 vanish by square divisibility. Each present contribution from 5 or 7 is zero or respectively −24/5 or −48/7. None of the possible sums is zero.

For R≥10 select a prime q satisfying

    2q ≤ R < 4q,

with q≥5 and either q≥7 or R<3q. For R from 10 to 13 take q=5; from 14 to 19 take q=7. For R≥20 use Bertrand's postulate with the integer part of R/4. The resulting prime has q≥7. The only positive multiples of q in the reference range are q, 2q and, when R≥3q, 3q.

The remaining terms can be written as A/C for integers A and C, with C positive and not divisible by q: choose a common denominator from the product of those denominators, which are all prime to q. Multiplying the full weight by 6q gives a rational term 6qA/C plus an integer I from the isolated multiples of q. Explicitly, with h the integer part of R/q,

    I = −6[gcd(n,q)²−1] + 3[gcd(n,2q)²−1]
        + 2[gcd(n,3q)²−1] if h=3, with the last term omitted if h=2.

The signs are from μ(q)=−1, μ(2q)=μ(3q)=1. Reducing I modulo q gives the following residues (ordinary integer representatives of classes modulo q):

| Divisibility of the even integer n | h=2 | h=3 |
| --- | ---: | ---: |
| q divides n | 3 | 1 |
| q does not divide n, but 3 divides n | 9 | 25 |
| Neither q nor 3 divides n | 9 | 9 |

For example, when q does not divide n, gcd(n,q)=1 and gcd(n,2q)=2. The latter term contributes 9; the last term contributes 16 precisely when present and 3 divides n. When q divides n, all three squared greatest common divisors vanish modulo q. The entry 25 cannot occur for q=5 because the choice of q then ensures h=2. All residues are nonzero. If W were zero, multiplying the scaled identity by C would give CI=−6qA. This would force q to divide I because it does not divide C, contradicting the table. The proof uses integer arithmetic and Bertrand's postulate, rather than a numerical test on possible references.

### 2.3. Exact recovery and a reference-only lower bound

Let L(R) be the least common multiple of the positive integers through R. Multiplying the weight by L(R) clears every denominator, since its numerator at d is the integer μ(d)[gcd(2k,d)²−1]. The product is a nonzero integer, so

    |W(2k,R)| ≥ 1/L(R).

The measured quantity

    c(k) = −24k · ΔQ(2k,R)/W(2k,R)

therefore equals −μ(2k), independently of the choice of R. At R=2, W(2k,2)=−3/2, giving c(k)=16kΔQ(2k,2), the earlier fixed-reference rule. R=1 is excluded for a genuine reason: the fractional part of division by 1 is zero. The nonvanishing assertion is for even steps, not all steps: at an odd step n coprime to all denominators through R, the weight is zero.

The first selected statement, `universal_covariance_inversion`, combines period independence, the increment identity, universal nonvanishing, exact decoding and the lower bound. Its formal ingredients include `generalCovariance_increment_weight`, `generalReferenceWeight_two`, `generalReferenceWeight_succ_le`, `generalReferenceWeight_le_small`, `generalReferenceWeight_ne_zero_small`, `generalReferenceWeight_middle_formula`, `generalReferenceWeight_ne_zero_middle`, `generalReferenceWeight_exists_isolating_prime`, `generalReferenceWeight_isolating_multiples`, `generalReferenceWeight_eq_integer_numerators`, `generalReferenceWeight_prime_free_denominator`, `generalReferenceWeight_prime_filter`, `generalReferenceWeight_scaled_split`, `generalReferenceIsolatedNumerator_ne_zero_zmod`, `generalReferenceWeight_ne_zero_of_isolated_residue`, `generalReferenceWeight_ne_zero`, `generalReferenceWeight_clear_denominators`, `generalReferenceWeight_abs_lower_bound`, `generalReferenceWeight_abs_lower_bound_lcm` and `generalSpectrographCoefficient_eq_fixed_all`.

## 3. Exact integer recovery from noisy covariances (selected statement 2)

Let N≥1 be an integer. For each integer k from 1 to N choose a reference R_k≥2 independently. Suppose the real measurements u_k and v_k approximate Q(2k,R_k) and Q(2k−1,R_k), respectively. The exact reference weight is regarded as known. Define the real estimate

    t_k = −24k · (u_k−v_k)/W(2k,R_k).

If each measurement error has absolute value strictly smaller than |W(2k,R_k)|/(96k), the triangle inequality gives

    |t_k − c(k)| < (24k/|W(2k,R_k)|) · 2|W(2k,R_k)|/(96k) = 1/2.

As distinct integers have distance at least one, −μ(2k) is the unique integer at distance less than 1/2 from t_k. In particular the following smaller error tolerance depends only on the chosen indices and is sufficient:

    |u_k − Q(2k,R_k)| < 1/[96kL(R_k)],
    |v_k − Q(2k−1,R_k)| < 1/[96kL(R_k)].

These bounds hold simultaneously for every k≤N. The rounding criterion is an exact equivalence for any proposed integer: its distance from the estimate is less than 1/2 if and only if it is the target integer. The strict inequalities avoid ties. No statistical independence of measurement errors is assumed. The reference-dependent bound can become small as the reference grows; it is not asserted optimal or efficient.

**Formal references.** Selected statement `finite_noisy_covariance_recovery`; supporting declarations `generalMeasuredCoefficient_error_lt_half`, `generalMeasuredCoefficient_unique_integer`, `generalMeasuredCoefficient_exact_integer`, `generalMeasuredCoefficient_exact_integer_lcm`, `generalMeasuredCoefficient_lcm_integer_iff`, together with the denominator and positivity lemmas in Section 2.

## 4. From arbitrary references to the exact spectrum (selected statement 3)

### 4.1. Varying references

For a complex variable z write Re z for its real part. Define k^(−2z)=exp(−2z log k) for positive integer k, with the natural real logarithm. The Dirichlet series of c(k) converges absolutely for Re z>1/2 because |c(k)|≤1. Since −μ(2k)=μ(k) for odd k and zero for even k, the classical reciprocal-zeta series with the prime 2 removed gives

    H₂(z) = Σ c(k) k^(−2z)
          = 1/[(1−2^(−2z)) ζ(2z)],       Re z>1/2.

The sum is over all positive integers k. Here ζ is the Riemann zeta function, given by Σ n^(−s) for complex s with Re s>1 and meromorphically continued to the plane. The reciprocal identity is classical. What is proved in the inverse theorem is that the series formed from actual covariance observations has these coefficients even when each reference is chosen independently.

### 4.2. A single measured calibration instead of arithmetic weights

For fixed R≥2 let P_R be the product of the primes at most R. If gcd(k,P_R)=1, every positive d≤R is coprime to k. Hence gcd(2k,d)=gcd(2,d) and W(2k,R)=W(2,R). At cutoff one the signal vanishes, so Q(1,R)=0. The increment identity at n=2 yields 24Q(2,R)=−W(2,R). By universal nonvanishing Q(2,R)≠0.

Define b_R(k) to be kΔQ(2k,R)/Q(2,R) when gcd(k,P_R)=1 and zero otherwise. For the coprime indices k, which are necessarily odd, the increment formula yields b_R(k)=μ(k). Thus

    H_R(z) = Σ b_R(k) k^(−2z) = 1/[F_R(z)ζ(2z)],       Re z>1/2,
    F_R(z) = ∏ (1−p^(−2z)),       primes p≤R.

This uses a single exact calibration, instead of evaluating a separate arithmetic weight at each k. It deliberately omits indices sharing primes with P_R, whereas universal inversion in Section 2 retains every index. The Euler factor F_R is a finite entire product. For Re z>0 the modulus of p^(−2z) is p^(−2 Re z)<1, so F_R cannot vanish there.

### 4.3. Exact zeros, poles and their orders

The zeta function has a simple pole of residue one at s=1. Let Z_R be the entire function obtained by removing the singularity in

    Z_R(z) = (2z−1) F_R(z) ζ(2z).

At z=1/2 its value is F_R(1/2)=∏(1−1/p), a positive number. Define the meromorphic continuation of H_R by the quotient (2z−1)/Z_R(z); away from the pole of ζ this is the reciprocal formula, interpreted meromorphically at the poles of H_R.

A nontrivial zeta zero is a point ρ with ζ(ρ)=0 and 0<Re ρ<1. Its multiplicity is the positive integer r such that locally ζ(s)=(s−ρ)^r times an analytic factor nonzero at ρ. A pole of order r means that multiplication by (z−z₀)^r removes the singularity and gives a nonzero analytic value at z₀. The change s=2z is invertible and linear, so it preserves the local order at z=ρ/2. Neither F_R nor 2z−1 vanishes at those points. Consequently, in Re z>0 the zeros of Z_R are exactly the points ρ/2, with their original multiplicities, and the poles of the continuation of H_R have precisely those same orders. There is no extra zero of Z_R or pole of H_R at z=1/2: Z_R is nonzero there and H_R has a regular zero. The classical nonvanishing of ζ on Re s≥1 away from its pole rules out additional zeros in the right half-plane. No assumption on the real parts of nontrivial zeros beyond their defining strip is needed.

This is a multiplicity-sensitive equality of spectra, not just a set inclusion. It does not assert the same equality for an unscaled covariance column.

**Formal references.** Selected statement `calibrated_exact_spectral_correspondence`; supporting declarations `generalReferenceWeight_eq_calibration`, `generalCovariance_calibration_ne_zero`, `generalCalibratedCoefficient_eq_moebius`, `generalReferencePrimeProduct_primeFactors`, `generalVariableReferenceDirichletSeries_hasSum`, `generalCalibratedDirichletSeries_hasSum`, `generalCalibratedEulerFactor_ne_zero`, `generalCalibratedZeroFunction_analyticAt`, `generalCalibratedZeroFunction_half`, `generalCalibratedZeroFunction_half_ne_zero`, `generalCalibratedZeroFunction_eq_zero_iff`, `generalCalibratedZeroFunction_order`, `generalCalibratedZeroFunction_zero_order_iff`, `generalCalibratedContinuation_meromorphicAt`, `generalCalibratedContinuation_eq_reciprocal`, `generalCalibratedContinuation_eq_dirichletSeries`, `generalCalibratedContinuation_analyticAt_half`, `generalCalibratedContinuation_pole_order_iff` and the combined `general_arithmetic_spectrograph`.

## 5. The first observable cutoff on the diagonal (selected statement 4)

### 5.1. Admissible unknown signs

Consider now the class of real coefficient functions a satisfying:

- a(1)=1 and a(2)=−1;
- a(uv)=a(u)a(v) whenever the positive integers u,v are coprime;
- a(p) is either +1 or −1 at each prime p;
- a(n)=0 when n is not squarefree, that is, when a prime square divides n.

A squarefree positive integer is a product of distinct primes. Therefore a(n) is the product of its prime signs if it is squarefree, including the empty product at one. All positive coefficients are in {−1,0,+1}, and in particular are integers. Each odd-prime sign can be assigned independently. Möbius is one admissible model, not an input to the inverse algorithm. Fixing a(2) is part of the hypothesis; this theorem does not claim injectivity on unrestricted real coefficient sequences.

### 5.2. The general diagonal increment

For positive integer n set ΔVₐ(n)=Vₐ(n)−Vₐ(n−1). Adding a row and a column to the symmetric quadratic form gives

    12n² ΔVₐ(n) = (n²−1)a(n)²
                   + 2n a(n) Σ a(d)[gcd(n,d)²−1]/d,       1≤d<n.

The diagonal term is known from squarefreeness, even if the sign is not known. Cross terms are zero when the denominators are coprime. This arithmetic structure explains why signs may be invisible initially.

Let p be an odd prime. Suppose two models agree on all prime signs below p. For B<2p, every prime q≥p present in the sum is isolated: no other positive denominator at most B is a multiple of q. Its off-diagonal terms vanish, and its diagonal square is one in either model. Every composite positive denominator below 2p has all prime factors below p, or is nonsquarefree with coefficient zero. Thus both models give the same variance for every B<2p. In particular the baseline Vₐ(2p−1) depends only on earlier signs. This argument establishes impossibility of earlier sign discrimination, not just correctness of a later sufficient observation.

### 5.3. The first nonzero response

Define the odd reciprocal response

    Mₐ(p) = Σ a(j)/j,       positive odd j<p.

At n=2p, the only earlier denominators with a potentially nonzero cross term are p itself and even integers 2j with j<p. Among the latter, those with even j are nonsquarefree and have coefficient zero. For odd j, a(2j)=−a(j) and gcd(2p,2j)=2. The row sum is therefore

    Σ a(d)[gcd(2p,d)²−1]/d = a(p)(p²−1)/p − (3/2)Mₐ(p).

Insert this into the general increment, using a(2p)=−a(p) and a(p)²=1. Simplification gives the exact equation

    16p² ΔVₐ(2p) = 1 + 2p a(p) Mₐ(p).

Equivalently the next observed value is

    Vₐ(2p) = Vₐ(2p−1) + 1/(16p²) + a(p)Mₐ(p)/(8p).

The response is always nonzero. For p=3 the only index in the odd sum is j=1, giving Mₐ(3)=1. For p≥5, Bertrand's postulate supplies an odd prime q strictly between p/2 and p. Only j=q has a denominator divisible by q in the odd sum. Write the other summands as A/C with integers A,C, C positive and prime to q. If Mₐ(p) were zero, then a(q)C+qA=0, forcing q to divide the nonzero integer a(q)C, an impossibility. This proof works for every admissible assignment of signs.

The two predictions for Vₐ(2p) are separated by |Mₐ(p)|/(4p), which is strictly positive. In particular, models agreeing below p have the same variance at 2p if and only if their signs at p agree. Since either sign is admissible and later signs may be filled arbitrarily, 2p is precisely the first cutoff at which p can be observed.

**Example.** At p=3, the variance at cutoff five is independent of a(3). At cutoff six, 144·ΔVₐ(6)=1+6a(3) is either −5 or 7. The two variances differ by 1/12, and the strict half-gap is 1/24.

**Formal references.** Selected statement `diagonal_first_observable_cutoff`; `DiagonalSignModel`, `DiagonalSignModel.coefficient_values`, `DiagonalSignModel.coefficient_integer`, `signedVarianceKernel_symm`, `signedVariance_succ_sub`, `signedVariance_increment`, `signedVariance_prime_invisible`, `diagonalOddResponse_ne_zero_of_prime`, `diagonalOddResponse_ne_zero`, `signedVariance_prime_row`, `signedVariance_prime_increment`, `signedVariance_prime_increment_eq`, `DiagonalSignModel.agree_below`, `DiagonalSignModel.agree_composite_below_twice`, `signedVariance_eq_of_earlier_prime_signs` and `diagonalOddResponse_eq_of_earlier_prime_signs`.

## 6. Sparse identification with exact or perturbed observations (selected statements 5 and 6)

### 6.1. Exact identification

Let N be a positive integer. The data are just the values Vₐ(2p) indexed by the odd primes p≤N, not the entire variance sequence through 2N. If two admissible models give identical data, start with the known sign at two. In increasing order of the odd primes, their earlier signs agree by induction. Section 5 then forces agreement at the next prime. All positive coefficients n≤N are determined by these prime signs and squarefreeness.

This establishes that the map from the unknown finite sign prefix to the observed vector is injective. For N≥2 it uses one scalar per odd prime, namely π(N)−1 observations, where π(N) is the number of primes not exceeding N. No assertion is made that this number is minimal among arbitrary encodings or arbitrary measurement schemes. The first-cutoff result is a separate optimality statement about when a given sign first affects the diagonal.

### 6.2. Identification in the presence of errors

For an odd prime p define the half-gap δₐ(p)=|Mₐ(p)|/(8p). It is positive and depends only on coefficients at smaller integers. If an observation x(p) satisfies

    |x(p)−Vₐ(2p)| < δₐ(p),

then the correct sign is the unique nearest prediction once earlier signs have been identified. To see the uniqueness, let A be the baseline Vₐ(2p−1)+1/(16p²), and let C=Mₐ(p)/(8p). The two possible values A+C and A−C are at distance 2|C|. If an observation lies strictly within |C| of one, the triangle inequality places it strictly farther from the other. The same argument applies when C is negative. The baseline and response are identical for two models agreeing on earlier prime signs.

Consequently, if two admissible models a,b are compatible with the same observations x in the sense that

    |x(p)−Vₐ(2p)| < δₐ(p),
    |x(p)−V_b(2p)| < δ_b(p)

for every odd prime p≤N, induction forces a(n)=b(n) for every positive integer n≤N. This is a deterministic guarantee; the errors need not be random or independent. In contrast with Section 3, the diagonal precision bound depends on earlier signs. The proof does not give a model-independent polynomial bound for arbitrary N using only this sparse data set.

**Formal references.** Selected statements `diagonal_sparse_exact_identifiability` and `diagonal_sparse_noisy_identifiability`; `diagonal_sign_response_unique`, `signedVariance_prime_observation_unique`, `signedVariance_prime_two_models_unique`, `signedVariance_sparse_exact_identifiability` and `signedVariance_sparse_noisy_identifiability`.

## 7. The explicit rational inverse (selected statement 7)

Identification establishes uniqueness of an unknown sign prefix, but an inverse defined merely by choosing a compatible model would not specify how to compute the answer. The rational decoder instead realizes the preceding inductive proof by a deterministic finite procedure.

A sign assignment s is a function on the positive primes taking values ±1 and with s(2)=−1. Its completion f_s at n is zero if n is not squarefree and otherwise the product of s(q) over all prime divisors q of n. A temporary assignment always defines an admissible model. No true signs at unprocessed primes are required.

For rational observations x(p), initialize s(2)=−1 and all other signs to +1. For each integer p from 3 through N, leave the assignment unchanged if p is not prime. At a prime p compute

    A_p = V_(f_s)(2p−1) + 1/(16p²),
    C_p = M_(f_s)(p)/(8p).

The subscript f_s indicates the temporary completed model, not the unknown target. Evaluate the variance by the finite double sum in Section 1 with rational coefficients, and evaluate M by its finite odd reciprocal sum. Compare the rational distances |x(p)−(A_p+C_p)| and |x(p)−(A_p−C_p)|. Assign +1 if the first is at most the second and −1 otherwise. This also specifies a tie rule for incompatible data.

After finishing the recursion through N, define D(x,N,n)=f_s(n). This is executable rational arithmetic with natural-number prime and squarefree tests and finite products and sums. For clarity, the following pseudocode describes the mathematical definitions, not an optimized implementation:

    signs := initial assignment with sign(2) = −1
    for each odd prime p ≤ N, in increasing order:
        f := squarefree multiplicative completion of signs
        base := quadratic variance of f at 2p−1 + 1/(16p²)
        response := odd reciprocal sum of f below p, divided by 8p
        if |x(p)−(base+response)| ≤ |x(p)−(base−response)|:
            signs(p) := +1
        else:
            signs(p) := −1
    return squarefree multiplicative completion of signs at n

**Correctness theorem.** For every rational observation sequence x, admissible real model a and cutoff N, if the strict half-gap conditions of Section 6 hold at every odd prime p≤N, then D(x,N,n)=a(n) for all 1≤n≤N.

The proof is induction through the integer cutoff. Every temporary completion remains admissible. At a prime p the inductive hypothesis gives agreement on all earlier primes. The first-cutoff theorem makes the baseline independent of the unprocessed signs, and the response depends only on the earlier coefficients. The nearest comparison therefore recovers a(p) exactly. The final finite product gives all the target coefficients. Since the choices are discrete, an error in the original measurement does not become an error in an already correctly decoded sign.

The formal development also defines an existential inverse by a compatible-model constraint, proves its agreement with the explicit real-valued recursion on compatible inputs, and proves that casting the rational realization to the reals gives the same recursion and output. In particular the rational kernel computes the actual variance, rather than redefining what was measured. The selected Challenge expresses the hypotheses using complete-period averages and the algorithm using the kernel; proving their connection is essential. The rational implementation does not call the Möbius function to choose an odd-prime sign and does not use a zeta evaluation. The proof does not supply a bit-complexity bound, an optimized runtime or numerical tests of zeta zero localization.

**Formal references.** Selected statement `rational_diagonal_decoder_correct`. The admissibility and inverse lemmas are `DiagonalCompatible`, `diagonalDecode_eq_of_compatible`, `diagonalSignCompletion_prime`, `diagonalSignCompletion_model`, `diagonalNearestSign_values`, `diagonalNearestSign_correct`, `diagonalGreedySigns_two`, `diagonalGreedySigns_values`, `diagonalGreedyCompletion_model`, `diagonalPredictSign_correct`, `diagonalGreedySigns_correct`, `diagonalGreedyDecode_correct` and `diagonalGreedyDecode_eq_decode`. The executable definitions are `rationalDiagonalCompletion`, `rationalDiagonalVariance`, `rationalDiagonalOddResponse`, `rationalDiagonalNearestSign`, `rationalDiagonalPredictSign`, `rationalDiagonalGreedyStep`, `rationalDiagonalGreedySigns` and `rationalDiagonalDecode`; their real-cast compatibility lemmas and `rationalDiagonalDecode_correct` connect the implementations.

## 8. The ideal arithmetic spectrometer (selected statement 8)

### 8.1. One theorem from observations to a meromorphic function

The final statement uses the very same rational decoder D of Section 7. It contains three linked assertions.

First, there exists a rational observation sequence compatible with the Möbius model for every finite cutoff N. Indeed every coefficient μ(n) is an integer and the exact quadratic variance is a finite sum of rational numbers. The exact observations V_μ(2p) are therefore rational, and their errors are zero, strictly smaller than the positive half-gaps. This establishes existence of an admissible input, not a vacuous implication.

Second, for every admissible unknown-sign model a, every rational input x and cutoff N, the same finite decoder recovers every coefficient n≤N when x meets the compatibility conditions. This is independent of the Möbius specialization.

Third, fix any infinite rational sequence x that is compatible with μ at every cutoff. For each positive integer n, define the recovered coefficient by D(x,n,n), using only the observations required through prime cutoff n. The correctness theorem gives D(x,n,n)=μ(n) for every positive integer n. Hence the Dirichlet series of the actual decoder output satisfies

    H(z) = Σ D(x,n,n) n^(−2z) = 1/ζ(2z),       Re z>1/2.

The sum is over all positive n and is absolutely convergent in that half-plane. This time no finite Euler factors are removed, because the diagonal inverse recovers the full Möbius sequence, including its values on even integers.

Let Z denote the entire extension of (2z−1)ζ(2z), with Z(1/2)=1. The quotient (2z−1)/Z(z) is a global meromorphic continuation of H. In the half-plane Re z>0, the zeros of Z are exactly ρ/2 for all nontrivial zeta zeros ρ, with identical orders of vanishing. For every integer r>0 and every point z with Re z>0, H has a pole of order r at z if and only if 2z is a nontrivial zeta zero of multiplicity r. At z=1/2 the continuation of H has a regular zero, not a spurious pole. The normalization removes the pole of ζ, not a nontrivial zero.

The statement joins the finite recovery guarantee to the analytic continuation through the decoded coefficients. In particular it does not merely define an analytic function already containing ζ and assert its spectrum. The analytic function is shown to have the convergent Dirichlet series of the output of the data-driven inverse. The proof uses classical reciprocal-zeta and local-order results only after recovering the coefficients. Meromorphic uniqueness ensures that this continuation is determined by the series on its open convergence half-plane.

### 8.2. What ideal means

The input class, the admissible errors, the output and the spectral domain are explicit. There is no loss of coefficient information on the admissible positive finite ranges. For Möbius inputs, there is no loss of nontrivial zero multiplicity or introduction of spurious poles in Re z>0. These statements require neither the Riemann hypothesis nor supplied odd-prime signs.

An infinite compatible observation sequence determines the entire spectrum in this mathematical sense. A finite sequence determines a finite coefficient prefix, not an infinite list of zeta zeros. Analytic continuation alone does not provide a certified numerical zero count from a truncated Dirichlet polynomial. In addition, the spectrum of the unprocessed variance increments is a different object, in which zeros may cancel. A complete-period measurement may be costly, and the reconstruction theorem is not a complexity result. These are limitations of the established scope, not exceptions to the exact spectral theorem.

**Formal references.** Selected statement `ideal_zeta_spectrometer` in the [independent Solution](../palomar/theorem-04/GeneralSpectrographSolution.lean) (namespace `TruncatedSieveFluxGeneralSpectrographComparator`). Its substantive ingredients include `moebiusReal_diagonalSignModel`, `diagonalCompatible_exact`, `diagonalDecodedSequence_eq_moebius`, `diagonalDecodedSequence_hasSum`, `ideal_zeta_spectrometer` in the substantive namespace, `diagonalGreedySequence_eq_decoded`, `rationalDiagonalDecodedSequence_hasSum` and the analytic continuation/order theorems of Section 4 with the empty Euler product. The independently selected statement explicitly proves existence of rational compatible observations and connects its meromorphic function to the executable decoder's series.

The diagonal data-to-spectrum dependency chain is:

    complete-period observations
        → exact covariance kernel
        → nonzero diagonal response and prime-sign visibility
        → finite identification and rational reconstruction
        → full Möbius coefficient sequence for compatible inputs
        → absolutely convergent reciprocal-zeta Dirichlet series
        → meromorphic continuation and exact local orders.

### 8.3. Equivalence of the two decoded spectra

The covariance route gives the varying-reference series H₂ from Section 4.1, while the diagonal route gives H from Section 8.1. In their common convergence half-plane Re z>1/2,

    H(z) = (1−2^(−2z)) H₂(z).

More generally H(z)=F_R(z)H_R(z) for the fixed-reference calibrated construction of Section 4.2. These equalities extend as identities of meromorphic functions. The multiplying factors are nonzero in Re z>0, so they preserve the exact local pole orders. Both routes therefore have the same complete nontrivial zero spectrum, although the functions and measurements are different. Universal covariance inversion also determines the entire positive Möbius sequence: from c(k)=−μ(2k), one has μ(n)=c(n) for odd n and μ(n)=−c(n/2) for even n. The diagonal inverse is distinguished by its admissible unknown-sign class and lack of an off-diagonal reference. Neither route requires observations from the other. The combined scientific outcome is a synthesis of selected statements 1–8, not an additional independently selected theorem; statement 8 is specifically the diagonal data-to-spectrum assertion.

## 9. Supporting result: trading a larger cutoff for polynomial precision

The following additional mathematical results passed full Lean compilation and kernel replay. They are not among the eight selected statements and should not be attributed to the independent comparison of those statements.

### 9.1. A response at a product of primes

For the admissible sign model a define

    Sₐ(t) = Σ a(j)/j,       positive integers j<t.

Let ℓ,p be primes with ℓ<p<2ℓ. Put Mₐ(ℓ,p)=Sₐ(p)−a(ℓ)/ℓ. Since p<2ℓ, the only positive multiple of ℓ below p is ℓ itself. In the row at cutoff ℓp, separate the earlier denominators divisible by ℓ from those divisible by p; a denominator divisible by both is at least ℓp and is absent. Multiples with a repeated prime have zero coefficient; every other contributing multiple is a prime times a coprime smaller integer. This gives the exact row identity

    Σ a(d)[gcd(ℓp,d)²−1]/d,       1≤d<ℓp,
      = a(ℓ)(ℓ²−1)Mₐ(ℓ,p)/ℓ + a(p)(p²−1)Sₐ(ℓ)/p.

Use the general increment identity and a(ℓp)=a(ℓ)a(p) to obtain

    12ℓ²p² ΔVₐ(ℓp)
      = ℓ²p²−1
        + 2p(ℓ²−1)a(p)Mₐ(ℓ,p)
        + 2ℓ(p²−1)a(ℓ)Sₐ(ℓ).

All quantities in the increment except the target sign a(p) depend only on earlier prime signs. In contrast with the observation at 2p, it is the difference of two observations at ℓp and ℓp−1 that is used here. If two models a,b agree below p, their increment difference is exactly

    ΔVₐ(ℓp)−ΔV_b(ℓp)
      = [(ℓ²−1)/(6ℓ²p)] · [a(p)−b(p)] · Mₐ(ℓ,p).

### 9.2. Selecting a separated pair

Suppose u,v are primes with p/2<u<v<p and

    1/u−1/v > 1/(5p).

Their reciprocal responses obey

    1/u−1/v ≤ |Mₐ(u,p)| + |Mₐ(v,p)|.

Indeed the response difference equals a(v)/v−a(u)/u; for either choice of the two signs its absolute value is at least 1/u−1/v. At least one of the two responses therefore has magnitude strictly greater than 1/(10p). For that auxiliary prime ℓ, distinct signs at p imply an increment separation

    |ΔVₐ(ℓp)−ΔV_b(ℓp)|
      = (1−1/ℓ²)|Mₐ(ℓ,p)|/(3p)
      > 1/(40p²).

The last step uses ℓ≥2. Suppose N≥p and each model's values at every nonnegative cutoff B≤N² are within ε=1/(160N²) of a common observation y(B), with strict inequalities. Both ℓp and ℓp−1 lie within that range. The difference between the two predicted increments must be strictly smaller than 4ε=1/(40N²), by adding the four measurement-error magnitudes. This contradicts the preceding lower bound if the signs differ. Thus the sign at p is uniquely determined under the pair assumption.

### 9.3. The finite initial range and the remaining distribution premise

For odd primes p≤11 the response satisfies |Mₐ(p)|≥1/5 uniformly in the sign model. The formal bound follows by subtracting the reciprocals of 3,5,7,9 from the term at one, even without using the vanishing at nine. Squarefreeness in fact makes the term at nine zero. The half-gap at 2p is therefore at least 1/(40p), larger than the required uniform tolerance for p≤N.

For the other primes below 53 the following pairs have been verified in Lean:

| p | u | v |
| ---: | ---: | ---: |
| 13 | 7 | 11 |
| 17, 19 | 11 | 13 |
| 23 | 13 | 17 |
| 29, 31 | 17 | 23 |
| 37 | 19 | 23 |
| 41, 43 | 23 | 29 |
| 47 | 29 | 37 |

Consequently the verified conditional theorem states: for any positive integer N, assume that for every prime p with 53≤p≤N there exist primes u,v satisfying p/2<u<v<p and the strict reciprocal-gap inequality above. If two admissible models are each within 1/(160N²) of the common observations y(B) for every B≤N², then they agree at all positive n≤N. Strong induction uses the known sign at two, the small-prime estimate, the finite pair table and finally the conditional pair result. For N<53 the premise is vacuous, so the verified corollary is unconditional on that finite range.

A classical route for the remaining premise uses [Nagura's theorem](https://doi.org/10.3792/pja/1195570997), which supplies a prime in (x,6x/5) for x≥25. Taking x=p/2 and x=4p/5 would give primes in (p/2,3p/5) and (4p/5,24p/25) for p≥53. These intervals give p(1/u−1/v)>5/12>1/5. The use of this prime-distribution result for the entire tail has not been formalized in the present development. We therefore retain the premise explicitly in the established Lean theorem and do not claim a formally verified unconditional polynomial tolerance for arbitrary N. The executable rational decoder in Section 7 uses the sparse half-gap rule, not this enlarged-cutoff procedure.

**Formal references.** `diagonalReciprocalSum`, `diagonalAuxResponse`, `diagonalAuxResponse_pair_separation`, `diagonalAuxResponse_exists_large`, `signedVariance_prime_product_row`, `signedVariance_prime_product_increment`, `diagonalReciprocalSum_eq_of_earlier_prime_signs`, `diagonalAuxResponse_eq_of_earlier_prime_signs`, `signedVariance_prime_product_difference`, `signedVariance_prime_product_gap`, `signedVariance_auxiliary_pair_noisy_unique`, `diagonalOddResponse_small_lower_bound`, `SeparatedAuxiliaryPrimes`, `separatedAuxiliaryPrimes_small`, `diagonal_small_prime_tolerance`, `signedVariance_uniform_polynomial_identifiability_conditional` and `signedVariance_uniform_polynomial_identifiability_small`.

## 10. Scientific context, evidence and remaining questions

The unsigned modular covariance calculation and the classical Möbius Dirichlet series are antecedents, not original identities claimed here. Related work on periodic sawtooth functions includes Durand and Jaffard's [Multivariate Davenport series](https://arxiv.org/abs/1205.2343) and Aistleitner, Berkes and Seip's [GCD sums and systems of dilated functions](https://arxiv.org/abs/1210.0741). Those references motivate the study of arithmetic correlations but are not cited as proofs of the inverse theorem. For classical analytic identities see [DLMF §27.4](https://dlmf.nist.gov/27.4) and [§25.15](https://dlmf.nist.gov/25.15). The elementary covariance antecedent is Robert Israel's [A sum of fractional parts](https://math.stackexchange.com/questions/140499/a-sum-of-fractional-parts).

The advance over the period-two theorem is threefold. Universal noncancellation makes every reference admissible at every even step; the diagonal theorem identifies a complete unknown sign prefix and the exact first observable cutoff; the executable decoder establishes a constructive link between actual finite measurements and a Dirichlet series with all nontrivial zeta zero multiplicities. In particular the analytic conclusion alone would be classical, but the observation-to-coefficient inverse is a separate arithmetic result. This is the reason for selecting the eight statements together rather than submitting only the reciprocal-zeta formula. An independent literature and specialist assessment is still needed to determine originality, significance and priority.

The [Challenge](../palomar/theorem-04/GeneralSpectrographChallenge.lean) imports only Mathlib; its eight selected declarations are, in their original order, `universal_covariance_inversion`, `finite_noisy_covariance_recovery`, `calibrated_exact_spectral_correspondence`, `diagonal_first_observable_cutoff`, `diagonal_sparse_exact_identifiability`, `diagonal_sparse_noisy_identifiability`, `rational_diagonal_decoder_correct` and `ideal_zeta_spectrometer`. The matching [Solution](../palomar/theorem-04/GeneralSpectrographSolution.lean) supplies the proofs. Independent Lean, NanoDa and con-ron verification accepted the eight-statement selection, using only the three permitted foundational axioms. The [technical record](building-and-verification.md#ideal-arithmetic-spectrometer-verification) identifies the exact revisions. The conditional polynomial result was separately checked by the full Lean build and replay. The fourth principal result was registered in Palomar on December 15, 2026 as [PALOMAR-2026-12-15-000034 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000034&version=1). Independent human specialist review remains pending.

The repository also retains the [arithmetic experiment source](../experiments/check_m008.py). The development account recorded finite checks of actual period averages through cutoff 12, 65,280 even-step weights for references through 256, all 256 assignments of the eight odd-prime signs through 23, and 80 prime-product identities. These are arithmetic checks, not numerical evidence about zeta zeros; no new run of the experiment is claimed by this consolidation.

The deferred objectives are a fully formalized unconditional polynomial precision guarantee (and its executable enlarged-cutoff decoder), certified zero counts from finitely many observations, and a quantitative comparison with cancellation in the raw diagonal variance spectrum. See [Chapter 5](research-roadmap.md#5-research-roadmap-and-open-questions) for their hypotheses and the preserved exploratory arguments. The established theorem is not contingent on their completion.

[↑ Back to the principal theorem](../README.md#114-an-ideal-arithmetic-spectrometer-for-the-riemann-zeta-function)
