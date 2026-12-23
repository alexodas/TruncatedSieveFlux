# Multiscale Möbius correlation: arithmetic estimates and quantitative comparison

[↑ Back to the principal result](../README.md#115-correlation-quantum-coherence-and-multipartite-entanglement-in-truncated-möbius-systems)

This account supplies the finite counting and covariance estimates, common density, Pearson positivity and rate constants, and the comparison with the physical expectations. Read the [principal statement](../README.md#the-multiscale-möbius-correlation-identity) for the notation and the [physical register account](mobius-quantum-register.md) for the independent quantum construction. The squarefree count A_q(X), totient sum S_q(X), density δ(q), divisor count τ(q) and rate r(B,H) are defined below. All acquired mathematical results cited here passed Lean kernel replay.

## 1. A common density without infinite Euler products

**Derivation with verified integer-cutoff core (see [Common-density estimate](#4-common-density-estimate) through [Relative density](#5-relative-density) and [General mesoscopic corollaries and absolute normalization](#12-general-mesoscopic-corollaries-and-absolute-normalization)).** For a positive integer q, let A_q(x) count positive squarefree integers at most the real number x ≥ 0 that are coprime to q. The existing declaration `coprimeSquarefreeCount_sub_density_le` in [VarianceResearch.lean](../VarianceResearch.lean), specialized to the two coprimality parameters 1 and q, supplies A_q(x) = δ(q)x + O_q(√x) for x ≥ 1 (extend from integer x by taking the floor), where at this stage δ(q) is the existing formal constant `squarefreeDensity q`. The declaration `squarefreeDensity_one_ge_quarter` supplies δ(1) ≥ 1/4.

For a prime p not dividing q, squarefree integers counted by A_q(x) either avoid p or are uniquely p times a squarefree integer coprime to pq. Hence, exactly,

A_q(x) = A_{pq}(x) + A_{pq}(x/p).

Divide by x and let x tend to infinity. This gives δ(pq) = pδ(q)/(p+1). The coprimality condition is unchanged by replacing q with the product of its distinct prime divisors. Iterating the prime recurrence gives

δ(q)/δ(1) = ∏_{p|q} p/(p+1).

The normalization δ(1) cancels from the Pearson correlation and from every normalized quantum expectation and purity limit in the three elected statements. Neither the absolute evaluation δ(1) = 6/π² nor an infinite Euler product is needed to prove those statements. The absolute evaluation is now independently verified in [General mesoscopic corollaries and absolute normalization](#12-general-mesoscopic-corollaries-and-absolute-normalization).

To identify the coefficient of the restricted totient sum S_q(x), write c_q = φ(q)/q. Inclusion-exclusion over the divisors of q gives the count of integers coprime to q up to y as c_q y + O_q(1), and their sum as c_q y²/2 + O_q(y) for y ≥ 1. Expanding the squarefree indicator as Σ_{d²|m} μ(d) therefore gives, by absolute convergence and the O(x^(−1/2)) tail of Σ 1/d²,

A_q(x) = c_q x Σ_{gcd(d,q)=1} μ(d)/d² + O_q(√x),

where d runs over positive integers. Uniqueness of the limiting coefficient identifies this convergent series times c_q with the existing δ(q); no second density constant is required.

The divisor formula φ(m) = m Σ_{d|m} μ(d)/d gives the exact identity

S_q(x) = Σ_{d≤x, gcd(d,q)=1} μ(d) Σ_{k≤x/d, gcd(k,q)=1} k.

Apply the same coprimality sum estimate to the inner sum. The accumulated error is O_q(x Σ_{d≤x} 1/d) = O_q(x log(2x)); extending the absolutely convergent main-term series to infinity costs O_q(x). Thus

S_q(x) = δ(q)x²/2 + O_q(x log(2x)), x ≥ 1.

This is the common-density lemma. The formal development proves the integer-cutoff estimates. Taking floors extends them to real arguments.

## 2. Direct transfer of the existing density coefficient to the totient sum

**Derivation with verified finite integer-cutoff core.** A shorter proof of the common-density lemma in [A common density without infinite Euler products](#1-a-common-density-without-infinite-euler-products) uses precisely the finite density coefficient and the tail bound already formalized in [VarianceResearch.lean](../VarianceResearch.lean). It avoids a second convergent series and the uniqueness comparison of asymptotic coefficients.

For positive integers q,X, expand the totient formula and the coprimality indicator over divisors. With ℓ=lcm(d,e) and t=⌊X/ℓ⌋, the exact finite identity is

S_q(X) = Σ_{1≤d≤X} Σ_{e|q} μ(d)μ(e) · (ℓ/d) · t(t+1)/2.

Indeed, the totient summand for m divisible by d is μ(d)m/d, the indicator of gcd(m,q)=1 is Σ_{e|gcd(m,q)}μ(e), and the admissible m for fixed d,e are exactly ℓ,2ℓ,…,tℓ. For y=X/ℓ and t=⌊y⌋, the elementary inequality |t(t+1)−y²|≤2y holds also when y<1. Hence the inner summand without the Möbius factors differs from X²/(2dℓ) by at most X/d. Summing absolute errors costs at most X·τ(q) Σ_{d≤X}1/d, where τ(q) is the number of positive divisors of q.

If μ(e)≠0, e is squarefree; therefore gcd(d²,e)=gcd(d,e), so lcm(d²,e)=d·lcm(d,e) for positive d. When μ(e)=0 both weighted expressions vanish. Thus the main coefficient is exactly

Σ_{1≤d≤X} Σ_{e|q} μ(d)μ(e)/lcm(d²,e) = squarefreeDensityPartial X q.

The existing `squarefreeDensity_sub_partial_abs_le` bounds its difference from `squarefreeDensity q` by τ(q)/X. Combining the estimates yields the explicit natural-cutoff inequality

|S_q(X) − δ(q)X²/2| ≤ X τ(q) (1/2 + Σ_{1≤d≤X}1/d), X≥1.

The harmonic sum is at most 1+log X. For real arguments x≥1, replace x by its integer floor and use |x²−⌊x⌋²|≤2x to retain O_q(x log(2x)). This directly reuses the established density coefficient, its tail bound and the same divisor-expansion pattern as `coprimeSquarefreeCount_eq_double_floor`. The finite least common multiple identity for squarefree e, totient divisor expansion, finite sum of multiples and elementary error inequality are verified in the supporting declarations below. The prime recurrence and positive normalization in [A common density without infinite Euler products](#1-a-common-density-without-infinite-euler-products) are still used for the relative density.

## 3. First formal arithmetic foundations

The arithmetic module, [ArithmeticQuantumResearch.lean](../ArithmeticQuantumResearch.lean), uses namespace `TruncatedSieveFlux.ArithmeticQuantum`. It contains proof scripts for the endpoint difference estimate `windowCount_sub_density_le`, the positive normalization `density_one_pos`, the real and integer-quotient triangular errors `triangular_error` and `quotient_triangular_error`, the weighted common-multiple error `weighted_quotient_triangular_error`, and the transferred density tail `quadratic_density_tail_le`. These are supporting lemmas for [An elementary bound on the nonresonant covariance](#6-an-elementary-bound-on-the-nonresonant-covariance) and [Direct transfer of the existing density coefficient to the totient sum](#2-direct-transfer-of-the-existing-density-coefficient-to-the-totient-sum), not the restricted totient theorem or any of the three elected principal statements. See the verification evidence in Chapter 4.

## 4. Common-density estimate

The arithmetic module contains the independently defined restricted totient sum `restrictedTotientSum`, the ordinary Möbius inversion for the totient, the squarefree least-common-multiple coefficient identity, and the finite triangular formula for sums of multiples. The declarations `restrictedTotientSum_eq_double`, `restrictedTotientSum_sub_partial_le` and `restrictedTotientSum_sub_density_le` establish the exact double inclusion-exclusion, the summed finite error, and the density-tail transfer in [Direct transfer of the existing density coefficient to the totient sum](#2-direct-transfer-of-the-existing-density-coefficient-to-the-totient-sum). Their statements use the actual Euler totient and the existing squarefree density; no additional premise identifying the two coefficients is introduced. In particular the explicit harmonic error inequality in [Direct transfer of the existing density coefficient to the totient sum](#2-direct-transfer-of-the-existing-density-coefficient-to-the-totient-sum) is an acquired supporting result.

## 5. Relative density

The proofs use the actual cardinality interpretation of the existing squarefree count, exposed by `coprimeSquarefreeCount_one_eq_card` in [VarianceResearch.lean](../VarianceResearch.lean). They implement the prime split of [A common density without infinite Euler products](#1-a-common-density-without-infinite-euler-products) using multiplication and division by a prime as inverse finite bijections. The declarations `density_prime_recurrence`, `density_mul_prime_of_dvd`, `density_eq_prime_product` and `density_ratio_eq_prime_product` in [ArithmeticQuantumResearch.lean](../ArithmeticQuantumResearch.lean) compare the existing square-root count estimates at cutoffs proportional to k², then use induction on the positive modulus. This avoids any infinite Euler product or evaluation of the absolute density. In particular the finite prime-product formula for δ(q)/δ(1) is an acquired supporting result.

## 6. An elementary bound on the nonresonant covariance

**Derivation; verified finite and limiting results in [Local covariance: first formal reduction](#7-local-covariance-first-formal-reduction) through [General mesoscopic corollaries and absolute normalization](#12-general-mesoscopic-corollaries-and-absolute-normalization).** Use the exact existing `empiricalModularCovariance_gcd_general` in [VarianceResearch.lean](../VarianceResearch.lean). Fix n ≥ 1 and consider a in (B,B+H] and b in (nB,n(B+H)] with b ≠ na. Their greatest common divisor g divides the nonzero integer b−na and hence g ≤ nH. For every such pair,

g² ≤ Σ_{1≤d≤nH, d|a, d|b} d²,

since the term d=g is present. The number of multiples of d in an interval of H consecutive integers is at most H/d+1. Consequently the sum of g² over the nonresonant pairs is at most

Σ_{1≤d≤nH} (H+d)(nH+d) ≤ 2n²(n+1)H³.

This avoids Jordan-totient inversion in the local argument. The subtraction of 1 in the covariance kernel cannot increase its absolute value beyond g²/(12ab); the resonant correction from 1/a² is O_n(B^(−2)) after normalization. Dividing by the denominators and window normalization yields O_n(H²/B²) for the nonresonant contribution. Taking the difference of the two existing squarefree counts at B+H and B supplies the resonant count with error O_n(√B).

The same argument for the diagonal windows gives limiting variance δ(1)/12, positive by the existing density bound. Thus the correlation limit uses only δ(n)/δ(1), with the factor μ(n)/n^(3/2). This recovers R(n) from [principal result](../README.md#115-correlation-quantum-coherence-and-multipartite-entanglement-in-truncated-möbius-systems) and removes any need for an absolute zeta-value calculation in the correlation theorem. The normalized finite covariance, Möbius product identity, quantitative division and limiting correlation have been formalized in [Local covariance: first formal reduction](#7-local-covariance-first-formal-reduction) through [General mesoscopic corollaries and absolute normalization](#12-general-mesoscopic-corollaries-and-absolute-normalization).

## 7. Local covariance: first formal reduction

The scripts in [ArithmeticQuantumResearch.lean](../ArithmeticQuantumResearch.lean) define the local window and the empirical cross moment of its centered modular signal independently of the GCD kernel. The declaration `localCrossMoment_eq_kernel_sum` transfers the existing complete-period kernel to arbitrary pairs of local windows. The declarations `resonant_moebius_product` and `localKernel_resonance` implement the exact sign and kernel identities on b=na. The declarations `nonresonant_gcd_le`, `localWindow_multiples_card`, `localWindow_multiples_card_le` and `abs_signed_localKernel_le` supply the arithmetic bounds for the nonresonant contribution in [An elementary bound on the nonresonant covariance](#6-an-elementary-bound-on-the-nonresonant-covariance). The subsequent verified declarations in [Aggregating the resonance and nonresonance contributions](#8-aggregating-the-resonance-and-nonresonance-contributions) through [General mesoscopic corollaries and absolute normalization](#12-general-mesoscopic-corollaries-and-absolute-normalization) complete the aggregation, cutoff-increment identity, normalization and limiting correlation.

## 8. Aggregating the resonance and nonresonance contributions

The proofs in [ArithmeticQuantumResearch.lean](../ArithmeticQuantumResearch.lean) implement the finite cubic bound of [An elementary bound on the nonresonant covariance](#6-an-elementary-bound-on-the-nonresonant-covariance). The declaration `offResonanceGcdMass_le` bounds the sum of squared GCDs away from b=na by 2n²(n+1)H³, using only the two multiple counts and the existing pointwise GCD bound. The declaration `localCrossMoment_eq_resonance_add_off` splits the actual empirical cross moment exactly; `resonanceMoment_sub_count_le` estimates its resonant correction by H/(12nB²). The combined declaration `localCrossMoment_sub_count_le` therefore bounds the absolute difference from μ(n)·windowCount(B,H,n)/(12n) by [H+2n²(n+1)H³]/(12nB²), for positive B,n and a positive common period. This is the finite unnormalized covariance bound against the exact squarefree window count, before Pearson normalization. These subsequent steps are verified in [Density substitution and normalized covariance](#9-density-substitution-and-normalized-covariance) through [General mesoscopic corollaries and absolute normalization](#12-general-mesoscopic-corollaries-and-absolute-normalization).

## 9. Density substitution and normalized covariance

The proofs establish the exact centered cutoff difference and the full-period fractional-part increment, substitute the established squarefree density into the aggregate estimate, and divide by H√n. The declaration `normalizedLocalCovariance_sub_coefficient_le` compares the actual normalized covariance with μ(n)δ(n)/(12n√n) using the explicit nonnegative error `normalizedLocalError`. The `pearson_error_of_covariance_bounds` is a general finite estimate for two variances near the same positive limit, with positivity included in its conclusion. The subsequent verified application to the two scaled variances and prime-product coefficient is recorded in [Finite classical correlation and rate majorant](#10-finite-classical-correlation-and-rate-majorant) through [General mesoscopic corollaries and absolute normalization](#12-general-mesoscopic-corollaries-and-absolute-normalization).

## 10. Finite classical correlation and rate majorant

The declaration `localCovarianceCoefficient_ratio` identifies the ratio of the covariance coefficients with μ(n)/(√n·∏(p+1)), using the established relative density and the squarefree prime-factor product. The `localCorrelation_sub_coefficient_le` applies the verified Pearson lemma to the two actual scaled window variances, yielding their strict positivity and an explicit error whenever the common variance error is at most half the positive limiting variance. The `normalizedLocalError_le_rate` bounds the normalized covariance error by a fixed modulus-dependent constant times B⁻²+H²/B²+√B/H for 1≤H≤B. The scaled variance errors and limiting rates are verified in [Mesoscopic limit and selected floor window](#11-mesoscopic-limit-and-selected-floor-window) through [General mesoscopic corollaries and absolute normalization](#12-general-mesoscopic-corollaries-and-absolute-normalization).

## 11. Mesoscopic limit and selected floor window

The declarations `localRate_scaled_le` and `localVarianceError_le_rate` bound both variance errors by four times the base rate. The `localCorrelation_sub_coefficient_le_rate` gives a finite modulus-dependent Pearson constant and explicit positivity condition. The `localCorrelation_tendsto_of_rate` establishes convergence whenever the rate tends to zero, with eventually positive windows no larger than B and an actual complete period supplied by a factorial. The `optimalLocalWindow_rate`, `optimalLocalCorrelation_error_le` and `optimalLocalCorrelation_tendsto` specialize to the elected natural floor of B^(5/6), including the explicit B^(-1/3) bound. The general scale-ratio regime and absolute variance evaluation are verified in [General mesoscopic corollaries and absolute normalization](#12-general-mesoscopic-corollaries-and-absolute-normalization).

## 12. General mesoscopic corollaries and absolute normalization

The proofs derive the full two-ratio mesoscopic convergence from the verified rate theorem, establish convergence of both normalized variances, remove the finite small-error premise eventually for the elected floor window, and show that the classical correlation is independent of the complete sampling period. A separate supporting declaration in [VarianceResearch.lean](../VarianceResearch.lean) connects the existing squarefree density series at modulus one to the reciprocal of the zeta value at 2, using Mathlib's L-series identity and evaluation; the resulting absolute normalization is δ(1)=6/π² and the common normalized variance coefficient is 1/(2π²). None of the previously verified relative-density or correlation results depends on this evaluation.

## 13. Consolidated acquired classical statements

**Consolidated classical estimates.** The following finite and limiting results use the actual centered window signal in `TruncatedSieveFlux.ArithmeticQuantum` and the supporting [VarianceResearch.lean](../VarianceResearch.lean).

**Common density and the finite restricted totient estimate.** For positive integer q, let A_q(X) count positive squarefree integers at most integer X coprime to q, let τ(q) be the number of positive divisors of q, and let S_q(X) sum Euler's totient over the positive integers at most X coprime to q. For positive X and B, and integer H≥0, the established density δ(q) satisfies

δ(q) = (6/π²) ∏_{p|q} p/(p+1),

|A_q(X) − Xδ(q)| ≤ 4⌊√X⌋τ(q),

|A_q(B+H) − A_q(B) − Hδ(q)| ≤ 4(⌊√(B+H)⌋+⌊√B⌋)τ(q),

|S_q(X) − δ(q)X²/2| ≤ Xτ(q)(1/2+Σ_{1≤d≤X} 1/d).

The finite estimate for S_q uses exactly the same density, not a new constant. Its exact double sum and the relative density recurrence are in [Direct transfer of the existing density coefficient to the totient sum](#2-direct-transfer-of-the-existing-density-coefficient-to-the-totient-sum), [Common-density estimate](#4-common-density-estimate) and [Relative density](#5-relative-density). Source declarations: `windowCount_sub_density_le`, `density_one_pos`, `restrictedTotientSum_eq_double`, `restrictedTotientSum_sub_partial_le`, `restrictedTotientSum_sub_density_le`, `squarefreeCount_prime_split`, `density_prime_recurrence`, `density_mul_prime_of_dvd`, `density_eq_prime_product`, `density_ratio_eq_prime_product`, and `TruncatedSieveFlux.squarefreeDensity_one_eq_six_div_pi_sq`.

**Finite local covariance.** For positive B,n,T and integer H≥0 let W=(B,B+H]∩ℕ and V=(nB,n(B+H)]∩ℕ. Require every denominator in W and V to divide the positive sampling period T. Write Y_W(m)=Σ_{a∈W} μ(a) f_a(m) and Y_V analogously, with f_a as in [principal result](../README.md#115-correlation-quantum-coherence-and-multipartite-entanglement-in-truncated-möbius-systems). Define Q as the mean of Y_W(m)Y_V(m) over 0≤m<T. Each window signal is exactly a difference of empirically centered cutoff errors; its empirical mean is zero by the centering definition and linearity of the finite sum.

Q = Σ_{a∈W} Σ_{b∈V} μ(a)μ(b)(gcd(a,b)²−1)/(12ab).

The nonresonant squared-GCD mass is at most 2n²(n+1)H³. The resonant contribution differs from μ(n)[A_n(B+H)−A_n(B)]/(12n) by at most H/(12nB²); the absolute off-resonant contribution is at most 2n²(n+1)H³/(12nB²). Consequently

|Q − μ(n)[A_n(B+H)−A_n(B)]/(12n)| ≤ [H+2n²(n+1)H³]/(12nB²).

Declarations include `localCenteredSignal_eq_cutoff_difference`, `localCenteredSignal_eq_explicit_increment`, `localCrossMoment_eq_kernel_sum`, `resonant_moebius_product`, `localKernel_resonance`, `nonresonant_gcd_le`, `localWindow_multiples_card_le`, `windowCount_eq_weight_sum`, `offResonanceGcdMass_le_divisor_sum`, `offResonanceGcdMass_le`, `abs_offResonanceMoment_le`, `localCrossMoment_eq_resonance_add_off`, `resonanceMoment_sub_count_le`, `localCrossMoment_sub_count_le` and `localCrossMoment_period_independent`.

**Normalized covariance and correlation.** Assume additionally 1≤H≤B. Define C(n)=μ(n)δ(n)/(12n√n), s=C(1)=1/(2π²), and r(B,H)=B⁻²+H²/B²+√B/H. The normalized covariance c of Z₁ and Z_n differs from C(n) by at most K_n r(B,H), with K_n=n(n+1)+τ(n)+1. Both normalized variances differ from s by at most 4r(B,H). If 4r(B,H)≤s/2, both are strictly positive and the Pearson correlation satisfies

|ρ(B,H;n) − R(n)| ≤ M_n r(B,H),

R(n)=C(n)/s=μ(n)/(√n·∏_{p|n}(p+1)),

M_n=(2/s)(K_n+4|C(n)|/s).

The bounds are uniform over all positive complete periods. This is a finite second-moment theorem, not a statement of independence, Gaussianity or Brownian convergence. Source declarations: `localCrossMoment_sub_density_le`, `normalizedLocalCovariance_eq_empirical`, `normalizedLocalCovariance_sub_coefficient_le`, `localCovarianceCoefficient_one_eq_inv_pi`, `pearson_error_of_covariance_bounds`, `localCovarianceCoefficient_ratio`, `localCorrelation_sub_coefficient_le`, `normalizedLocalError_le_rate`, `localRate_scaled_le`, `localVarianceError_le_rate`, `localCorrelation_sub_coefficient_le_rate`, and `localCorrelation_period_independent`.

**Limits.** Fix n≥1 and let the positive integer window H=H(B) satisfy H/B→0 and √B/H→0 as B→∞. Then the correlation tends to R(n) and both normalized variances tend to s. The formal variance theorem is expressed using r(B,H)→0, implied by the separate scale ratios. The canonical factorial sampling period in the limit declarations may be exchanged for any complete period by the verified finite independence identity. For H_B=⌊B^(5/6)⌋, the explicit rate satisfies r(B,H_B)≤4B^(−1/3) for B≥1, and eventually

|ρ(B,H_B;n) − R(n)| ≤ 4M_n B^(−1/3).

Source declarations: `localRate_tendsto_of_scale_ratios`, `localCorrelation_tendsto_of_rate`, `localCorrelation_tendsto_mesoscopic`, `localVariances_tendsto_of_rate`, `optimalLocalWindow_bounds`, `optimalLocalWindow_rate`, `optimalLocalRate_tendsto`, `optimalLocalCorrelation_error_le`, `optimalLocalCorrelation_eventually_error_le`, and `optimalLocalCorrelation_tendsto`. These results supply the classical side of each elected comparison.

## 14. Logarithmic totient estimates and uniform inverse-square majorant

The `restrictedTotientSum_sub_density_log_le` applies Mathlib's harmonic bound to the previously verified divisor estimate: for integers X ≥ 1 and q ≥ 1,

|S_q(X) − δ(q)X²/2| ≤ X τ(q) (3/2 + log X).

The `restrictedTotientSum_normalized_tendsto` uses the vanishing normalized logarithmic error to obtain S_q(X)/X² → δ(q)/2. Since δ(1)>0, the `restrictedTotientSum_one_eventually_lower` gives D(B) ≥ δ(1)B²/4 for all sufficiently large B, independently of any subsystem.

For every X and q, the elementary estimate 0 ≤ S_q(X) ≤ X² follows from φ(m) ≤ m. Consequently the `restrictedTotientSum_ratio_eventually_le` provides, simultaneously for every q and every positive integer a, the majorant

0 ≤ S_q(⌊B/a⌋)/D(B) ≤ (4/δ(1))/a².

It applies to all prime powers (including beyond the cutoff) without a cutoff depending on the exponent; this is the uniform input needed for summable domination of the purity shells.

## 15. Quantitative restricted totient ratios at a fixed divisor

For a positive integer a, the `quotient_square_error_le` bounds the difference between the squared integer quotient and the squared real quotient by 2B/a. Combining this floor correction, the verified logarithmic totient estimate and |δ(q)| ≤ 2τ(q) yields the `restrictedTotientSum_quotient_sub_density_log_le`, for 1 ≤ a ≤ B and q ≥ 1:

|S_q(⌊B/a⌋) − δ(q)(B/a)²/2| ≤ B τ(q) (7/2 + log B).

Define c(q,a) = δ(q)/(δ(1)a²). The denominator bound in [Logarithmic totient estimates and uniform inverse-square majorant](#14-logarithmic-totient-estimates-and-uniform-inverse-square-majorant) and the two logarithmic error estimates give the `restrictedTotientSum_ratio_eventually_error_le` for all sufficiently large B at fixed q,a ≥ 1:

|S_q(⌊B/a⌋)/D(B) − c(q,a)| ≤ (4/δ(1))(τ(q)+|c(q,a)|)(7/2 + log B)/B.

The `restrictedTotientSum_ratio_tendsto` therefore identifies the limit of the actual arithmetic ratio as c(q,a), and `restrictedTotientRatioLimit_eq_prime_product` evaluates it as a⁻² times the product of p/(p+1) over prime divisors p of q. The modulus and the cutoff divisor may differ. This is the common quantitative arithmetic input for the physical correlation and coherence (q=a=n), and pointwise purity shells (q=p, a=pʲ). The uniform majorant of [Logarithmic totient estimates and uniform inverse-square majorant](#14-logarithmic-totient-estimates-and-uniform-inverse-square-majorant) is separately needed to pass through the growing purity sum.

## 16. Physical arithmetic bridge and quantitative classical–quantum correlation

The bridge is placed in `ArithmeticQuantumResearch`, importing the independently defined `QuantumRegisterResearch`; the latter retains its original definitions and no dependency on the classical model. The `cutoffTotientWeight_real` identifies the retained spectral dimension D(B) with S₁(B), and `cutoffCorrelation_expectation_ratio` identifies the actual complex physical expectation with the real arithmetic expression μ(n)S_n(⌊B/n⌋)/D(B). The real `physicalCorrelationExpectation` and `physicalCoherenceExpectation` are the real parts of the original physical ket pairings, not newly assigned arithmetic observables. The finite identity between them is inherited from [Exact finite coherence and the correlation–coherence identity](mobius-coherence-details.md#1-exact-finite-coherence-and-the-correlationcoherence-identity). For the entanglement calculation the `cutoffPrimeTotientRatio_eq_restricted` identifies every shell ratio with the independently bounded restricted sum ratio.

Using [Quantitative restricted totient ratios at a fixed divisor](#15-quantitative-restricted-totient-ratios-at-a-fixed-divisor) and the verified classical covariance quotient, the `scaledCorrelationRatioLimit_eq_classical` identifies √n μ(n)c(n,n) with the classical R(n), without a new squarefree-density argument. The `physicalScaledCorrelation_tendsto` and `physicalScaledCoherence_tendsto` give, for fixed n≥1,

√n ⟨O(n,B)⟩ → R(n), and √(nφ(n)) ⟨C(n,B)⟩ → R(n).

The latter is used for n≥2 in the elected coherence theorem. The physical operators and state in these limits are precisely those of [Physical cutoff projector and normalized global state](mobius-quantum-register.md#11-physical-cutoff-projector-and-normalized-global-state) through [Exact finite coherence and the correlation–coherence identity](mobius-coherence-details.md#1-exact-finite-coherence-and-the-correlationcoherence-identity). The `physicalScaledCorrelation_eventually_error_le` gives a logarithmic error bounded by K(n)(7/2+log B)/B, where K(n)=√n |μ(n)| times the ratio-error constant from [Quantitative restricted totient ratios at a fixed divisor](#15-quantitative-restricted-totient-ratios-at-a-fixed-divisor). The `totientLogRate_le_rpow` bounds this rate factor by 6B raised to the power −1/3 for B≥1. Combining the already verified classical estimate with the quantum estimate, the `optimalClassicalQuantumCorrelation_eventually_error_le` yields

|ρ(B,H_B;n) − √n ⟨O(n,B)⟩| ≤ (4 A(n)+6 K(n)) B raised to the power −1/3,

for all sufficiently large B at fixed n≥1, with A(n) the existing `classicalRateConstant` and H_B the elected floor window. This uses a common complete sampling period and the verified period-independence result.

**Evidence and preservation.** These supporting results are recorded in the [verification chapter](building-and-verification.md#arithmeticquantum-correspondence-independent-comparison-candidate). The [complete earlier research record](https://github.com/alexodas/TruncatedSieveFlux/blob/3a29eb28d371ddaa263fcf55c8293b006eea8e96/docs/work-in-progress.md) preserves the motivation, original derivations and exploratory alternatives at their original evidence levels. The three selected results passed strict independent Comparator verification; supporting declarations outside the selected statements retain their individual Lean evidence.

[↑ Back to the table of contents](../README.md#table-of-contents)
