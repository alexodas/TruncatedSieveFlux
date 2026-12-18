# Prime reduced states, purity and multipartite nonseparability

[↑ Back to the principal result](../README.md#115-correlation-quantum-coherence-and-multipartite-entanglement-in-truncated-möbius-systems)

This account gives the supporting results for the [Möbius-Based Entanglement and Non-Separability Theorem](../README.md#the-möbius-based-entanglement-and-non-separability-theorem). The cutoff state is derived in the [physical register account](mobius-quantum-register.md); for the arithmetic estimates controlling the growing matrices see the [correlation account](mobius-correlation-details.md). The complementary group is always the full complement of the selected prime, except when an arbitrary group bipartition is explicitly introduced. The local period vectors are orthonormal, and no completeness in the full coordinate space is assumed.

## 1. Physical prime bipartitions and reduced density matrices

The `coordinateBipartition` and `primeBipartitionEquiv` split the actual CRT coordinate register into the chosen prime register and its complement. The `partialTraceKetOuter` is the coordinate partial trace of the rank-one operator |u⟩⟨v|, summing over the full complementary physical coordinate basis. Its trace is ⟨v|u⟩; conjugate transposition exchanges u and v, and the reduced pure-state matrix is positive semidefinite by a rectangular Gram factorization. The `cutoffPrimeReducedState` is thereby independently defined from the actual physical cutoff state; the trace, self-adjointness and positive semidefiniteness results establish the density-matrix properties.

The `partialTraceKetOuter_productRegisterKet` derives the product of the complementary inner products multiplying the local rank-one operator. The established orthogonality of period vectors then yields `partialTraceKetOuter_globalProductKet`: the contribution survives exactly when the two period tuples agree on every complementary prime, leaving the appropriate local outer product. By the verified cutoff state expansion and sesquilinearity of the coordinate partial trace, `cutoffPrimeReducedState_expansion` obtains the exact finite double sum over retained labels with the product of their physical cutoff amplitudes. The rank-one product trace identity supplies an algebraic input for purity. The reduction has not assumed any arithmetic reduced-state distribution.

## 2. Exact arithmetic entries of the prime reduced state

The complementary period of a retained sector is the product over all primes except the selected subsystem prime p. The `sectorComplementPeriod_eq_iff` derives equality of these products exactly when the complementary period exponents agree, using their prime factorizations. The product is coprime to p, and `sectorPeriod_eq_prime_mul_iff` identifies the unique decomposition of the period as a selected-prime power times a complementary coprime period.

The `cutoffPrimeReducedEntry` is the sesquilinear matrix element of the already verified physical reduced matrix between the normalized local sector vectors indexed by i and l. Their orthogonality turns the physical density expansion into a double sum with equal complementary periods and prescribed local exponents. The `cutoffPrimeReducedEntry_inner` collapses the inner sum by uniqueness of the column period with that complement; the selected-label equivalence identifies it if it fits within B. The larger exponent controls the joint cutoff. A finite bijection between eligible retained labels and coprime complementary integers, followed by multiplicativity of the totient amplitudes, yields the exact formula

ϱ_{p,B}(i,l) = √(φ(p^i)φ(p^l)) · S_p(⌊B/p^max(i,l)⌋)/D(B).

This is a matrix entry of the coordinate partial trace, not a prescribed arithmetic matrix. The physical density matrix remains supported in the orthonormal family of local sector vectors.

## 3. Physical purity and arithmetic shells of the prime reduced state

The `ketFamilyReconstruction` is linear in the physical operator and fixes every outer product of vectors from an orthonormal family without requiring completeness. Applying it to the verified finite sector expansion gives `cutoffPrimeReducedState_reconstruction`: the actual reduced physical matrix equals the sum of local period outer products weighted by its independently derived matrix entries. This identifies the support exactly as needed for trace computations, with zero contribution from orthogonal directions. The rank-one trace identity then yields the `cutoffPrimeReducedState_purity_sum`, using the actual trace of the square and not a newly assigned arithmetic measure. The real-purity and linear-entropy definitions are Tr(ϱ²) (real part) and 1 − Tr(ϱ²), respectively.

Writing R_{p,B}(j) = S_p(⌊B/p^j⌋)/D(B) and e = v_p(L_B), multiplicativity and the square-root factors in the verified entry formula give the exact double sum Tr(ϱ²) = Σ_{i,l=0}^e φ(p^i)φ(p^l) R_{p,B}(max(i,l))². The finite `sum_max_weighted_range` groups it by shells of constant maximum index. The local totient cumulative identity Σ_{i=0}^j φ(p^i) = p^j gives the one-dimensional `cutoffPrimePurity_shell`: Tr(ϱ²) = Σ_{j=0}^e W_p(j) R_{p,B}(j)², with W_p(0)=1 and W_p(j)=p^{2j}−p^{2j−2} for j≥1.

The `primePurityShellWeight_scaled_sum` evaluates the limiting geometric kernel exactly at each finite cutoff r: Σ_{j=0}^r W_p(j)/p^{4j} = 1 + p^{−2} − p^{−2(r+1)}. For prime p this supplies the limiting kernel mass before multiplication by the square of the density ratio. Convergence of physical purity uses the uniform ratio majorant and dominated convergence proved separately below.

## 4. Zero-padded reduced-state entries and their limits

For the entanglement theorem entrywise limit, `physicalPrimeReducedEntry` embeds the real entries of the independently defined reduced physical density into the fixed index set of nonnegative exponent pairs, with zero padding when the prime or an index is absent. The verified finite entry formula is real. The `physicalPrimeReducedEntry_eq` extends the exact formula to all exponent pairs at every cutoff B≥p: if an index is greater than log_p B, the restricted totient ratio vanishes because the quotient by p raised to the larger index is zero. Applying the fixed-divisor limit yields `physicalPrimeReducedEntry_tendsto` for every fixed prime p and fixed exponents i,l:

lim ϱ_{p,B}(i,l) = [p/(p+1)] √(φ(p^i)) √(φ(p^l)) / p^(2 max(i,l)).

The separately verified dominated shell limit in [Dominated convergence of physical prime purity and linear entropy](#5-dominated-convergence-of-physical-prime-purity-and-linear-entropy), rather than entrywise convergence alone, justifies passage to the trace of the square.

## 5. Dominated convergence of physical prime purity and linear entropy

The `physicalPurityShellTerm` is the independently verified physical shell weight times the square of its restricted totient ratio. For a fixed prime p, the physical cutoff exponent is ⌊log_p B⌋. When j exceeds it, pʲ>B, the integer quotient B/pʲ is zero and the shell term vanishes. The `physicalPrimePurity_eq_tsum` therefore identifies the finite trace of the square of the actual reduced state with the infinite series of these zero-extended shell terms for B≥p. The value of the fixed-prime wrapper at smaller cutoffs where p is absent is immaterial to the limit.

Since 0 ≤ W_p(j) ≤ p^{2j}, the verified uniform ratio bound yields the geometric majorant

0 ≤ W_p(j) R_{p,B}(j)² ≤ (4/δ(1))² p^{−2j}

simultaneously for all j and all sufficiently large B. The majorant is summable for every prime p. The already verified fixed-divisor ratio limit gives pointwise convergence to W_p(j)(δ(p)/δ(1))² p^{−4j}. The `physicalPrimePurity_tendsto` applies Mathlib's Tannery theorem (dominated convergence for series) to the zero-extended physical shell sums. The exact limiting kernel mass 1+p^{−2} follows from the verified finite telescoping formula and the vanishing geometric tail. Using δ(p)/δ(1)=p/(p+1), the limit is

lim Tr(ϱ_{p,B}²) = (p²+1)/(p+1)².

The `physicalPrimeLinearEntropy_tendsto` then yields the elected entropy law

lim E(p,B) = 2p/(p+1)².

These are limits of the physical reduced-state purity and entropy, not of prescribed arithmetic distributions.

## 6. Finite prime-bipartition nonseparability and the classical entropy identity

The `cutoffPrimeSeparable` predicate expresses a product factorization of the actual pure physical cutoff ket in the CRT coordinate bipartition consisting of the selected prime and its full complement. The complementary factor is arbitrary, not assumed itself a product. The `cutoffPrimeReducedEntry_minor_zero_of_separable` derives a rank-one reduced matrix, up to a scalar, from the coordinate partial trace, and consequently a zero principal two-by-two minor of its matrix entries in the period-sector vectors.

For B≥3 and any prime p≤B, either B or B−1 is coprime to p, and both are strictly above ⌊B/p⌋. The `restrictedTotientSum_prime_quotient_lt` uses that positive totient contribution to show S_p(⌊B/p⌋)<S_p(B); the smaller sum is already positive because it contains m=1. Hence R₁=S_p(⌊B/p⌋)/D(B) and R₀=S_p(B)/D(B) obey 0<R₁<R₀. In the first two local sector vectors (exponents zero and one) the verified reduced entries give the principal minor

ϱ₀₀ϱ₁₁−ϱ₀₁ϱ₁₀ = φ(p) R₁ (R₀−R₁) > 0.

The `cutoffPrime_nonseparable` contradicts the zero minor required by factorization, establishing nonseparability across every selected prime and its whole complement at every cutoff B≥3. This is a pure-state bipartite result, not a witness against arbitrary mixed separable states or a claim about all individual pairs of primes.

The `classicalCorrelationCoefficient_prime` specializes the verified classical coefficient to R(p)=−1/(√p(p+1)), using μ(p)=−1. The `primeLinearEntropy_eq_classical` identifies 2p/(p+1)² = 2p²R(p)², and `physicalPrimeLinearEntropy_tendsto_classical` combines this identity with the verified physical entropy convergence of [Dominated convergence of physical prime purity and linear entropy](#5-dominated-convergence-of-physical-prime-purity-and-linear-entropy).

## 7. Nonseparability across arbitrary nontrivial prime bipartitions

Let S be any nonempty proper subset of the prime indices of the actual register of dimension L_B. The `groupCoordinateEquiv` and `groupBipartitionEquiv` split its CRT coordinates into S and its complement. The `cutoffGroupSeparable` predicate expresses factorization into two arbitrary group kets in these physical coordinates, with no internal product assumption about either group.

The `cutoffSectorOverlap_eq` evaluates the overlap of the actual normalized coherent cutoff state with any product-sector ket: for a period d it is √(φ(d)/D(B)) if d ≤ B and zero otherwise. Here D(B) is the sum of φ(d) for 1 ≤ d ≤ B. In a factorized physical state, the `cutoffSectorOverlap_factor` splits this overlap into the product of two independently summed group overlaps. Therefore the `cutoffSectorOverlap_rectangle` requires all two-by-two rectangle determinants of sector amplitudes across S and its complement to vanish.

For B ≥ 3, choose a prime p from S and a prime q from its complement. Let a=p raised to the power log_p B (integer floor logarithm) and b=q raised to the power log_q B. The `cutoff_maxPrimePower_bounds` establishes a ≤ B < a² and b ≤ B < b²: the next power exceeds B, and each maximal power is at least its prime. Thus ab>B. The `topSectorLabel_period` identifies the periods of the four physical product labels with maximal exponents only at the specified indices as 1, b, a and ab. Their coefficient rectangle has a zero corner at ab and nonzero off-diagonal entries at a and b. Its determinant is −√(φ(a)φ(b))/D(B), which is nonzero. The `cutoffGroup_nonseparable` contradicts the rectangle identity, extending the prior single-prime result to every nontrivial bipartition. This is nonseparability of the elected pure state, not a claim about all individual pairs of primes or arbitrary mixed states.

**Evidence and preservation.** These supporting results are recorded in the [verification chapter](building-and-verification.md#arithmeticquantum-correspondence-independent-comparison-candidate). The [complete earlier research record](https://github.com/alexodas/TruncatedSieveFlux/blob/3a29eb28d371ddaa263fcf55c8293b006eea8e96/docs/work-in-progress.md) preserves the motivation, original derivations and exploratory alternatives at their original evidence levels. The three selected results passed strict independent Comparator verification; supporting declarations outside the selected statements retain their individual Lean evidence.

[↑ Back to the table of contents](../README.md#table-of-contents)
