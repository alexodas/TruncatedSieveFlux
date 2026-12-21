## 2. Work in progress

[↑ Back to table of contents](../README.md#table-of-contents)

### 2.1. Current research target

**[M009 — A logarithmic lower bound for entanglement in prime marginals](research-roadmap.md#m009--entanglement-in-prime-marginals).** How much entanglement between observed prime registers survives when all other registers are discarded? The [fifth principal result](../README.md#115-correlation-quantum-coherence-and-multipartite-entanglement-in-truncated-möbius-systems) proves nonfactorization of the full pure state across every nontrivial split. Tracing out registers can destroy entanglement. The present question concerns the resulting mixed state and its distance from a convex set of states.

**State and quantifiers.** Fix a set P of s ≥ 2 distinct primes. Let B ≥ max P be an integer cutoff, Q the product of the primes in P, φ Euler's totient with φ(1) = 1, and D(B) the sum of φ(d) for 1 ≤ d ≤ B. In the [period-sector expansion](mobius-quantum-register.md#12-derived-tensor-expansion-of-the-physical-cutoff-state) the amplitude of d is √(φ(d)/D(B)), with aligned phases. Each local period vector is indexed by the exponent of its prime in d. Let ρ_B be the density matrix after tracing out all primes outside P, acting on the full product of the observed physical registers.

For a nonempty proper subset A of P let PPT(A) be the density matrices whose partial transpose on A in the local physical coordinate bases is positive semidefinite. Write Sep(P) for the convex hull of products of one density matrix per observed register. For a matrix X let ‖X‖₁ be the sum of its singular values, with no factor of one half. Define

> E_B = inf { ‖ρ_B − σ‖₁ : σ ∈ Sep(P) }.

**Theorem for the physical marginal.** For every integer B ≥ max P and every such split, the following inequalities hold with the explicit constant c(P) = 1 / (Q⁴ · (log(Q³))^(s−1)) > 0.

> E_B ≥ inf { ‖ρ_B − σ‖₁ : σ ∈ PPT(A) } ≥ c(P) · (log B)^(s−1) / B.

Here log is natural. The first inequality follows from [Peres's partial-transpose criterion](https://arxiv.org/abs/quant-ph/9604005). The quantitative gain is the factor (log B)^(s−1) obtained by combining disjoint tests, each of order 1/B. The bound tends to zero and leaves the optimal decay rate open. Separate tests for all splits do not by themselves exclude mixtures of states separable across different splits. No priority claim or external submission is implied.

**Status.** The period-coordinate proof [`SieveThreshold.uniform_prime_marginal_bound`](../PrimeMarginal.lean) passed local compilation and kernel replay, and the project lead confirmed the successful repository build. The extension [`SieveThreshold.CRT.physical_prime_marginal_bound`](../PrimeMarginalCRT.lean) proves the stated bound for the actual physical cutoff state. Both local kernel replay and the repository build succeeded, the latter as confirmed by the project lead. The [Palomar candidate](building-and-verification.md#prime-marginal-candidate) makes the comparison sets and constant explicit. Its independent comparison remains pending. M009 remains in Chapter 2 pending a separate consolidation decision.

### 2.2. Intermediate results

The original scalar certificates in [Threshold.lean](../Threshold.lean) passed the repository build and kernel replay. The [matrix proof](../PrimeMarginal.lean) is presented in §§2.2.4–2.2.6. The physical extension is in [§2.2.7](#227-the-physical-crt-marginal) and [§2.2.8](#228-the-distance-bound-on-the-full-physical-space). No independent comparison has been run for this target.

#### 2.2.1. One four-state test

Every retained period d has a unique decomposition d = mu, where m has only prime factors from P and u is coprime to Q. Let H_Q(x) be the sum of φ(u) over positive integers u ≤ x coprime to Q, with empty sum zero. Equal unobserved labels mean equal residues u. Both periods mu and nu must fit the cutoff. Multiplicativity of φ therefore gives the joint marginal formula

> ρ_B(m,n) = √(φ(m)φ(n)) · H_Q(B / max(m,n)) / D(B).

The already verified `cutoffPrimeReducedEntry_exact` and `cutoffGroup_nonseparable` in [QuantumRegisterResearch.lean](../QuantumRegisterResearch.lean) cover [one-prime entries and the pure-state split](mobius-entanglement-details.md). The [joint marginal calculation](#224-a-normalized-joint-marginal) now derives the displayed formula in period coordinates.

Choose primes p < q on opposite sides of the split and a period m supported on P with B/(pq) < m ≤ B/q. The rectangle m, pm, qm, pqm has three admitted periods. The fourth is forbidden, although each of its local levels occurs in the product space. Partial transposition moves the coherence between pm and qm to the pair m and pqm, up to complex conjugation.

For a Hermitian matrix X set u = X(m,m), v = X(pqm,pqm) and w = Re X(pm,qm). Take t = 1/(pq)². The test evaluates

> Lₘ(X) = 2tw − t²u − v.

- **Lean, `pptBlock`.** For real u,v ≥ 0 and real w,t with w² ≤ uv, the test is nonpositive. For PPT states the required inequality follows from the indicated principal minor.
- **Lean, `signalBlock`.** For real t ≥ 0, d ≤ z and tu ≤ d, the signal 2tz − t²u is at least td. In the application v = 0 and z is the real coherence of ρ_B.

For the arithmetic state put dₘ = φ(m)/D(B) and κ(P) = ∏ (1 − 1/ℓ) over ℓ in P. The residue 1 contributes, and φ(pm), φ(qm) ≥ φ(m), so z ≥ dₘ. Also H_Q(B/m) ≤ (pq)², whence tu ≤ dₘ. Since φ(m) ≥ κ(P)m and D(B) ≤ B², each test gives

> Lₘ(ρ_B) ≥ t dₘ ≥ κ(P) / ((pq)³ B).

#### 2.2.2. Disjoint supports and the logarithmic factor

**Written construction.** Suppose B ≥ q². For each ℓ in P other than p choose an integer kℓ from zero through ⌊log B / (4(s−1) log ℓ)⌋ independently. Let R be the product of ℓ^(2kℓ) over these primes. Then R ≤ √B. Put a = ⌊log(B/(qR)) / log p⌋ and m = R pᵃ. This gives a ≥ 0 and m ≤ B/q < pm. Different choices give disjoint four-state supports. Indeed, the q exponents occur in disjoint consecutive pairs starting at even integers, and every exponent outside {p,q} is constant throughout each rectangle.

Let N be the product over ℓ ≠ p in P of 1 + ⌊log B / (4(s−1) log ℓ)⌋. This counts the rectangles and is at least (log B)^(s−1) divided by the product of 4(s−1) log ℓ over those same primes.

**Lean, `sumSignal`.** On a finite index set I, a common t ≥ 0 and common real d give a total signal gap of at least card(I) · td when both preceding scalar tests' hypotheses hold at every index. To use the common-threshold lemma, divide each block's entries for both states by its positive dₘ, take d = 1, then multiply each nonnegative gap by at least κ(P)/(pqB) when restoring scale.

**Operator step on paper.** The observable representing Lₘ has diagonal entries −t² and −1 at m and pqm and symmetric off-diagonal entries t between pm and qm, with all other entries zero. The four eigenvalues on its support are −t², −1, t and −t. Disjointness makes their sum a direct sum of blocks, of operator norm one. By trace-norm duality, every PPT competitor σ satisfies

> ‖ρ_B − σ‖₁ ≥ ∑ₘ Lₘ(ρ_B − σ) ≥ κ(P) N / ((pq)³ B).

There are finitely many splits of fixed P, so one may take the smallest resulting positive constant and the largest cutoff threshold. For example, P = {2,3} gives (1 + ⌊log B / (4 log 3)⌋)/(648 B) for B ≥ 9.

#### 2.2.3. Separate certificates for two local cutoffs

These results concern a further local projection. They are independent of the lower-bound argument. Retain the powers of 2 and 3 up to 2ᵃ and 3ᵇ respectively, with a,b nonnegative integers. Set x = B/(2ᵃ 3ᵇ) and label levels downwards from the maxima by offsets (i,j). After removing positive local weight factors, the proposed partially transposed entry at (i,j),(k,l) is H₆(x min(2ⁱ 3ˡ, 2ᵏ 3ʲ)). The identification with the physical matrix remains open in Lean.

- **Definitions and determinant.** `S` counts totient weight coprime to 6 through an integer bound, `H` applies the natural floor, and `monoS` proves monotonicity. For a real function F, `PT` and `detPT` encode the entry rule and its two-index determinant. For offsets separated by nonnegative integers h,k, `cornerIdentity` gives `minor` = F(y) F(yUV) − F(y min(U,V))², where y = x 2ⁱ 3ʲ, U = 2ʰ and V = 3ᵏ.
- **Arithmetic input.** `IntegerG4 c` assumes |S(n) − cn²| ≤ 4n(3/2 + log n) for every integer n ≥ 1. For 0.15197 ≤ c ≤ 0.15200, `extendG4` yields `Estimate H c`, including |H(z) − cz²| ≤ z(7 + 4 log z) for real z ≥ 1. `densityBounds` checks the interval for c = 3/(2π²). Connecting the integer hypothesis to `restrictedTotientSum_sub_density_log_le` in [ArithmeticQuantumResearch.lean](../ArithmeticQuantumResearch.lean) still requires matching sums and identifying the density.
- **Conditional result.** For 1 ≤ x < 6, `corner` finds r in {1,2,3,4,6} with H(xr) ≤ 0.147(xr)². Under the estimate, `tail` bounds H(z)/z² between 0.1518 and 0.1522 for z ≥ 2¹⁹. With U = 2¹⁹, V = 3¹² and y = xr, `criticalMinor` gives a negative determinant. `criticalBox` locates both indices if a ≥ 21 and b ≥ 13. Under the stated integer hypothesis and coefficient bounds, `critical23` applies this to B ≥ 2⁴² when 2ᵃ and 3ᵇ are the largest respective powers at most √B.
- **Uniform residual weights.** Let C(n) count positive integers through n congruent to 1 or 5 modulo 6. `sixStep` gives C(n+6) = C(n)+2, `countTriple` gives C(3k) = k for natural k, and `uniformNegative` gives C(4)C(288) − C(32)² = −25. These are exact scalar statements. No general separability threshold has been formalized.

#### 2.2.4. A normalized joint marginal

The following results are in [PrimeMarginal.lean](../PrimeMarginal.lean), namespace `SieveThreshold`. Let p < q be any two observed primes on opposite sides, J a finite index type with n = s − 2 elements, and r a list indexed by J of the remaining primes. The hypothesis `DistinctPrimes` requires all s entries to be prime and pairwise distinct. The product Q = pq ∏ᵢ rᵢ is `modulus`. A label x in `Labels` stores an exponent for each prime, with levels 0 through 2B + 1. This zero padding simplifies the rectangle construction. Every power with exponent greater than B already exceeds the cutoff.

**From integers to amplitudes.** The function `period` multiplies the indicated prime powers to give m. For an integer u between 1 and B the amplitude `amplitude` is √(φ(mu)/D(B)) if u is coprime to Q and mu ≤ B, and zero otherwise. The results `period_valuation`, `recover_exponents`, `unique_label` and `label_exists` give a bijection between admitted pairs (x,u) and integers from 1 to B. Summing squared amplitudes therefore gives exactly one by `amplitude_norm`.

**Trace over the residual index.** For each u, let vᵤ denote the observed amplitude vector `residueKet`. The partial trace `reduced` is the sum of vᵤvᵤ* over u, where * denotes conjugate transpose. The results `reduced_psd` and `reduced_trace` prove positivity and unit trace. The identity `totient_split` separates the coprime weights. In each matrix element both amplitudes admit exactly the common residues through ⌊B/max(m,n′)⌋, with m and n′ the row and column periods. The results `amplitude_sum` and `reduced_eq_marginal` identify this sum with the exact arithmetic matrix of §2.2.1. Thus the bound applies to the actual sum of outer products, with no assumed asymptotic formula for a totient sum.

#### 2.2.5. Counting the rectangles in Lean

The formal proof uses a common range for the free exponents. Put R = ∏ᵢ rᵢ, T = q²R and L = ⌊log(⌊B/q⌋) / log T⌋. Assume B ≥ q. Choose j and each kᵢ independently in {0,…,L}. The q exponent starts at 2j. The other free exponents kᵢ need no parity restriction because their coordinates stay fixed within each rectangle. Set

> u₀ = q^(2j) ∏ᵢ rᵢ^(kᵢ),   a = ⌊log(⌊B/(qu₀)⌋) / log p⌋,   m = pᵃu₀.

By `rest_bounds`, u₀ ≤ Tᴸ ≤ ⌊B/q⌋. The maximal choice of a gives qm ≤ B < pqm in `root_bounds`. The embedding `rect` proves that no two vertex labels coincide across the whole family. The identity `period_rect` identifies the periods. There are exactly (L+1)^(n+1) rectangles. From B < q T^(L+1) ≤ (qT)^(L+1), the result `log_count` gives

> (L+1)^(n+1) ≥ (log B / log(qT))^(n+1).

The formal per-rectangle estimate uses m ≤ Q φ(m) from `period_bound`. It follows from the prime-power totient formula and supermultiplicativity. The bounds `mass_lower`, `mass_upper`, `base_entry`, `cross_entry`, `forbidden` and `common_weight` give `arithmetic_score` with signal at least 1 / ((pq)³ Q B). This conservative estimate and the different counting range suffice for the same logarithmic exponent as the written argument.

#### 2.2.6. From a matrix test to the distance theorem

**PPT and separability.** The function `partialTranspose` exchanges the row and column coordinates for p and any subset of J chosen by a Boolean function `side`. The q coordinate stays in place. The predicate `PPTstate` requires a positive semidefinite matrix of trace one with positive partial transpose. Applying its quadratic form on two coordinates with real coefficients t and −1 proves `ppt_score`. This directly gives a nonpositive test value. The cone `ProductCone` consists of finite sums of outer products of product vectors, with arbitrary positive weights absorbed in the vectors. Its trace-one section is `separable`. Partial transposition conjugates the selected local vectors, so `product_ppt` and `sep_ppt` give the required inclusion. The construction `sep_exists` ensures the distance infima are over nonempty sets.

**No dimension loss.** For a Hermitian difference X the definition `traceNorm` sums absolute eigenvalues. The spectral theorem gives a positive matrix Y with the same eigenvectors and absolute eigenvalues, so both Y + X and Y − X are positive semidefinite and tr Y = ‖X‖₁. The results `spectralEnvelope`, `twoCoordinates` and `score_bound` bound each test on X by the sum of Y's four corresponding diagonal entries. The injection of all vertices yields `sum_score_le_traceNorm`. This proves the required norm bound directly and avoids an extra factor growing with the number of rectangles.

**Combining the estimates.** The theorem `marginal_ppt_lower` gives a bound for every Hermitian competitor whose partial transpose is positive. The result `marginal_distance` takes infima, and `reduced_distances` transfers them to the partial trace. The theorem `prime_marginal_entanglement` gives a strictly positive coefficient for the chosen pair. Its explicit value from `gain` is

> 1 / ((pq)³ Q · (log(qT))^(s−1)).

Since pq ≤ Q and qT ≤ Q³, `uniformGain_le` gives the common coefficient of §2.1. The final declaration `uniform_prime_marginal_bound` includes positivity of that coefficient, positivity and normalization of the marginal, and both distance inequalities. The proof uses the finite sums and matrix entries directly. The critical-window estimate `IntegerG4` in §2.2.3 is absent from the hypotheses.

**Scope of the indexing.** For any nontrivial split choose p and q across it and name the side containing the smaller prime first. The formal theorem works in those coordinates for every such choice and every assignment of the remaining registers. The explicit coefficient is unchanged by the choice. The next two sections transfer the estimate to a single physical space for every split.

#### 2.2.7. The physical CRT marginal

The results here and in §2.2.8 are in [PrimeMarginalCRT.lean](../PrimeMarginalCRT.lean), namespace `SieveThreshold.CRT`. They use the actual `cutoffState` from [QuantumRegisterResearch.lean](../QuantumRegisterResearch.lean). The finite cyclic register has dimension L = lcm(1,…,B). The Chinese remainder theorem (CRT) separates its coordinates into prime-power factors. In Lean, `Observed B` is the type of subsets of the prime factors of L. By `mem_cutoffDimension_primeFactors`, these are precisely the available primes through B.

**One fixed state.** Fix the observed set P. Use z for the joint physical coordinates of P and w for those of its complement. The function `wave` forms the matrix F by evaluating the cutoff ket at the inverse CRT image of (z,w) under `groupBipartitionEquiv`. The definition `physical` gives ρ_B = FF†, where † denotes conjugate transpose. Thus each matrix entry sums the two amplitudes, one conjugated, over the same unobserved coordinate w. The identity `physical_trace` derives unit trace from `cutoffState_normalized`. Positivity follows from the matrix product. The observed Hilbert space includes every local direction, including those outside the period vectors.

**Relating the coordinate systems.** A `Chart` lists the observed primes with two distinguished primes first. The matrix E defined by `frame` has as columns the products of the normalized local period vectors at the origin. A local exponent above the available physical range gives a zero column factor. The lemmas `col_unit`, `col_orth` and `frame_partial_isometry` prove orthogonality for different labels, normalization for available labels and EE†E = E. This handles the extra levels used in the arithmetic proof.

**The residual index.** The identity `wave_expansion` follows from the physical tensor expansion and its factorization into the two coordinate groups. For d = mu as in §2.2.1, `observed_val` identifies the observed exponents and `outside_val` proves that the remaining exponents depend only on u. The result `env_orth` shows that different admissible residues have orthogonal complementary vectors. The coefficient identity `project_wave` then yields the exact equality `compressed_physical`,

> E† ρ_B E = ∑ᵤ vᵤvᵤ†,

where vᵤ is the amplitude vector of §2.2.4. The right-hand side is the period-coordinate marginal already studied. The equality uses the normalized physical preparation and requires no large-cutoff approximation.

#### 2.2.8. The distance bound on the full physical space

**Why equality of the reduced entries alone is insufficient.** A physical competitor σ can put weight outside the period sectors. Its compression E†σE may have trace less than one. The proof uses `marginal_ppt_lower` from §2.2.6, which accepts every Hermitian competitor with positive partial transpose, even without unit trace. Renormalizing the compressed competitor would change the distance being estimated.

**Two checks on compression.** Let Γ denote partial transpose on the chosen group of primes. The identity `transpose_compress` states that (E†σE) under partial transpose in label coordinates equals T† Γ(σ) T, where Γ(σ) denotes the physical partial transpose and T is E with just the transposed local vectors conjugated. Thus positivity of the physical partial transpose passes to the compressed matrix. For a Hermitian difference X, `SieveThreshold.compression_contracts` proves ‖E†XE‖₁ ≤ ‖X‖₁. Indeed a positive spectral majorant Y for X and −X compresses to a majorant for the two compressed differences. Since EE† is an orthogonal projector, the compressed majorant has trace at most tr Y. The result `SieveThreshold.envelope_trace_bound` controls the compressed trace norm by that trace.

**All splits, one space.** The result `chart_bound` transfers the quantitative estimate using a chosen pair p < q. The proof of `ordered_bound` constructs the required chart from the pair. For any nontrivial Boolean assignment of the physical registers, `physical_bound` chooses a pair across the split. If their order is reversed it uses the complementary assignment, whose partial transpose differs by a full transpose and preserves positivity. The identities `chart_volume` and `chart_card` express the coefficient using only Q and s. The state, physical basis, and fully separable comparison set stay fixed.

**Final statement.** The cone `PhysicalCone` uses finite sums of rank-one products of arbitrary physical local vectors. Its trace-one section is `fullSep`. The results `physical_cone_ppt` and `physical_sep_exists` give inclusion in the PPT class and nonemptiness. The theorem `physical_prime_marginal_bound` proves positivity and normalization of the physical marginal, strict positivity of the explicit lower bound, and both inequalities of §2.1. Its hypotheses are B > 0, an observed subset of the actual prime factors, and a split with both sides nonempty. The split forces at least two observed primes. No period chart, witness, arithmetic error estimate or hypothesis about the competitor's support is supplied by the caller.

**Equivalent formulation for review.** In the [independent statement](../palomar/theorem-06/MarginalChallenge.lean), full separability means that the matrix has trace one and is a sum over a finite family of product vectors vⱼ of the matrices vⱼvⱼ†. The [proof](../palomar/theorem-06/MarginalSolution.lean) identifies this description with the cone used above. A finite sum is built by adjoining one term at a time, and two families can be combined by taking the disjoint union of their index sets. The empty sum gives the zero matrix, which can also be represented by a zero local vector since the observed set is nonempty. This equivalence allows a reader to check the comparison class independently of the proof's inductive definition.

The [previous programme](main-result-details.md#1212-correlation-quantum-coherence-and-multipartite-entanglement-in-truncated-möbius-systems) is consolidated in Chapter 1. Its [earlier research record](https://github.com/alexodas/TruncatedSieveFlux/blob/3a29eb28d371ddaa263fcf55c8293b006eea8e96/docs/work-in-progress.md) and [verification evidence](building-and-verification.md#arithmeticquantum-correspondence-independent-comparison-candidate) remain available.

[↑ Back to table of contents](../README.md#table-of-contents)
