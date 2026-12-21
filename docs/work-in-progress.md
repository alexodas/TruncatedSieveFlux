## 2. Work in progress

[↑ Back to table of contents](../README.md#table-of-contents)

### 2.1. Current research target

**[M009 — A logarithmic lower bound for entanglement in prime marginals](research-roadmap.md#m009--entanglement-in-prime-marginals).** How much entanglement between observed prime registers survives when all other registers are discarded? The [fifth principal result](../README.md#115-correlation-quantum-coherence-and-multipartite-entanglement-in-truncated-möbius-systems) proves nonfactorization of the full pure state across every nontrivial split. Tracing out registers can destroy entanglement. The present question concerns the resulting mixed state and its distance from a convex set of states.

**State and quantifiers.** Fix a set P of s ≥ 2 distinct primes. Let B ≥ max P be an integer cutoff, Q the product of the primes in P, φ Euler's totient with φ(1) = 1, and D(B) the sum of φ(d) for 1 ≤ d ≤ B. In the [period-sector expansion](mobius-quantum-register.md#12-derived-tensor-expansion-of-the-physical-cutoff-state) the amplitude of d is √(φ(d)/D(B)), with aligned phases. Register p stores the exponent of p in d. Let ρ_B be the density matrix after tracing out all primes outside P. Keep the full product of the observed level spaces, including zero-population configurations whose combined period exceeds B.

For a nonempty proper subset A of P let PPT(A) be the density matrices whose partial transpose on A in the period basis is positive semidefinite. Write Sep(P) for the convex hull of products of one density matrix per observed register. For a matrix X let ‖X‖₁ be the sum of its singular values, with no factor of one half. Define

> E_B = inf { ‖ρ_B − σ‖₁ : σ ∈ Sep(P) }.

**Proposed theorem.** There exist c(P) > 0 and B₀(P) such that for every integer B ≥ B₀(P) and every such A,

> E_B ≥ inf { ‖ρ_B − σ‖₁ : σ ∈ PPT(A) } ≥ c(P) · (log B)^(s−1) / B.

Here log is natural. The first inequality follows from [Peres's partial-transpose criterion](https://arxiv.org/abs/quant-ph/9604005). The proposed quantitative contribution is the factor (log B)^(s−1) obtained by combining disjoint tests, each of order 1/B. The bound tends to zero and leaves the optimal decay rate open. Separate tests for all splits do not by themselves exclude mixtures of states separable across different splits. No priority claim or external submission is implied.

**Status.** The argument below is a written derivation. The scalar witness lemmas in §§2.2.1–2.2.2 and the separate determinant and residue results in §2.2.3 passed Lean compilation and kernel replay. The arithmetic assumption of the critical-window theorem remains explicit. The mixed-state realization, count, operator estimates and complete theorem still require formal verification. The [roadmap](research-roadmap.md#m009--entanglement-in-prime-marginals) lists those obligations.

### 2.2. Intermediate results

All formal references below are in the namespace `SieveThreshold` in [Threshold.lean](../Threshold.lean). The [verification record](building-and-verification.md#prime-marginal-verification) specifies the scope of the completed checks. No independent comparison has been run for this target.

#### 2.2.1. One four-state test

Every retained period d has a unique decomposition d = mu, where m has only prime factors from P and u is coprime to Q. Let H_Q(x) be the sum of φ(u) over positive integers u ≤ x coprime to Q, with empty sum zero. Equal unobserved labels mean equal residues u. Both periods mu and nu must fit the cutoff. Multiplicativity of φ therefore gives the joint marginal formula

> ρ_B(m,n) = √(φ(m)φ(n)) · H_Q(B / max(m,n)) / D(B).

The already verified `cutoffPrimeReducedEntry_exact` and `cutoffGroup_nonseparable` in [QuantumRegisterResearch.lean](../QuantumRegisterResearch.lean) cover [one-prime entries and the pure-state split](mobius-entanglement-details.md). The joint marginal formula above is an extension to be formalized.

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

The [previous programme](main-result-details.md#1212-correlation-quantum-coherence-and-multipartite-entanglement-in-truncated-möbius-systems) is consolidated in Chapter 1. Its [earlier research record](https://github.com/alexodas/TruncatedSieveFlux/blob/3a29eb28d371ddaa263fcf55c8293b006eea8e96/docs/work-in-progress.md) and [verification evidence](building-and-verification.md#arithmeticquantum-correspondence-independent-comparison-candidate) remain available.

[↑ Back to table of contents](../README.md#table-of-contents)
