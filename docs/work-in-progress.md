## 2. Work in progress

[↑ Back to table of contents](../README.md#table-of-contents)

### 2.1. Current research target

**[M013](research-roadmap.md#m013--emergent-logarithmic-geometry) — Emergent Logarithmic Geometry and Asymptotic Separability in Prime-Register Quantum States**

Can we recover a distance from the observed quantum state alone, and does that distance survive when the state approaches a mixture of product states?

**Starting point.** The previous result is consolidated in [§1.1.6](../README.md#116-a-logarithmic-lower-bound-for-entanglement-in-prime-marginals) with its [complete proof](prime-marginal-details.md) and [verification record](building-and-verification.md#prime-marginal-candidate).

**Scope.** Fix a set P of s ≥ 2 primes, Q their product and an integer cutoff B ≥ max P. Use the positive amplitudes √(φ(d)/D(B)) for 1 ≤ d ≤ B, where D(B) sums those totients. Trace out all prime registers outside P. Use the aligned local period basis throughout. Labels m have prime factors only in P and include 1. At finite cutoff keep m ≤ B.

**Proposed theorem.** Establish all three conclusions below. They remain research objectives pending verification.

1. **Finite geometry.** Derive normalized coherence K from the physical marginal. Prove K(i,k) = K(i,j)K(j,k) for i ≤ j ≤ k. Identify labels with K = 1. Recover the path of distinct classes up to reversal from K alone, before choosing a distance.
2. **Scale and limit.** Require one continuous, nonnegative, nonzero function on (0,1] that converts ordered compositions to sums at every cutoff. Prove it equals −λ log for some λ > 0. In units λ = 1, show that d = −log K tends to |log m − log n| for each fixed pair.
3. **Separable limit.** Embed the local period sectors into fixed exponent spaces by zero extension. Prove convergence in the full trace norm to a fully separable state with the same limiting normalized coherences. Test the proposed upper bound O_P((1 + log B)^(2s)/B). The core conclusion requires convergence. Optimality is separate.

**Research basis.** Alessandro Odasso designated the geometry programme described in *Geometria emergente nei registri primi*, revision 8, G2–G7, R1a–R1b, R2–R4 and R9. The protected-code problem in R1c requires an additional channel construction and remains outside this target.

**Prior work and significance.** [Nabben on Green matrices](https://doi.org/10.1137/S0895479899365732) provides context for inverse sparsity. [Holevo, Shirokov and Werner](https://arxiv.org/abs/quant-ph/0504204) treat separability in infinite dimensions. The logarithmic functional equation and the Cauchy characteristic function are standard. The contribution to assess is their joint arithmetic realization, including quantitative control of the physical marginal. Scientific priority remains open.

### 2.2. Intermediate results

**Evidence boundary.** The established Lean input is `SieveThreshold.CRT.physical_prime_marginal_bound` in [PrimeMarginalCRT.lean](../PrimeMarginalCRT.lean). It gives a positive lower bound of order (log B)^(s−1)/B for every nontrivial split. A vanishing lower bound alone cannot prove convergence. The calculations below come from the research note. Only the steps explicitly marked as checked have passed Lean verification in this cycle.

**First verification step — reduction and product (G3, G3a, R2).** Write d = mu with gcd(u,Q) = 1. Put U_m = {u ≥ 1 : mu ≤ B, gcd(u,Q) = 1} and T_m = ∑_{u∈U_m} φ(u). Multiplicativity of the totient factors each amplitude. For m ≤ n, the overlap uses exactly U_n, so the proposed reduction reads

$$
\rho_B(m,n)=\frac{\sqrt{\varphi(m)\varphi(n)}\,T_n}{D(B)},\qquad
K_B(m,n)=\frac{|\rho_B(m,n)|}{\sqrt{\rho_B(m,m)\rho_B(n,n)}}=\sqrt{T_n/T_m}.
$$

Every support contains 1. In a product of consecutive coherences the middle weight cancels. First connect [the period-coordinate reduction](../PrimeMarginal.lean) to the physical basis and prove this formula from the trace. Arbitrary phases can invalidate the cancellation.

**Lean verification.** The project lead confirmed that GitHub Action #701 passed for [7aaa767](https://github.com/alexodas/TruncatedSieveFlux/commit/7aaa76764065247343e17631824d1f90e719e4fa). In [PrimeMarginalCRT.lean](../PrimeMarginalCRT.lean), namespace `SieveThreshold.CRT`, `periodCoherence` uses the squared modulus of the compressed physical entry and the two actual populations. For occupied labels, `period_population_pos` addresses positivity, `periodCoherence_eq` gives the square root of the weight ratio and `periodCoherence_mul` states ordered composition. The checked proofs use `compressed_physical` and `SieveThreshold.reduced_eq_marginal`. No independent comparison has been requested.

**Indistinguishable labels (R1a, R3).** [Action #702](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/51031255644) passed on [bc1f577](https://github.com/alexodas/TruncatedSieveFlux/commit/bc1f5770cfe7a6847504d6cb63a754111eb12d1b). In the same module and namespace, `mass_eq_iff_residues_eq` compares the actual sets of positive coprime residual indices. They are nested, and any extra index contributes a strictly positive totient. Using `periodCoherence_symm` and the checked weight ratio, `periodCoherence_one_iff` identifies exactly the occupied pairs with K = 1, in either order. The frame and aligned phases are fixed. This identifies which labels belong to one point before testing adjacency.

**Direct adjacency test.** The project lead confirmed the successful Lean run for [587e8f4](https://github.com/alexodas/TruncatedSieveFlux/commit/587e8f47d2b172ceabde468209e8a140c6341f98). In [PrimeMarginalCRT.lean](../PrimeMarginalCRT.lean), namespace `SieveThreshold.CRT`, `coherenceNeighbors` uses only the coherence matrix and the occupied labels. For distinct endpoint classes x and z, search for a third class y satisfying K(x,y) K(y,z) = K(x,z). The endpoints are neighbors exactly when this search fails.

The proof of `periodCoherence_between_iff` orders the endpoints for analysis. A middle period satisfies the product identity by Action #701. A period outside the interval would give two identities ab = c and ac = b with b,c positive. Adding them forces a = 1, contrary to the exclusion of endpoint classes. Using Action #702, `coherenceNeighbors_iff` translates the test into an arithmetic condition. Every intervening period must share one of the two endpoint supports. This argument uses exact entries. This establishes the local adjacency criterion. No Comparator run was requested.

**Global order on representatives.** The project lead confirmed the successful Lean run for [bba5ac2](https://github.com/alexodas/TruncatedSieveFlux/commit/bba5ac27d6245a76b83382452675b617b94923bf). In the same CRT namespace, take any selection of occupied labels with distinct residual supports, using the checked unit-coherence criterion to remove duplicates. The predicate `coherenceEndpoint` excludes a point whenever it factors the coherence of two other points. The checked `coherenceEndpoint_iff` identifies this predicate with being a minimum or maximum period in the selection. For a chosen endpoint e, `coherenceBefore` compares distinct x and y by testing K(e,x) K(x,y) = K(e,y). The statement `coherence_order_up_to_reversal` places the orientation choice outside the quantifiers over pairs. The same orientation must work throughout. Two opposite comparisons would force K(x,y) = 1. The proof assumes a selection and a chosen endpoint. No Comparator was requested.

**Existence and reconstruction.** The project lead confirmed the successful Lean run for [d3ae82a](https://github.com/alexodas/TruncatedSieveFlux/commit/d3ae82a978a76b31875f81b313ffa5ea4bbc5f13). In the same module and namespace, `occupied_period_exists` uses the zero exponent tuple, whose period is one. The predicate `coherenceSelection` requires occupied representatives, pairwise separation and coverage. In `coherenceSelection_exists`, all labels in a class have the same unit-coherence neighborhood by the support criterion. Classical choice selects one member per neighborhood. This is an existence proof. No executable selection algorithm is claimed.

For every such selection, `coherence_reconstruction` uses a minimum period to witness the existence of an endpoint, including the singleton case. The endpoint test itself uses only the kernel. Every endpoint detected within the selection gives a consistent orientation for all pairs. This finite statement does not require the logarithm. Rigidity across cutoffs and convergence to the separable state remain open formalization tasks.

**Order via matrix inversion (R3, independent paper argument).** Equal weights mean identical nested supports. Remove duplicates before inversion. For successive distinct classes put r_j = K(j−1,j). Subtract r_j times the previous normalized external row from row j and divide by √(1−r_j²), using the original rows. The product rule makes the resulting rows orthonormal. The corresponding bidiagonal matrix L satisfies LKLᵀ = I. Thus K⁻¹ = LᵀL has nonzero off-diagonal entries exactly between neighbors. A singleton has no edges.

**Universal scale rigidity (G3b).** The project lead confirmed the successful Lean run for [943b19e](https://github.com/alexodas/TruncatedSieveFlux/commit/943b19ee68898984c66b91e5ec1934e17500281a). In [PrimeMarginalCRT.lean](../PrimeMarginalCRT.lean), `SieveThreshold.CRT.coherence_length_rigidity` asks that f be nonnegative and nontrivial on (0,1] and satisfy f(uv) = f(u) + f(v) for every pair in that interval. The conclusion is f(u) = −c log u with c > 0. For g(t) = f(exp(−t)), positivity in the weak sense gives monotonicity on the nonnegative ray. Trapping nx between consecutive integers yields n |g(x) − x g(1)| ≤ g(1) for every natural n, forcing equality. This universal implication requires no continuity assumption. It does not assert that a finite collection of observed data determines a unique length scale.

**Finite physical distance.** The project lead confirmed the successful Lean run for [34b30b7](https://github.com/alexodas/TruncatedSieveFlux/commit/34b30b7e33cdfcdcaf96e8167a595d7e26cf9eed). In [PrimeMarginalCRT.lean](../PrimeMarginalCRT.lean), namespace `SieveThreshold.CRT`, `radialCoordinate` assigns x(m) = (log T₁ − log T_m)/2. Nested supports make T_m nonincreasing. The checked physical coherence formula then gives −log K(m,n) = |x(m) − x(n)| on occupied labels (`periodCoherence_distance`), including coincident points. The bound 0 < K ≤ 1 (`periodCoherence_range`) allows the universal rigidity theorem to apply. In `universal_length_on_periods` a single positive factor c works across cutoffs, charts and occupied pairs. This step still assumes additivity for all factors. The next step is to restrict that hypothesis to observed chains.

**Fixed-period limit (G4).** The project lead confirmed the successful Lean run for [8601fe8](https://github.com/alexodas/TruncatedSieveFlux/commit/8601fe852d146ddf18f16e7b36893ef3804b98b1). The new argument in [PrimeMarginalCRT.lean](../PrimeMarginalCRT.lean) uses `TruncatedSieveFlux.ArithmeticQuantum.restrictedTotientSum_ratio_tendsto` and `restrictedTotientRatioLimit_eq_prime_product` from [the arithmetic foundations](../ArithmeticQuantumResearch.lean). For fixed positive Q, m and n, divide the two limits normalized by the same total cutoff mass. The common finite prime product is strictly positive and cancels. In namespace `SieveThreshold.CRT`, `residual_mass_ratio_tendsto` proves convergence to (m/n)² and `residual_coherence_tendsto` gives m/n after taking the square root.

For m ≤ n, `physical_coherence_distance_tendsto` assumes that the same two periods are represented by physical labels for every sufficiently large cutoff. Charts and labels may vary with the cutoff. The verified limits are m/n for coherence and log n − log m for distance. This step does not supply the charts, assert uniformity at the moving boundary or establish convergence of the density matrix in trace norm.

**Passing physical additivity to ratios.** The project lead confirmed the successful Lean run for [4e0c66b](https://github.com/alexodas/TruncatedSieveFlux/commit/4e0c66ba3399f8c3fbf5f36f3126290e4fc28cd0). In [PrimeMarginalCRT.lean](../PrimeMarginalCRT.lean), namespace `SieveThreshold.CRT`, `coherence_additive_limit` transfers an eventual product law for two sequences to their limits by continuity on (0,1]. The predicate `additiveOnPhysicalChains` tests only ordered occupied triples in the physical frame. Under that hypothesis, `physical_chain_ratio_additivity` proves f((m/n)(n/k)) = f(m/n) + f(n/k) for fixed positive m ≤ n ≤ k represented together at all sufficiently large cutoffs. The two converging factors must come from the same triple. This implication assumes joint representation.

**Joint representation for two primes.** The project lead confirmed the successful Lean run for [f036861](https://github.com/alexodas/TruncatedSieveFlux/commit/f036861012f0b1516df44456984892ee88a515a8). In [PrimeMarginalCRT.lean](../PrimeMarginalCRT.lean), namespace `SieveThreshold.CRT`, `eventual_observed_chart` embeds any fixed finite family of distinct primes in the physical factors once the cutoff contains them all. For periods of the form p^i q^j, `eventually_twoPrime_label` uses zero exponents in all other observed registers. Given a ≤ b and c ≤ d of this form, the three periods ac ≤ bc ≤ bd occur together in the same chart for all sufficiently large cutoffs. The checked `twoPrime_ratio_additivity` therefore gives f((a/b)(c/d)) = f(a/b) + f(c/d) under continuity and physical chain additivity, without a separate representation hypothesis. The extension from these ratios to all real factors in (0,1] still requires density.

**Density of two-prime ratios.** The project lead confirmed the successful Lean run for [fd366df](https://github.com/alexodas/TruncatedSieveFlux/commit/fd366df68401bbe4d17610cd7f93472be90aaafd). In [PrimeMarginalCRT.lean](../PrimeMarginalCRT.lean), namespace `SieveThreshold.CRT`, `periodLogGroup_dense` uses Mathlib's dense-or-cyclic dichotomy on the group of differences of log periods. A cyclic generator would make log p and log q positive integer multiples of its absolute value. Exponentiating gives equal positive powers of distinct primes, a contradiction. The checked `twoPrime_ratio_between` maps this density back through the exponential. Every interval (x,y) with 0 < x < y ≤ 1 contains an admissible ratio. The next step is to approximate both requested factors and apply the checked continuity lemma.

**Arithmetic rigidity (G3b, G4). Lean verification pending.** In [PrimeMarginalCRT.lean](../PrimeMarginalCRT.lean), namespace `SieveThreshold.CRT`, `ratioTestSet_approx` approximates any u in (0,1] from below using ratios in (max(u/2, u−ε), u). This includes u = 1. In `physical_additivity_extends` the two sequences use the same fixed primes. Each pair of terms satisfies the joint ratio law, so continuity on (0,1] extends the product identity to arbitrary real factors there. The proposed `physical_length_rigidity` assumes only physical chain additivity across all cutoffs, continuity, nonnegativity and nontriviality. The conclusion of `physical_radial_geometry` places one positive scale constant outside all cutoff and pair quantifiers. Trace-norm convergence and separability of the limit remain separate objectives.

**Proof dependencies.** First use the restricted totient estimate to obtain K_B(m,n) → m/n for fixed m ≤ n. Ratios generated by two distinct primes are dense because their logarithms have irrational ratio. The chain ac ≤ bc ≤ bd realizes the two limiting ratios a/b and c/d simultaneously. Continuity extends additivity to all factors. The universal implication above then fixes the scale. At finite B the coordinate is ½ log(T_1/T_m). A single cutoff cannot establish uniqueness.

**Limit (G6, G7).** For each p let the local amplitude at exponent j be √[p φ(p^j)/((p+1)p^(2j))] times exp(itj log p). Average the product states over one shared standard Cauchy variable t. Its characteristic function gives the candidate entries

$$
\rho_\infty(m,n)=\left(\prod_{p\in P}\frac{p}{p+1}\right)
\frac{\sqrt{\varphi(m)\varphi(n)}}{\max(m,n)^2}.
$$

Normalization recovers min(m,n)/max(m,n). Prove membership in the trace-norm closed convex hull of product states via finite approximations. Bound the total absolute entry error inside the cutoff and the omitted tail separately. Entrywise convergence alone is insufficient.

**Regression check (R1d).** For P = {2,3,5} and labels 8,9 the weight pairs at B = 30,56,63 are (1,1), (7,1), (7,7). Thus K² takes the values 1, 1/7, 1. The finite distances need not vary monotonically.

The [previous working record](https://github.com/alexodas/TruncatedSieveFlux/blob/d5874896f5e8da2e26b0fb341ddc966f7ca43b01/docs/work-in-progress.md) remains available.

[↑ Back to table of contents](../README.md#table-of-contents)
