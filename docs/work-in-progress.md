## 2. Work in progress

[↑ Back to table of contents](../README.md#table-of-contents)

### 2.1. Current research target

**M012 — The Arithmetic–Quantum Correspondence (AQC): Correlation, Entanglement and Coherence.**

The project lead has designated [M012](research-roadmap.md#m012--the-arithmeticquantum-correspondence-aqc) as the current stand-alone research target on the dedicated AQC branch. The goal is to establish three complementary theorems connecting the original classical Möbius rounding signal to a finite-dimensional quantum model defined independently by coherent arithmetic cutoff. All three selected research objectives have now been formally proved and verified, including the consolidated declarations in §2.2.57. All three also passed the strict independent comparison in theorem-05. They remain in Chapter 2 pending the project lead's decision on scientific promotion; they have not been externally registered. Their scientific question is whether the same arithmetic structure controls classical correlations, the entanglement of prime subsystems and coherence-sensitive quantum expectations.

#### 2.1.1. Shared definitions and hypotheses

Let B and H be positive integers, with 1 ≤ H ≤ B, and let n be a fixed positive integer. Write μ for the Möbius function and φ for Euler's totient. For a positive integer d and an integer m, define the centered modular rounding error

f_d(m) = (m mod d)/d − (d−1)/(2d),

and the centered signal X(B,m) = Σ_{d≤B} μ(d) f_d(m), with X(0,m) = 0. For a positive integer scale r, let

Z_r(B,H;m) = [X(r(B+H),m) − X(rB,m)]/√(rH).

All classical means, variances and covariances in a comparison of scales 1 and n are taken for m uniformly distributed on a common complete period, for example modulo lcm(1,…,n(B+H)). Define ρ(B,H;n) as the Pearson correlation of Z₁ and Z_n whenever both variances are positive. Positivity for the asymptotic window regime is an explicit proof obligation. Set H_B = ⌊B raised to the power 5/6⌋. The limiting coefficient ρ(1,n) now has the verified classical value R(n), as recorded in §2.2.19; the quantum correspondences are verified in §§2.2.51–2.2.57. Define

δ(n) = (6/π²) ∏_{p|n} p/(p+1),

where all products indexed by p run over prime divisors. Define the candidate coefficient R(n) = μ(n)/(√n · ∏_{p|n}(p+1)), with empty product 1.

For the quantum model, let L_B = lcm(1,…,B), and let the cyclic register be the complex Hilbert space with orthonormal basis |j⟩ indexed by residues modulo L_B. The unitary translation T sends |j⟩ to |j+1 mod L_B⟩. For d dividing L_B, P_d denotes the orthogonal spectral projection onto Fourier eigenvectors whose eigenvalue under T has multiplicative order exactly d. The cutoff projection is P_{≤B} = Σ_{d≤B} P_d. Define the normalized pure state

|Ψ_B⟩ = P_{≤B}|0⟩ / ‖P_{≤B}|0⟩‖,

and D(B) = Σ_{d≤B} φ(d), the dimension of this cutoff subspace. The preparation uses a coherent global projection with postselection; neither μ nor a prescribed correlation coefficient occurs in its definition.

For each prime p ≤ B let E_p(B) be the largest integer e with p^e ≤ B. The Chinese remainder theorem identifies the register with a tensor product of registers of dimensions p^{E_p(B)}. Denote local cyclic translation by T_p. For 0 ≤ k ≤ E_p(B), write P_{p,k} for the local spectral projection onto fundamental period p^k and |k⟩_p for the normalized projection of the local residue-zero basis vector onto that sector. Thus these period-sector vectors are orthonormal; |0⟩_p denotes the period-one vector here, not a localized residue vector. The intended state expansion in this sector basis is

|Ψ_B⟩ = D(B)^(−1/2) Σ_{d≤B} √φ(d) ⊗_{p≤B} |v_p(d)⟩_p,

where v_p(d) is the exponent of p in d. Establish this expansion, its normalization and compatibility with the actual Fourier and Chinese remainder constructions. For any observable A on the register write ⟨A⟩_B = ⟨Ψ_B|A|Ψ_B⟩.

#### 2.1.2. M012.1 — The Classical–Quantum Correlation Theorem

**Selected statement (formally verified; see §2.2.57).** For n ≤ B, write n = ∏_{p|n} p^{e_p} with e_p = v_p(n) ≥ 1. Let P_{p,≥e} = Σ_{k≥e} P_{p,k}, with k ≤ E_p(B), and let U_p = (T_p + T_p†)/2, where † denotes adjoint. Define the self-adjoint observable

O(n,B) = ⊗_{p|n} (P_{p,≥e_p} U_p),

acting as the identity on all unspecified factors, including O(1,B) = I. Prove the norm bound ‖O(n,B)‖ ≤ 1 and the exact finite-cutoff formula

⟨O(n,B)⟩_B = μ(n) · S_n(B/n)/D(B),

where S_n(x) = Σ_{1≤m≤x, gcd(m,n)=1} φ(m) for real x ≥ 0 (the summation index is an integer).

For every fixed n, prove that the correlations exist for all sufficiently large B in the specified window regime, that

ρ(B,H_B;n) = √n · ⟨O(n,B)⟩_B + Oₙ(B^(−1/3)),

and that both sides converge to R(n). Here Oₙ means an absolute error bounded by a constant depending at most on n, independent of B. More generally, seek the error bound Oₙ(√B/H + H²/B² + log(2B)/B) whenever √B/H and H/B tend to zero; state any required eventual variance bound explicitly. The result gives negative or positive correlation according to the parity of the number of distinct prime factors of a squarefree n, and zero limiting correlation if n is divisible by a prime square. The case n = 1 is the self-correlation.

**Acquired classical part.** The exact covariance kernel, resonance split, density estimate, normalized covariance, positive limiting variances, Pearson error, mesoscopic limit, floor-window convergence rate and period independence have passed formal verification. See §§2.2.11–2.2.19 and the consolidated statements in §2.2.20. The independently realized quantum state, observables and quantitative totient ratios are verified in §§2.2.35–2.2.57.

For the quantum branch, prove the cyclotomic trace identity Tr(T_p P_{p,k}) = μ(p^k) (with k = 0 giving 1). The real part has the same value. Use the tensor decomposition and sector weights to obtain the exact finite observable expectation. Prove S_n(x) = δ(n)x²/2 + Oₙ(x log(2x)) for x ≥ 1 and D(B) = S_1(B), for example using the elementary divisor formula for φ and coprimality counting. Consequently √n · ⟨O(n,B)⟩_B = R(n) + Oₙ(log(2B)/B). The arithmetic density shared by the classical squarefree count and the quantum totient count is the common local factor; no quantum dynamics is needed for the classical estimate.

#### 2.1.3. M012.2 — The Arithmetic Entanglement Theorem

**Selected statement (formally verified; see §2.2.57).** For a fixed prime p and B ≥ p, let ϱ_{p,B} be the reduced density operator of |Ψ_B⟩ across the bipartition consisting of the p-register and its complement. Define its linear entropy E(p,B) = 1 − Tr(ϱ_{p,B}²). Since the total state is pure, this is a measure of entanglement across that bipartition, not a measure of entanglement between two individual primes. Prove the limit exists and satisfies

E(p) = lim_{B→∞} E(p,B) = 2p/(p+1)² = 2p²ρ(1,p)².

As a supporting finite-cutoff result, prove that |Ψ_B⟩ is nonseparable across every nontrivial bipartition of the prime registers for every B ≥ 3. This claim concerns the specified coherently prepared state.

**Proof obligations.** In the local sector basis, derive the exact reduced matrix entries for 0 ≤ k,l ≤ E_p(B):

ϱ_{p,B}(k,l) = √(φ(p^k)φ(p^l)) · S_p(B/p^{max(k,l)})/D(B).

All orthogonal directions outside the sector basis carry zero weight. Embed the sector matrices in the fixed index space of nonnegative integers by padding with zeros. Establish convergence entrywise to

R_p(k,l) = [p/(p+1)] · √(φ(p^k)φ(p^l))/p^{2max(k,l)}.

Justify exchange of limit and the double purity sum by a uniform summable majorant, including large indices near the moving cutoff. Group terms by j = max(k,l) and use Σ_{k=0}^j φ(p^k) = p^j to prove the candidate double sum

Σ_{k,l≥0} φ(p^k)φ(p^l)/p^{4max(k,l)} = 1 + 1/p².

This yields Tr(R_p²) = (p²+1)/(p+1)² and the claimed entropy. Compare with the coefficient in M012.1 only after the two calculations are independently justified. For finite-cutoff nonseparability, choose a prime from each side of a nontrivial bipartition and take the largest powers a and b of these primes not exceeding B. Both exceed √B, so ab>B. The corresponding 2-by-2 coefficient minor indexed by periods 1,a and 1,b has nonzero determinant because (a,b) is excluded while (1,1), (a,1) and (1,b) are allowed. Verify this argument using the actual tensor decomposition.

#### 2.1.4. M012.3 — The Möbius Quantum Coherence Theorem

**Selected statement (formally verified; see §2.2.57).** For 2 ≤ n ≤ B, use the same local sector vectors and U_p as above. Define the local transition operator K_{p,e} = |0⟩_p⟨e|_p U_p for e ≥ 1. Let K(n,B) = ⊗_{p|n} K_{p,e_p}, extended by identity on all other factors, and define the self-adjoint observable

C(n,B) = [K(n,B) + K(n,B)†]/2.

Prove ‖C(n,B)‖ ≤ 1 and the exact finite-cutoff identity

⟨C(n,B)⟩_B = [μ(n)/√φ(n)] · S_n(B/n)/D(B).

For every fixed n ≥ 2, prove

ρ(1,n) = √(nφ(n)) · lim_{B→∞} ⟨C(n,B)⟩_B.

Prove also that complete dephasing in the product Fourier eigenbasis makes the expectation of C(n,B) identically zero at every B ≥ n. For squarefree n this removes a nonzero expectation of the coherent state; for nonsquarefree n the coherent expectation is already zero. The restriction n ≥ 2 is necessary for the off-diagonal/dephasing assertion.

**Proof obligations.** Derive ⟨e|_p U_p |e⟩_p = μ(p^e)/φ(p^e) from the primitive Fourier sector. Expand K(n,B) between the cutoff state components whose periods on the selected primes are n and 1, with a common complementary period m coprime to n. Retain the cutoff condition nm ≤ B, including the factors √φ(n) and the Hermitian part. Verify the resulting expectation formula and its normalization, then use the same totient estimate as in M012.1. Prove that the operator has zero diagonal entries in the specified Fourier basis because it changes at least one nontrivial period sector. This is a coherence-sensitive observable, not by itself a witness of entanglement or a Bell inequality. Some coherent separable states can also have nonzero off-diagonal expectations.

#### 2.1.5. Scope, dependencies and assessment

All three theorems are elected as a single scientific programme with separate precise statements and shared definitions. M012 is independent of RH, analytic continuation of the zeta function, global covariance asymptotics, any Gaussian or Brownian invariance principle and any separate entanglement milestone. Only second moments of the original arithmetic signal are required. The term Brownian correlation may be used for an interpretation only once a genuine multiscale invariance principle is established separately; the present results would not themselves establish Gaussianity, path convergence or independence from zero covariance.

The model is mathematical: the global coherent projection is an added quantum preparation, not a physical origin of the modular signal. Fully dephasing the state in the product Fourier basis gives a separable mixture with the same expectations of O(n,B); C(n,B) distinguishes this particular dephasing but cannot by itself exclude all separable alternatives. No causal claim that entanglement produces the classical correlation, no violation of Bell by classical trajectories, and no experimental or quantum computational advantage is asserted.

Initial prior-art assessment: [Planat and Rosu, *Cyclotomy and Ramanujan sums in quantum phase locking* (2003)](https://arxiv.org/abs/quant-ph/0304101) already relates primitive quantum phases to Ramanujan sums; [Spector, *Supersymmetry and the Möbius inversion function* (1990)](https://inis.iaea.org/records/jjacj-dda28) already gives a fermionic interpretation of Möbius. The prospective contribution here is the specific quantitative comparison with the repository's classical modular covariances, the prime-subsystem entropy identity and the coherence-sensitive observable correspondence within one cutoff model. A full novelty and priority assessment remains open.

Develop and verify each theorem separately in dependency order: shared arithmetic and finite quantum definitions; local covariance and observable identities; quantitative comparison; reduced-state purity and finite nonseparability; coherence-sensitive transitions and dephasing. Use independently checkable formal statements under the pinned toolchain, with no unauthorized proof holes or new axioms. Record acquired intermediate results in §2.2 only when justified, including verification status and declaration references. Scientific promotion, independent Comparator selection and Palomar submission remain separate decisions under [§6.3](maintenance-rules.md#63-verification-and-palomar-packaging) and [§6.6](maintenance-rules.md#66-research-workflow).

### 2.2. Intermediate results

The three selected M012 theorems remain open at the formal-verification level. The classical arithmetic and correlation results in §§2.2.11–2.2.19 have passed the pinned Lean build and kernel replay. The remaining quantum reductions are mathematical derivations, not formally verified claims. No M012 principal result is promoted or independently verified. The acquired classical results remain here pending an explicit decision on permanent consolidation. The [detailed scientific account](ideal-arithmetic-spectrometer.md) in §1.2.11 preserves the acquired arithmetic, analytic and algorithmic mathematics, including the conditional polynomial precision theorem. The exploratory finite zero certificate and raw diagonal multiplicity-loss proposals remain open, not established results. Their original mathematical drafts and the previous research objective are preserved in the [pre-consolidation research record](https://github.com/alexodas/TruncatedSieveFlux/blob/d5dacb5c1a01f0f930ce97cdbfc376d7c56054f2/docs/work-in-progress.md). Verification evidence is in [Chapter 4](building-and-verification.md#ideal-arithmetic-spectrometer-verification).

#### 2.2.1. A common density without infinite Euler products

**Derivation with verified integer-cutoff core (see §§2.2.12–2.2.13 and §2.2.19).** For a positive integer q, let A_q(x) count positive squarefree integers at most the real number x ≥ 0 that are coprime to q. The existing declaration `coprimeSquarefreeCount_sub_density_le` in [VarianceResearch.lean](../VarianceResearch.lean), specialized to the two coprimality parameters 1 and q, supplies A_q(x) = δ(q)x + O_q(√x) for x ≥ 1 (extend from integer x by taking the floor), where at this stage δ(q) is the existing formal constant `squarefreeDensity q`. The declaration `squarefreeDensity_one_ge_quarter` supplies δ(1) ≥ 1/4.

For a prime p not dividing q, squarefree integers counted by A_q(x) either avoid p or are uniquely p times a squarefree integer coprime to pq. Hence, exactly,

A_q(x) = A_{pq}(x) + A_{pq}(x/p).

Divide by x and let x tend to infinity. This gives δ(pq) = pδ(q)/(p+1). The coprimality condition is unchanged by replacing q with the product of its distinct prime divisors. Iterating the prime recurrence gives

δ(q)/δ(1) = ∏_{p|q} p/(p+1).

The normalization δ(1) cancels from the Pearson correlation and from every normalized quantum expectation and purity limit in the three elected statements. Neither the absolute evaluation δ(1) = 6/π² nor an infinite Euler product is needed to prove those statements. The absolute evaluation is now independently verified in §2.2.19.

To identify the coefficient of the restricted totient sum S_q(x), write c_q = φ(q)/q. Inclusion-exclusion over the divisors of q gives the count of integers coprime to q up to y as c_q y + O_q(1), and their sum as c_q y²/2 + O_q(y) for y ≥ 1. Expanding the squarefree indicator as Σ_{d²|m} μ(d) therefore gives, by absolute convergence and the O(x^(−1/2)) tail of Σ 1/d²,

A_q(x) = c_q x Σ_{gcd(d,q)=1} μ(d)/d² + O_q(√x),

where d runs over positive integers. Uniqueness of the limiting coefficient identifies this convergent series times c_q with the existing δ(q); no second density constant is required.

The divisor formula φ(m) = m Σ_{d|m} μ(d)/d gives the exact identity

S_q(x) = Σ_{d≤x, gcd(d,q)=1} μ(d) Σ_{k≤x/d, gcd(k,q)=1} k.

Apply the same coprimality sum estimate to the inner sum. The accumulated error is O_q(x Σ_{d≤x} 1/d) = O_q(x log(2x)); extending the absolutely convergent main-term series to infinity costs O_q(x). Thus

S_q(x) = δ(q)x²/2 + O_q(x log(2x)),    x ≥ 1.

This is the common-density lemma. In the formal development, prove the natural-cutoff forms first and obtain any real-argument forms using floors.

#### 2.2.2. An elementary bound on the nonresonant covariance

**Derivation; verified finite and limiting results in §§2.2.14–2.2.19.** Use the exact existing `empiricalModularCovariance_gcd_general` in [VarianceResearch.lean](../VarianceResearch.lean). Fix n ≥ 1 and consider a in (B,B+H] and b in (nB,n(B+H)] with b ≠ na. Their greatest common divisor g divides the nonzero integer b−na and hence g ≤ nH. For every such pair,

g² ≤ Σ_{1≤d≤nH, d|a, d|b} d²,

since the term d=g is present. The number of multiples of d in an interval of H consecutive integers is at most H/d+1. Consequently the sum of g² over the nonresonant pairs is at most

Σ_{1≤d≤nH} (H+d)(nH+d) ≤ 2n²(n+1)H³.

This avoids Jordan-totient inversion in the local argument. The subtraction of 1 in the covariance kernel cannot increase its absolute value beyond g²/(12ab); the resonant correction from 1/a² is O_n(B^(−2)) after normalization. Dividing by the denominators and window normalization yields O_n(H²/B²) for the nonresonant contribution. Taking the difference of the two existing squarefree counts at B+H and B supplies the resonant count with error O_n(√B).

The same argument for the diagonal windows gives limiting variance δ(1)/12, positive by the existing density bound. Thus the correlation limit uses only δ(n)/δ(1), with the factor μ(n)/n^(3/2). This recovers R(n) from §2.1.1 and removes any need for an absolute zeta-value calculation in M012.1. The normalized finite covariance, Möbius product identity, quantitative division and limiting correlation have been formalized in §§2.2.14–2.2.19.

#### 2.2.3. Finite period-sector compression and the coherence identity

**Mathematical derivation; formal verification pending.** Work in the period-sector basis of §2.1.1. Its identification with the actual cyclic Fourier projection and Chinese remainder tensor decomposition remains a formal obligation; it must not be replaced by an assumed state model.

For a prime p, the sum of all p^k-th roots of unity minus the sum of all p^(k−1)-th roots is the sum of primitive p^k-th roots. The geometric-series identity therefore gives 1 for the period-one sector, −1 for k=1 and 0 for k≥2. Write t_p(k) for these three values, which equal μ(p^k). The expectation of U_p on the normalized sector vector |k⟩_p equals t_p(k)/φ(p^k); off-diagonal entries between distinct period sectors vanish. The diagonal compression of the local translation observable follows directly.

In the cutoff state's expansion, the product observable O(n,B) selects local exponents k ≥ v_p(n) on every p dividing n. Its expectation is computed by multiplying the sector weights by the corresponding t_p(k)/φ(p^k). If n is not squarefree all terms vanish; otherwise precisely k=1 on the selected primes contributes. Multiplying the remaining weights yields the finite expression μ(n)S_n(B/n)/D(B).

The transition K_{p,e} between sectors e and 0 has matrix element t_p(e)/φ(p^e). In the expectation of the product transition the two nonzero cutoff coefficients are indexed by m and nm with gcd(m,n)=1 and nm≤B. Their product is √φ(n)φ(m)/D(B). Multiplying by the transition factors and taking the real Hermitian part gives μ(n)S_n(B/n)/(√φ(n)D(B)). In particular, the two elected observables satisfy the exact relation

⟨O(n,B)⟩_B = √φ(n) · ⟨C(n,B)⟩_B,    2 ≤ n ≤ B.

This eliminates a second asymptotic argument for M012.3. The remaining distinct content is the construction and norm bound for the actual off-diagonal observable and the vanishing under complete product Fourier dephasing. The transition changes a positive period exponent to zero, so all diagonal Fourier matrix elements vanish. The exact relation does not by itself witness entanglement.

#### 2.2.4. One-dimensional purity formula and a quantitative refinement

**Mathematical derivation; formal verification pending.** The amplitudes of the p-register and its complement in the period-sector basis can be viewed as a rectangular real matrix with entries √(φ(p^k)φ(m)/D(B)) when gcd(m,p)=1 and p^k m≤B, and zero otherwise. The reduced matrix is the product of this matrix with its transpose (the amplitudes are real). This gives the reduced entries proposed in §2.1.3 without a general quantum information library, once the finite basis identification is proved.

For j≥0 define w_p(0)=1 and w_p(j)=p^(2j)−p^(2j−2) for j≥1. Grouping the squared reduced entries by j=max(k,l), the elementary identity Σ_{k=0}^j φ(p^k)=p^j gives the exact finite purity formula

Tr(ϱ_{p,B}²) = Σ_{0≤j≤E_p(B)} w_p(j) [S_p(B/p^j)/D(B)]².

There is only one scalar summation. The common-density lemma and positivity of δ(1) imply D(B) ≥ c B² for some fixed c>0 and all sufficiently large B. Also S_p(x) ≤ x² for x≥1 and S_p(x)=0 for 0≤x<1. Hence S_p(B/p^j)/D(B) is at most c^(−1)p^(−2j) for every index, after extending with zero beyond E_p(B). The summand has a geometric majorant proportional to p^(−2j). Its fixed-index limit uses

lim_{B→∞} S_p(B/p^j)/D(B) = [p/(p+1)] p^(−2j).

The limit of the purity is consequently [p/(p+1)]² times Σ_{j≥0} w_p(j)p^(−4j) = [p/(p+1)]²(1+1/p²). This proves the claimed scalar purity reduction by an ordinary convergent geometric series.

A further supporting quantitative estimate follows from the same argument. For j≤E_p(B), the common-density estimate gives

S_p(B/p^j)/D(B) = [p/(p+1)]p^(−2j) + O_p(p^(−j) log(2B)/B),

uniformly in j for sufficiently large B. Both the finite ratio and its limit are O_p(p^(−2j)), so after squaring, multiplying by w_p(j) and summing, the error is bounded by O_p(log(2B)/B) times a convergent geometric sum of p^(−j). The omitted geometric tail j>E_p(B) is O_p(B^(−2)). Thus the scalar calculation also yields the prospective verification target

E(p,B) = 2p/(p+1)² + O_p(log(2B)/B).

This refinement is a supporting estimate, not an additional elected principal theorem. The algebraic connection between the purity formula and the actual normalized cyclic-register state, and all finite and asymptotic estimates, still require Lean verification.

#### 2.2.5. Assessment of the reductions

The common-density argument, nonresonant divisor bound, exact relation between the two observables and one-dimensional purity formula give a short shared proof architecture. The main formalization risk is the faithful finite Fourier/Chinese remainder realization, not a general theory of quantum mechanics. A further mathematical simplification of that realization and its tensor/partial-trace bridge is recommended before implementing the three elected statements. No new formal declaration or verification run is claimed. The previously identified literature remains relevant; in particular Planat and Rosu's [2002 work on Ramanujan sums and low-frequency noise](https://doi.org/10.1103/PhysRevE.66.056128) makes comparison with classical correlation and noise literature necessary as well as comparison with quantum phase literature. The novelty of the specific three-theorem correspondence remains to be assessed.

#### 2.2.6. A residue-basis realization of the primitive projections

**Mathematical derivation; formal verification pending.** The finite Fourier realization required in §2.2.3 can be reduced to real matrices of congruence indicators. For an integer N≥1, use the cyclic register with residue indices x,y in {0,…,N−1}, the standard inner product, localized basis vectors |x⟩, and translation T_N|x⟩=|x+1 mod N⟩. For a positive divisor d of N, define

E_{N,d}(x,y) = (d/N) · 1_{x≡y mod d}.

Equivalently E_{N,d} = (d/N) Σ_{0≤j<N/d} T_N^(jd), since the multiples of d enumerate the subgroup of shifts preserving each residue class modulo d. Every such class has exactly N/d elements. The matrix is real symmetric and idempotent: in the product of two copies, the intermediate residue must be in the same class as both endpoints, giving either N/d equal summands or none. It averages a vector separately over each residue class, so its range is exactly the subspace fixed by T_N^d. For d dividing e dividing N, E_{N,d}E_{N,e}=E_{N,d}=E_{N,e}E_{N,d}; this follows by counting the members of a class modulo e inside a class modulo d. Each E_{N,d} commutes with T_N.

For N=p^h with p prime, let F_{p,0}=E_{N,1}, and for 1≤k≤h let F_{p,k}=E_{N,p^k}−E_{N,p^(k−1)}. These are pairwise orthogonal self-adjoint idempotents with sum I, by the nested-projection identity and telescoping. They are exactly the elected primitive-period projections P_{p,k}: for an eigenvector of T_N of eigenvalue λ, the finite averaging formula acts by 1 if λ^d=1 and 0 otherwise (use λ^N=1 and a finite geometric sum). Thus the difference selects precisely eigenvalues of order p^k. One may prove this compatibility via an elementary eigenvector argument and the finite-dimensional spectral theorem, or the explicit orthonormal cyclic characters and their finite geometric orthogonality. The calculation of every matrix element below requires neither a general discrete Fourier transform library nor a Ramanujan-sum theorem; the equivalence to the specified spectral construction is still a required proof.

Write u_{p,k}=F_{p,k}|0⟩ for the unnormalized projected localized residue-zero vector, and v_{p,k}=u_{p,k}/‖u_{p,k}‖. The residue-zero diagonal of E_{N,d} equals d/N. By self-adjointness and idempotence,

‖u_{p,k}‖² = ⟨0|F_{p,k}|0⟩ = φ(p^k)/N.

For the translation expectation, (T_NE_{N,d})(0,0) equals E_{N,d}(N−1,0) = (d/N)1_{d|1}; this holds also for N=1 with the unique residue. Commutation with T_N and idempotence give ⟨u_{p,k},T_Nu_{p,k}⟩=⟨0|T_NF_{p,k}|0⟩. Subtract the consecutive averaging matrices: the answer is 1/N for k=0, −1/N for k=1, and 0 for k≥2. In particular

⟨v_{p,k},T_Nv_{p,k}⟩ = μ(p^k)/φ(p^k).

It is real and is unchanged for U_p=(T_N+T_N†)/2. Different primitive-period sectors are orthogonal and preserved by T_N, hence all cross-sector matrix elements vanish. For k≥2 the projected normalized vector is orthogonal to its translate. This derives the required local Möbius factor from congruence averaging rather than prescribing it as a matrix entry. The quantum model is still the specified coherent state, not a physical-origin claim.

#### 2.2.7. Chinese remainder factorization and finite coefficient arrays

**Mathematical derivation; formal verification pending.** For L=L_B, the Chinese remainder bijection identifies residue indices modulo L with tuples of local residues modulo N_p=p^{E_p(B)}. Its permutation of the orthonormal residue basis is a unitary identification of the cyclic register with the product-index register. It sends T_L to the product of the local translations and the localized vector |0⟩ to the product of localized zero vectors. If d divides L, write d_p=p^{v_p(d)}. Under the same identification, the entry of E_{L,d} from §2.2.6 factors exactly as

(d/L)1_{x≡y mod d} = ∏_{p≤B} [(d_p/N_p)1_{x_p≡y_p mod d_p}].

Consequently the fixed-period projections factor. The product projection ⊗_{p≤B}F_{p,v_p(d)} is the primitive-period projection P_d from §2.1.1: on a product of local translation eigenvectors the order of the product eigenvalue is the product of the local orders, because they are powers of distinct primes. Alternatively, the factorization of E_{L,d}, followed by expansion of each local nested sum, gives E_{L,d}=Σ_{a|d} ⊗_p F_{p,v_p(a)}. The summands are orthogonal; uniqueness of the decomposition by exact periods follows by induction on divisors. This latter argument does not require the eigenvectors in the factorization calculation.

It follows that P_d|0⟩ is the product of u_{p,v_p(d)} and has norm squared φ(d)/L. Distinct d give orthogonal vectors. Hence the squared norm of P_{≤B}|0⟩ is exactly D(B)/L, and its normalized expansion is precisely the elected coefficient array with entries √(φ(d)/D(B)) for d≤B. This also establishes the success probability D(B)/L of the specified coherent postselection on the localized initial state. No implementation efficiency is inferred from this probability.

For a bipartition of the prime set, group the product-index basis into two indices. If V and W are the matrices whose columns are the orthonormal local sector vectors (or products of those vectors in each group), and A is the finite matrix of amplitudes in that sector basis, then the actual residue-basis amplitudes are VA W^T, where T denotes transpose. The reduced density matrix is obtained by summing the products of amplitudes with conjugated amplitudes over the complementary index. Orthogonality of the columns of W gives V(AA†)V†. Orthogonality of the columns of V then gives its purity as Tr((AA†)²), equivalently the sum of squared absolute values of the entries of AA†. Thus ordinary finite sums establish the partial-trace formula and its invariance under the isometric embedding. No general partial-trace or quantum-information library is necessary, and the sector matrix must not be used without the faithful embedding. The finite nonseparability argument in §2.1.3 is likewise the rank-one criterion for the actual pure state's bipartite coefficient matrix, applied to the nonzero minor in the orthonormal sector basis.

The same coordinate realization supplies norm bounds for the elected observables: translations preserve norms, their Hermitian averages are contractions, orthogonal projections are contractions, and the norm of |v⟩⟨w| for normalized vectors is at most one by Cauchy–Schwarz. Local contractions acting on distinct product coordinates remain contractions by summing squared norms over the unchanged coordinates. The norm bounds for O, K and the Hermitian part C follow. All these statements have finite matrix proofs; complex coefficients are allowed for the quantum register even though the constructed projections and amplitudes are real.

#### 2.2.8. A stronger dephasing statement using only period sectors

**Mathematical derivation; formal verification pending.** The observable C(n,B), for 2≤n≤B, is already sensitive to dephasing in the coarser decomposition by exact global period, not only complete dephasing in the product Fourier basis.

Write K=K(n,B) as in §2.1.4. The local sector preservation by U_p implies that its rank-one transition K_{p,e} vanishes on all sectors except e and has range in sector 0. Thus K sends a global period sector indexed by a=nm with gcd(m,n)=1 into the sector indexed by m, and is zero on sectors whose selected exponents are not the required exponents. Since n>1, the source and target periods differ. Therefore P_d K P_d=0 for every divisor d of L, and the same is true of its adjoint and their Hermitian average C.

For any density matrix ϱ, define the exact-period dephasing map Δ(ϱ)=Σ_{d|L} P_dϱP_d. Finite trace cyclicity gives Tr(C Δ(ϱ))=0. Complete dephasing in any orthonormal basis adapted to the period sectors, in particular the product Fourier eigenbasis, also gives zero. By contrast O preserves each period sector and commutes with each P_d, so Tr(O Δ(ϱ))=Tr(Oϱ). The same holds for complete product Fourier dephasing because O is diagonal there. The exact-period dephasing may retain coherence within a sector and need not produce a separable state; the fully Fourier-dephased mixture in the elected model is separable. These are distinct operations.

For the actual coherent cutoff state, the finite identity in §2.2.3 gives a nonzero C expectation for every squarefree n≥2 and B≥n (S_n(B/n)≥φ(1)=1). This separates that coherent preparation from its period-dephased counterpart already at finite cutoff. It does not assert an entanglement witness against arbitrary separable states. The elected complete-dephasing claim follows from the same zero-block calculation, without having to compute any Fourier eigenvectors.

#### 2.2.9. Direct transfer of the existing density coefficient to the totient sum

**Mathematical derivation; formal verification pending.** A shorter proof of the common-density lemma in §2.2.1 uses precisely the finite density coefficient and the tail bound already formalized in [VarianceResearch.lean](../VarianceResearch.lean). It avoids a second convergent series and the uniqueness comparison of asymptotic coefficients.

For positive integers q,X, expand the totient formula and the coprimality indicator over divisors. With ℓ=lcm(d,e) and t=⌊X/ℓ⌋, the exact finite identity is

S_q(X) = Σ_{1≤d≤X} Σ_{e|q} μ(d)μ(e) · (ℓ/d) · t(t+1)/2.

Indeed, the totient summand for m divisible by d is μ(d)m/d, the indicator of gcd(m,q)=1 is Σ_{e|gcd(m,q)}μ(e), and the admissible m for fixed d,e are exactly ℓ,2ℓ,…,tℓ. For y=X/ℓ and t=⌊y⌋, the elementary inequality |t(t+1)−y²|≤2y holds also when y<1. Hence the inner summand without the Möbius factors differs from X²/(2dℓ) by at most X/d. Summing absolute errors costs at most X·τ(q) Σ_{d≤X}1/d, where τ(q) is the number of positive divisors of q.

If μ(e)≠0, e is squarefree; therefore gcd(d²,e)=gcd(d,e), so lcm(d²,e)=d·lcm(d,e) for positive d. When μ(e)=0 both weighted expressions vanish. Thus the main coefficient is exactly

Σ_{1≤d≤X} Σ_{e|q} μ(d)μ(e)/lcm(d²,e) = squarefreeDensityPartial X q.

The existing `squarefreeDensity_sub_partial_abs_le` bounds its difference from `squarefreeDensity q` by τ(q)/X. Combining the estimates yields the explicit natural-cutoff inequality

|S_q(X) − δ(q)X²/2| ≤ X τ(q) (1/2 + Σ_{1≤d≤X}1/d),    X≥1.

The harmonic sum is at most 1+log X. For real arguments x≥1, replace x by its integer floor and use |x²−⌊x⌋²|≤2x to retain O_q(x log(2x)). This directly reuses the established density coefficient, its tail bound and the same divisor-expansion pattern as `coprimeSquarefreeCount_eq_double_floor`. The finite lcm identity for squarefree e, the totient divisor expansion, the finite sum of multiples and the stated elementary error inequality remain to be formalized. The prime recurrence and positive normalization in §2.2.1 are still used for the relative density.

#### 2.2.10. Assessment before formal development

The faithful quantum realization now has a route through congruence matrices, orthogonal projections and finite product-index arrays. The central local expectation is obtained by one diagonal entry and one translated entry of an averaging projection; the Chinese remainder factorization is an entrywise congruence identity. The stronger dephasing result follows from a zero-block identity. The totient estimate directly reuses the existing partial density and tail. These are mathematical proof reductions, not newly checked Lean declarations.

Recommended next step: start a bounded formal-development phase with the arithmetic foundation (direct totient transfer, relative density and local covariance estimate), followed by the finite residue-projection lemmas and their faithful period-sector identification. Retain the three elected statements, including the actual quantum preparation, observable definitions and interpretation of the reduced purity; do not replace them with scalar surrogate identities without proving the equivalence. Use the already derived geometric purity sum and finite coherence relation after those foundations are in place. The absolute density evaluation δ(1)=6/π² is a supporting normalization specified in the original plan; it may be verified separately, but the principal three identities and their rates use only the relative density and its positivity. Formal complexity, exact library support and novelty are not yet verified. No new proof hole, axiom, verification run or external claim is introduced here.

#### 2.2.11. First formal arithmetic foundations (verified)

The first source module, [ArithmeticQuantumResearch.lean](../ArithmeticQuantumResearch.lean), starts the elected formal development in namespace `TruncatedSieveFlux.ArithmeticQuantum`. It contains proof scripts for the endpoint difference estimate `windowCount_sub_density_le`, the positive normalization `density_one_pos`, the real and integer-quotient triangular errors `triangular_error` and `quotient_triangular_error`, the weighted common-multiple error `weighted_quotient_triangular_error`, and the transferred density tail `quadratic_density_tail_le`. These are supporting lemmas for §2.2.2 and §2.2.9, not the restricted totient theorem or any of the three elected principal statements. They have been integrated into the Lake source inventory, the complete build and kernel replay workflow; these six declarations compiled and passed kernel replay in the pinned toolchain, together with the repository integrity and proof-hole checks. See the verification evidence in Chapter 4. No independent Comparator was run. The next arithmetic obligations are the finite restricted totient expansion, the squarefree least-common-multiple identity, aggregation of the weighted errors, and the relative density recurrence.

#### 2.2.12. Common-density estimate (verified)

The arithmetic module now contains the independently defined restricted totient sum `restrictedTotientSum`, the ordinary Möbius inversion for the totient, the squarefree least-common-multiple coefficient identity, and the finite triangular formula for sums of multiples. The declarations `restrictedTotientSum_eq_double`, `restrictedTotientSum_sub_partial_le` and `restrictedTotientSum_sub_density_le` establish the exact double inclusion-exclusion, the summed finite error, and the density-tail transfer in §2.2.9. Their statements use the actual Euler totient and the existing squarefree density; no additional premise identifying the two coefficients is introduced. They passed the pinned Lean build and kernel replay at the revision recorded in Chapter 4. In particular the explicit harmonic error inequality in §2.2.9 is an acquired supporting result, not a principal M012 theorem. The relative density and local covariance results have since been verified; the harmonic-to-log bound and quantum ratio asymptotics remain open.

#### 2.2.13. Relative density (verified)

The new proof scripts use the actual cardinality interpretation of the existing squarefree count, exposed by `coprimeSquarefreeCount_one_eq_card` in [VarianceResearch.lean](../VarianceResearch.lean). They implement the prime split of §2.2.1 using multiplication and division by a prime as inverse finite bijections. The proposed declarations `density_prime_recurrence`, `density_mul_prime_of_dvd`, `density_eq_prime_product` and `density_ratio_eq_prime_product` in [ArithmeticQuantumResearch.lean](../ArithmeticQuantumResearch.lean) compare the existing square-root count estimates at cutoffs proportional to k², then use induction on the positive modulus. This avoids any infinite Euler product or evaluation of the absolute density. The declarations passed the pinned Lean build and kernel replay at the revision recorded in Chapter 4. In particular the finite prime-product formula for δ(q)/δ(1) is an acquired supporting result. The elected statements and their assumptions are unchanged.

#### 2.2.14. Local covariance: first formal reduction (verified)

The new scripts in [ArithmeticQuantumResearch.lean](../ArithmeticQuantumResearch.lean) define the local window and the empirical cross moment of its centered modular signal independently of the GCD kernel. The proposed declaration `localCrossMoment_eq_kernel_sum` transfers the existing complete-period kernel to arbitrary pairs of local windows. The declarations `resonant_moebius_product` and `localKernel_resonance` implement the exact sign and kernel identities on b=na. The declarations `nonresonant_gcd_le`, `localWindow_multiples_card`, `localWindow_multiples_card_le` and `abs_signed_localKernel_le` supply the arithmetic bounds for the nonresonant contribution in §2.2.2. These declarations passed the pinned Lean build and kernel replay at the revision recorded in Chapter 4. The subsequent verified declarations in §§2.2.15–2.2.19 complete the aggregation, cutoff-increment identity, normalization and limiting correlation. No quantum theorem is yet claimed.

#### 2.2.15. Aggregating the resonance and nonresonance contributions (verified)

New proof scripts in [ArithmeticQuantumResearch.lean](../ArithmeticQuantumResearch.lean) implement the finite cubic bound of §2.2.2. The declaration `offResonanceGcdMass_le` bounds the sum of squared GCDs away from b=na by 2n²(n+1)H³, using only the two multiple counts and the existing pointwise GCD bound. The declaration `localCrossMoment_eq_resonance_add_off` splits the actual empirical cross moment exactly; `resonanceMoment_sub_count_le` estimates its resonant correction by H/(12nB²). The combined proposed declaration `localCrossMoment_sub_count_le` therefore bounds the absolute difference from μ(n)·windowCount(B,H,n)/(12n) by [H+2n²(n+1)H³]/(12nB²), for positive B,n and a positive common period. This is the finite unnormalized covariance bound against the exact squarefree window count, not yet the Pearson correlation limit. These declarations passed the pinned Lean build and kernel replay at the revision recorded in Chapter 4. These subsequent steps are verified in §§2.2.16–2.2.19.

#### 2.2.16. Density substitution and normalized covariance (verified)

New scripts establish the exact centered cutoff difference and the full-period fractional-part increment, substitute the established squarefree density into the aggregate estimate, and divide by H√n. The proposed declaration `normalizedLocalCovariance_sub_coefficient_le` compares the actual normalized covariance with μ(n)δ(n)/(12n√n) using the explicit nonnegative error `normalizedLocalError`. The proposed `pearson_error_of_covariance_bounds` is a general finite estimate for two variances near the same positive limit, with positivity included in its conclusion. These declarations passed the pinned Lean build and kernel replay at the revision recorded in Chapter 4. The subsequent verified application to the two scaled variances and prime-product coefficient is recorded in §§2.2.17–2.2.19.

#### 2.2.17. Finite classical correlation and rate majorant (verified)

The proposed declaration `localCovarianceCoefficient_ratio` identifies the ratio of the covariance coefficients with μ(n)/(√n·∏(p+1)), using the established relative density and the squarefree prime-factor product. The proposed `localCorrelation_sub_coefficient_le` applies the verified Pearson lemma to the two actual scaled window variances, yielding their strict positivity and an explicit error whenever the common variance error is at most half the positive limiting variance. The proposed `normalizedLocalError_le_rate` bounds the normalized covariance error by a fixed modulus-dependent constant times B⁻²+H²/B²+√B/H for 1≤H≤B. These declarations passed the pinned Lean build and kernel replay at the revision recorded in Chapter 4. The scaled variance errors and limiting rates are verified in §§2.2.18–2.2.19. No quantum theorem is yet claimed.

#### 2.2.18. Mesoscopic limit and selected floor window (verified)

The proposed declarations `localRate_scaled_le` and `localVarianceError_le_rate` bound both variance errors by four times the base rate. The proposed `localCorrelation_sub_coefficient_le_rate` gives a finite modulus-dependent Pearson constant and explicit positivity condition. The proposed `localCorrelation_tendsto_of_rate` establishes convergence whenever the rate tends to zero, with eventually positive windows no larger than B and an actual complete period supplied by a factorial. The proposed `optimalLocalWindow_rate`, `optimalLocalCorrelation_error_le` and `optimalLocalCorrelation_tendsto` specialize to the elected natural floor of B^(5/6), including the explicit B^(-1/3) bound. These declarations passed the pinned Lean build and kernel replay at the revision recorded in Chapter 4. The general scale-ratio regime and absolute variance evaluation are verified in §2.2.19; no quantum theorem is yet claimed.

#### 2.2.19. General mesoscopic corollaries and absolute normalization (verified)

New proof scripts derive the full two-ratio mesoscopic convergence from the verified rate theorem, establish convergence of both normalized variances, remove the finite small-error premise eventually for the elected floor window, and show that the classical correlation is independent of the complete sampling period. A separate supporting declaration in [VarianceResearch.lean](../VarianceResearch.lean) connects the existing squarefree density series at modulus one to the reciprocal of the zeta value at 2, using Mathlib's L-series identity and evaluation; the resulting proposed absolute normalization is δ(1)=6/π² and the common normalized variance coefficient is 1/(2π²). None of the previously verified relative-density or correlation results depends on this evaluation. These corollaries passed the pinned Lean build, kernel replay and repository checks at the revision recorded in Chapter 4. After classical consolidation, the remaining substantive work concerns the independently defined quantum preparation, projections, observables and reduced purity. The three elected AQC statements are not yet established.

#### 2.2.20. Consolidated acquired classical statements

**Verified supporting results for M012, not a promotion or an independent Comparator result.** The exact source revision is [8e3d70d](https://github.com/alexodas/TruncatedSieveFlux/commit/8e3d70d4dc0618f5e7d41e1992627e8e0c177aa5), with successful [run 50095797354](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50095797354). All declarations of [ArithmeticQuantumResearch.lean](../ArithmeticQuantumResearch.lean), namespace `TruncatedSieveFlux.ArithmeticQuantum`, and the supporting [VarianceResearch.lean](../VarianceResearch.lean) passed the pinned build and kernel replay. Chapter 4 records verification evidence. No quantum correspondence, novelty assessment or external registration is claimed.

**Common density and the finite restricted totient estimate.** For positive integer q, let A_q(X) count positive squarefree integers at most integer X coprime to q, let τ(q) be the number of positive divisors of q, and let S_q(X) sum Euler's totient over the positive integers at most X coprime to q. For positive X and B, and integer H≥0, the established density δ(q) satisfies

δ(q) = (6/π²) ∏_{p|q} p/(p+1),

|A_q(X) − Xδ(q)| ≤ 4⌊√X⌋τ(q),

|A_q(B+H) − A_q(B) − Hδ(q)| ≤ 4(⌊√(B+H)⌋+⌊√B⌋)τ(q),

|S_q(X) − δ(q)X²/2| ≤ Xτ(q)(1/2+Σ_{1≤d≤X} 1/d).

The finite estimate for S_q uses exactly the same density, not a new constant. Its exact double sum and the relative density recurrence are in §§2.2.9, 2.2.12–2.2.13. Source declarations: `windowCount_sub_density_le`, `density_one_pos`, `restrictedTotientSum_eq_double`, `restrictedTotientSum_sub_partial_le`, `restrictedTotientSum_sub_density_le`, `squarefreeCount_prime_split`, `density_prime_recurrence`, `density_mul_prime_of_dvd`, `density_eq_prime_product`, `density_ratio_eq_prime_product`, and `TruncatedSieveFlux.squarefreeDensity_one_eq_six_div_pi_sq`. The conversion of the harmonic sum to a logarithm and the subsequent quantum ratio estimates are not yet checked.

**Finite local covariance.** For positive B,n,T and integer H≥0 let W=(B,B+H]∩ℕ and V=(nB,n(B+H)]∩ℕ. Require every denominator in W and V to divide the positive sampling period T. Write Y_W(m)=Σ_{a∈W} μ(a) f_a(m) and Y_V analogously, with f_a as in §2.1.1. Define Q as the mean of Y_W(m)Y_V(m) over 0≤m<T. Each window signal is exactly a difference of empirically centered cutoff errors; its empirical mean is zero by the centering definition and linearity of the finite sum (a standalone zero-mean wrapper can be added in the final statement audit).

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

#### 2.2.21. Quantum brainstorming: binary CRT and exact-period projectors

**Mathematical derivation and proposed formal architecture; not yet verified.** Retain the actual cyclic Hilbert register of §2.1.1. Rather than starting with a general tensor-product or spectral-functional-calculus library, work with complex coordinate vectors on finite residue sets and ordinary conjugate-transpose matrices. A product-index coordinate space with its standard inner product is the Hilbert tensor product of its finite coordinate spaces, by the identification of tensor products of basis vectors with basis vectors indexed by tuples. Prove this identification, not merely a scalar calculation on a prescribed coefficient array.

For a positive integer N and d|N, use the congruence projector E_{N,d} of §2.2.6. An especially useful starting identity is

E_{N,d} = (d/N) Σ_{0≤j<N/d} T_N^(jd).

Indeed the entry at (x,y) is d/N precisely if x−y is a multiple of d in the cyclic register. The finite subgroup average is self-adjoint and idempotent and fixes exactly the vectors fixed by T_N^d. For prime-power N=p^h, the projectors E_k=E_{N,p^k}, 0≤k≤h, are nested, E_j E_k=E_min(j,k). Put F_0=E_0 and F_k=E_k−E_{k−1} for k≥1. They are mutually orthogonal self-adjoint idempotents with sum I. In particular no appeal to an infinite spectral theory is needed.

To certify their exact spectral meaning, let v be an eigenvector of the cyclic translation with eigenvalue λ. The finite geometric sum gives E_k v=v if λ^(p^k)=1 and zero otherwise (λ^N=1 since T_N^N=I). Thus F_k acts as the indicator of eigenvalue order p^k. Supply the finite spectral spanning justification, either by the explicit orthonormal cyclic characters or by diagonalization of the finite unitary shift. Do not equate rank with a prescribed totient multiplicity without proof.

For coprime positive N,M, the binary CRT residue bijection x↦(x mod N,x mod M) is a permutation of the orthonormal basis. It conjugates T_{NM} to T_N⊗T_M and maps the localized zero vector to the product of the two localized zeros. For a|N and b|M, the congruence indicator factors, so E_{NM,ab}=E_{N,a}⊗E_{M,b} under that permutation. Iterate binary CRT on the finite prime factorization of L_B; this avoids proving a general dependent tensor-product theorem in one step. The products of the F_k form a complete orthogonal decomposition. Their labels are d=∏p^k, and since the local eigenvalue orders are coprime, the product eigenvalue has order d. This proves their equality with the required P_d, not merely a compatible family of projections.

A complementary rank check follows directly from diagonals: Tr(E_k)=p^k, hence Tr(F_k)=φ(p^k), including k=0. Also ⟨0|F_k|0⟩=φ(p^k)/N. The product construction then gives Tr(P_d)=φ(d) and ‖P_d|0⟩‖²=φ(d)/L_B. Since the sectors are orthogonal, the postselection success probability is D(B)/L_B>0 and the normalized state has exactly the coefficients in §2.1.1. All these statements are proof targets; in particular the state must be derived from the projection and not defined by the desired coefficients.

#### 2.2.22. Quantum brainstorming: compression without an invariance assumption

**Mathematical derivation; formal verification pending.** Write w_{p,k}=F_k|0⟩/√(φ(p^k)/N) for the normalized sector vector. The translated diagonal entry of E_k is p^k/N if p^k divides 1, and zero otherwise. Since F_k commutes with T_p, this yields ⟨w_{p,k},T_p w_{p,k}⟩=μ(p^k)/φ(p^k); off-diagonal entries between different k vanish by orthogonality. The same holds for U_p=(T_p+T_p†)/2, because the diagonal value is real. In particular Tr(T_p F_k)=μ(p^k), obtained by summing the same translated diagonal over all residues.

Let J_p be the isometric embedding of the abstract sector coordinate basis into the physical register, with columns w_{p,k}. Use matrix compression J_p† A J_p for each local operator A. For the threshold operator P_{p,≥e}U_p its compression is diagonal, with entries 1_{k≥e} μ(p^k)/φ(p^k). For K_{p,e}=|w_{p,0}⟩⟨w_{p,e}|U_p, the compression has only the (0,e) entry, equal to μ(p^e)/φ(p^e). Crucially, a one-dimensional sector vector need not be invariant under T_p or U_p: compression computes expectations of prepared vectors and must not be used to replace the physical operator by an alleged restriction. Norm and self-adjointness claims are proved on the full physical register. Each U_p has norm at most one by the triangle inequality and unitarity, the threshold is an orthogonal projector commuting with U_p, and the rank-one transition has norm at most one. Tensor products of contractions are contractions by repeated finite coordinate norm sums; taking the Hermitian part preserves that bound.

The global isometry J is the product of the J_p under CRT. If the physical state is Jc, where c is its derived cutoff coefficient vector, its expectation of A is c†(J†AJ)c. Expand products of local operators entrywise, using the factorization of finite sums rather than a general tensor operator calculus. In the diagonal observable only k=1 survives on selected primes with e=1; if any e≥2 all terms vanish. In the transition observable the only matched labels are (m,nm), with gcd(m,n)=1 and nm≤B. The matrix entries therefore yield exactly the two identities of §§2.1.2 and 2.1.4 and their proportionality. This is an independent operator computation, not a construction based on the already known R(n).

The transition maps global period nm to m on its support (and is zero on sectors whose selected exponents do not match). Thus P_d C P_d=0 for n≥2 on the full register, not merely on the compressed state. Dephasing by exact global period kills its expectation, and complete Fourier dephasing follows because each Fourier basis vector belongs to one period sector. In contrast O preserves all period blocks and is diagonal in the product Fourier basis. These observations distinguish the coherent cutoff preparation from its dephased version, but do not make C a universal entanglement witness.

#### 2.2.23. Quantum brainstorming: reduced states by rectangular coefficient matrices

**Mathematical derivation; formal verification pending.** For any nontrivial partition of the finite prime set into two groups, apply the binary CRT/product-coordinate identification with the two grouped registers. Let J_A,J_D be the isometric embeddings of their respective sector bases into their full registers. With coefficient matrix M in the grouped bases, the actual physical pure-state amplitude array is V=J_A M J_Dᵀ (transpose, not adjoint, because the two ket factors multiply). Define the partial trace by its standard coordinate formula: the reduced density matrix has entry Σ_y V(x,y)·conj(V(x',y)), namely VV†. From J_D†J_D=I it follows that VV†=J_A(MM†)J_A†. The trace is one, positivity follows from the quadratic form, and Tr((VV†)²)=Tr((MM†)²) by the isometry identities and cyclicity of finite trace. This proves that the reduced-state computation takes place in the actual Hilbert space, with zero weight on orthogonal directions, and avoids a general partial-trace API.

For the p-register, columns can be indexed by complementary periods m coprime to p, dividing the complementary register dimension; only m≤B contribute. The amplitude M(k,m)=√(φ(p^k)φ(m)/D(B)) for p^k m≤B is now derived, not assumed. Summing over m gives the exact entries in §2.1.3. Group the purity sum by max(k,l)=j, using Σ_{k≤j}φ(p^k)=p^j. This yields the one-dimensional shell formula of §2.2.4. The finite nonseparability assertion needs only the two-by-two minor: choose a prime from each side, take their largest powers a,b≤B, so a,b>√B and ab>B. The allowed entries (1,1),(a,1),(1,b) are strictly positive and (a,b) is zero. A product vector would give a rank-one amplitude array, so all such minors would vanish. Isometric compression of a product vector is again a product vector; thus this minor establishes nonseparability of the actual pure state, not just of an arbitrary auxiliary array.

#### 2.2.24. Quantum brainstorming: uniform ratio bounds and proof order

**Mathematical derivation; formal verification pending.** First finish the arithmetic estimate by bounding Σ_{1≤d≤X}1/d by 1+log X for X≥1, using the integral of the decreasing reciprocal or an equivalent finite harmonic estimate. Then D(B)=S_1(B)≥δ(1)B²/4 for sufficiently large B, from the verified error bound. For fixed q and integer j≥0, use X=⌊B/q^j⌋; if X=0 the sum vanishes. Since φ(m)≤m, S_q(X)≤X² for X≥1. Hence S_q(⌊B/q^j⌋)/D(B)≤(4/δ(1))q^(−2j) uniformly in j. At fixed j the ratio converges to [δ(q)/δ(1)]q^(−2j).

For the purity rate at fixed prime p, let r_j=S_p(⌊B/p^j⌋)/D(B) and a_j=[p/(p+1)]p^(−2j). For j with p^j≤B, the floor loss in the quadratic main term is at most 2B/p^j, so the common-density estimate and denominator error give |r_j−a_j|≤C_p p^(−j)log(2B)/B for a constant C_p independent of j and B sufficiently large. Combining this with r_j+a_j≤C'_p p^(−2j) bounds the difference of the squared ratios by C''_p p^(−3j)log(2B)/B. The shell weight is 1 at j=0 and p^(2j)−p^(2j−2) at j≥1. After multiplication, the error is bounded by a constant times p^(−j)log(2B)/B, a geometric sum. Beyond the largest p-power ≤B, the tail of the limiting purity is O_p(B⁻²), since p^(E+1)>B. This proves, at the mathematical derivation level, both convergence and the stronger rate without a moving-domain dominated-convergence formalization. Summing the limit yields purity (p²+1)/(p+1)² and entropy 2p/(p+1)².

Recommended implementation dependency order: (1) congruence projectors on a single finite cyclic register and local spectral interpretation; (2) binary CRT and the product-sector/state bridge; (3) physical contractions, compression and exact expectation/dephasing identities; (4) rectangular partial trace and the nonseparability minor; (5) harmonic bound, uniform totient ratios and geometric purity sum; (6) final comparison with the verified classical coefficient and rate. The scalar arithmetic lemmas can be proved independently in parallel with the register bridge. A separate quantum source module may be appropriate when definitions are stable; its inventory and kernel replay must be integrated before claiming verification.

**Assessment.** This route uses ordinary finite matrices, orthogonal projectors, isometries, finite sums and binary CRT. It avoids a large general quantum-information formalization while preserving the original state, physical operators, norms, spectral meanings and partial trace. The main formal risk is proving the global CRT/sector correspondence, including exact period labels and cutoff support. Start with the one-register case and test the bridge before developing the main quantum theorems. No new Lean proof or independent Comparator claim is made in this brainstorming cycle. The elected statements and their scope are unchanged.

#### 2.2.25. First formal quantum register and congruence projectors (verified)

**Verified.** [QuantumRegisterResearch.lean](../QuantumRegisterResearch.lean), namespace `TruncatedSieveFlux.QuantumRegister`, uses complex matrices indexed by Fin N in the physical residue basis. The cyclic translation is the permutation matrix of the inverse cyclic rotation (the inverse accounts for the precomposition convention). The proposed declarations `cyclicTranslation_conjTranspose_mul` and `cyclicTranslation_mul_conjTranspose` prove unitarity. The independent definition `congruenceProjector` has entries d/N on equal residue classes modulo d, zero elsewhere. The proposed `residueFiber_sum` counts the complete residue classes by finite blocks; `congruenceProjector_mul_of_dvd` and its reverse establish nesting for positive divisors d|e|N. Together with `congruenceProjector_selfAdjoint` and `congruenceProjector_idempotent` these give genuine orthogonal projectors, with the full modulus giving identity and trace d. The proposed difference-projector identities establish self-adjointness, idempotence, annihilation of the coarser projector, and trace e−d. No coefficient from the classical correlation occurs in these definitions.

This is the first step of §2.2.21. The connection to exact Fourier eigenvalue orders, the prime-power orthogonal resolution of identity, normalized projected residue vectors, and CRT factorization remain open. No spectral multiplicity, cutoff state expansion or quantum expectation is yet formally established. The new source is included in the Lake build and kernel replay workflow; these scripts passed the pinned build and kernel replay at the revision recorded in Chapter 4. The previously acquired classical proofs have not changed.

#### 2.2.26. Prime-power sectors and translated traces (verified)

**Verified.** The new declarations in [QuantumRegisterResearch.lean](../QuantumRegisterResearch.lean) compute left and right multiplication by the physical cyclic translation, show that congruence is preserved by simultaneous rotation, and establish commutation of the congruence projectors with the shift. The translated diagonal and trace are derived from the entry formula: for d dividing positive N, Tr(E_{N,d}T_N)=1 if d=1 and zero otherwise.

For a prime p and register dimension p^h, the definition `primeSector` uses E_{p^h,1} at k=0 and the difference E_{p^h,p^k}−E_{p^h,p^(k−1)} for k≥1. The proposed declarations `primeSector_selfAdjoint`, `primeSector_idempotent`, `primeSector_mul_of_ne`, `primeSector_resolution`, `primeSector_trace`, and `primeSector_commutes_translation` establish mutually orthogonal projections for 0≤k≤h, their sum I, totient traces and commutation with the shift. The proposed `primeSector_translation_trace` derives Tr(F_k T)=μ(p^k) from the physical translated diagonal, not an assumed Ramanujan identity. The precise spectral identification of each F_k with eigenvalue order p^k still requires a proof, as does the projected-ket normalization and CRT realization. These declarations passed the pinned Lean build, kernel replay and repository checks at the revision recorded in Chapter 4; §2.2.25 remains acquired.

#### 2.2.27. Fixed spaces and actual projected-ket matrix elements (verified)

**Verified.** The physical shift acts on residue coordinates by the inverse rotation. The new proposed `cyclicTranslation_pow_mulVec_residueIndex` proves its action for every natural power, and `congruenceProjector_fixed_iff` identifies the range of the orthogonal averaging projector E_{N,d} with the fixed space of T_N^d for positive d|N. The argument works in the actual residue basis: fixed vectors are constant on the residue fibers, and the averaging operator fixes such vectors. The proposed `congruenceProjector_mulVec_of_eigen` proves that on every physical translation eigenvector of eigenvalue λ, E_{N,d} acts as identity if λ^d=1 and zero otherwise. The sector version `primeSector_mulVec_of_eigen` gives the corresponding difference of indicators for consecutive prime powers. The remaining spectral bridge is to show that the eigenvectors span the register and identify their exact eigenvalue orders (or use the fixed-space characterization directly with the finite spectral theorem).

The proposed `projectedBasis_matrixElement` derives the sandwich identity for actual projected coordinate kets. For p prime, N=p^h, k≤h, and any localized coordinate ket |x⟩, the proposed `primeSector_projectedBasis_normSq` and `primeSector_projectedBasis_translation` give ⟨x|F_k†F_k|x⟩=φ(p^k)/N and ⟨x|F_k†T_N F_k|x⟩=μ(p^k)/N. Their quotient is the normalized expectation μ(p^k)/φ(p^k), in `primeSector_projectedBasis_expectation`. This calculation uses the physical operator rather than an assumed invariant one-dimensional sector. The explicit unit vector obtained by division by the positive square root of the squared norm, its orthogonality and the global CRT factorization are subsequent obligations. These declarations passed the pinned Lean build, kernel replay and repository checks at the revision recorded in Chapter 4. The results in §2.2.26 are acquired.

#### 2.2.28. Exact orders, explicit unit kets and binary CRT coordinates (verified)

**Verified.** The declaration `primeSector_mulVec_of_order` identifies the action on every translation eigenvector as the indicator of exact multiplicative eigenvalue order p^k. This uses the already verified fixed-space indicator and the elementary order-of-element theorem for prime powers. The separate spectral spanning justification remains to be formalized.

For N=p^h, p prime and k≤h, the definition `primeUnitKet` is the actual projection F_k|x⟩ divided by the positive real weight w_k=√(φ(p^k)/N), with |x⟩ a localized residue basis ket. The proposed `primeUnitKet_normalized`, `primeUnitKet_orthogonal`, `primeUnitKet_in_sector` and `primeUnitKet_translation` establish unit norm, orthogonality for different sectors, membership in the sector, and the physical translation expectation μ(p^k)/φ(p^k) on the explicit normalized ket. The coordinate pairing is the usual Hermitian inner product; no invariance of the individual normalized ket under T is assumed.

For positive coprime N,M, the proposed `crtCoordinates_bijective` and `crtEquiv` identify the physical residue basis of dimension NM with pairs of local residues via reduction modulo N and M. The proposed `crtCoordinates_rotate` intertwines the forward rotation with simultaneous local rotations. The proposed `congruenceProjector_crt` proves the entrywise tensor factorization of E_{NM,ab} for a|N, b|M and coprime a,b. These are the binary building blocks for the full CRT basis permutation, factorization of exact-period projectors and global cutoff state. The proof of the global tensor identification, spectral spanning, normalization of the global state and observable/partial trace calculations remain open. These declarations passed the pinned build, kernel replay and repository checks at the revision recorded in Chapter 4; §2.2.27 is acquired.

#### 2.2.29. Spectral spanning, physical CRT tensor identities and local compression (verified)

**Verified.** The declaration `cyclicTranslation_pow_dimension` establishes T_N^N=I for positive N from the verified coordinate shift formula. The physical linear endomorphism `cyclicEnd` is then annihilated by X^N−1, which is squarefree over ℂ. The proposed `cyclicEnd_isSemisimple` and `cyclicEnd_eigenspaces_span` use the finite-dimensional semisimple endomorphism theorem over an algebraically closed field, avoiding the need to reconstruct an explicit Fourier basis. The proposed `cyclicTranslation_eigen_order_dvd` shows that every nonzero eigenvector has eigenvalue order dividing N. Combined with the acquired order-indicator identity of §2.2.28 this supplies the spectral spanning justification for the prime-power projections. Orthogonality of eigenspaces of distinct eigenvalues also follows mathematically from the already verified unitarity; a dedicated formal wrapper for full Fourier dephasing remains open.

The proposed `cyclicTranslation_crt`, `ketPair_crt`, `cyclicTranslation_crt_kronecker` and `congruenceProjector_crt_kronecker` prove the binary physical tensor identities and the isometry of the actual residue basis permutation. The translation equality is derived from the verified CRT intertwining of rotations. The proposed `primeUnitKet_translation_offDiagonal` proves that different normalized local sector kets have zero translated matrix element, using orthogonality and commutation of the full projections. This complements the acquired diagonal expectation μ(p^k)/φ(p^k) and gives the local compression without assuming that each one-dimensional ket line is invariant. The proposed `primeSector_projectedBasis_sum` reconstructs a localized ket by summing its projected components.

Next: iterate CRT for the prime-power factorization of L_B; identify global exact-period projectors using coprime orders (or the equivalent divisibility resolution); prove the product of projected-ket weights and the cutoff-state normalization. Then establish physical tensor observable compressions and the finite correlation/coherence formulas, and derive the reduced density matrix and purity formula. These declarations passed the pinned build, kernel replay and repository checks at the revision recorded in Chapter 4; §2.2.28 is acquired.

#### 2.2.30. Finite-family CRT and the actual prime-factor register (verified)

**Verified.** For a finite index type and pairwise coprime positive dimensions n_i, the proposed `modEq_finset_prod` derives the simultaneous congruence criterion by finite induction; `finiteCRTCoordinates_bijective` combines it with Mathlib's finite-set Chinese remainder construction. The proposed `finiteCRTEquiv` is the actual basis permutation from Fin(∏ n_i) to the dependent product of Fin n_i, with no arbitrary coordinate identification. The proposed `ketPair_finiteCRT` preserves the full physical Hermitian pairing. The proposed `cyclicTranslation_finiteCRT` factors the physical shift entrywise into the product of all local shifts, and `congruenceProjector_finiteCRT` factors the physical averaging projector of modulus ∏ d_i into the local projectors for d_i|n_i and pairwise coprime d_i. The finite-family identities include the empty family.

The proposed `primeRegisterDim`, `primeRegisterDim_product` and `primeRegisterDim_pairwise` instantiate the construction with the actual prime factors of any positive N and their factorization exponents. The proposed `primeCRTEquiv` realizes Fin N as the tensor-coordinate basis indexed by all those prime-power registers, with coordinates given by ordinary residue reduction. Taking N=L_B will yield the physical global register once the cutoff arithmetic and exact-period projector identities are proved. The next steps are the L_B divisor/exponent correspondence, tensor products of exact local sectors, the global period projector indicator, product weights and the normalized truncated state, followed by the observable and partial trace formulas. These declarations passed the pinned build, kernel replay and repository checks at the revision recorded in Chapter 4. No global cutoff-state identity is claimed verified yet; §2.2.29 is acquired.

#### 2.2.31. Global sector projections and finite tensor algebra (verified)

**Verified.** The `tensorMatrix` represents the finite tensor product by its physical coordinate entries. The multiplication, adjoint, identity, zero-factor and trace identities, `tensorKet_pair` and `tensorMatrix_mulVec_product` follow by distributing the finite sums over the coordinate product. These are reusable for observable compression and partial trace calculations.

The bounded exponent tuples `SectorLabels N` enumerate one local label 0≤k_p≤v_p(N) per actual prime factor. The corresponding `sectorPeriod` is the product ∏p^k_p, which is positive and divides N. The `globalSector` is the product of the physical local projections transported back into Fin N using the acquired `primeCRTEquiv`. The `globalSector_selfAdjoint`, `globalSector_idempotent`, `globalSector_mul_of_ne` and `globalSector_resolution` give an orthogonal resolution of the original physical identity. The trace and projected-coordinate squared norm are respectively ∏φ(p^k_p) and (∏φ(p^k_p))/N. No classical correlation coefficient occurs in these definitions.

Next, identify these tensor sectors with exact global eigenvalue orders (via the cumulative congruence projector identity or a direct product-eigenbasis argument); prove the bijection with divisors, the totient product formula and the L_B cutoff divisor correspondence. Then sum the actual projected coordinate kets over sectorPeriod≤B, establish the squared norm D(B)/L_B, and derive the normalized tensor-ket expansion. These declarations passed the pinned Lean build, kernel replay and repository checks at the revision recorded in Chapter 4; §2.2.30 is acquired.

#### 2.2.32. Arithmetic period labels and totient weights (verified)

**Verified.** For positive physical dimension N and bounded labels k=(k_p) indexed by prime divisors p of N, let d(k)=∏p^k_p, with 0≤k_p≤v_p(N). Here v_p is the exponent in the prime factorization. The `sectorPeriod_factorization` recovers v_p(d(k))=k_p by taking the factorization of the finite product: all other prime-power factors have exponent zero at p. The `sectorPeriod_injective` follows, and `sectorPeriod_exists_of_dvd` constructs labels for any divisor d of N from its factorization, using v_p(d)≤v_p(N) and zero exponents outside the prime support of N. The `sectorPeriodEquiv` and its application identity realize the bijection with the positive divisors of N, including N=1 and its empty label tuple.

The local factors are pairwise coprime, including factors equal to one. The `sectorPeriod_factors_pairwise` and `sectorPeriod_totient` give φ(d(k))=∏φ(p^k_p) by finite multiplicativity. Applying the verified product trace and projected-basis norm formulas of §2.2.31, the proposed `globalSector_trace_period` and `globalSector_projectedBasis_normSq_period` give Tr(P_k)=φ(d(k)) and ‖P_k|x⟩‖²=φ(d(k))/N for every residue basis vector |x⟩. These are properties of the physical projectors; the independent exact spectral-order identification, the cutoff dimension arithmetic and the normalized global state are still to be proved. These declarations passed the pinned Lean build, kernel replay and repository checks at the revision recorded in Chapter 4.

#### 2.2.33. Exact spectral meaning of the global period projections (verified)

**Verified.** For positive N and bounded exponent tuples j,k, write d(j),d(k) for the corresponding periods, P_j for the physical global sector and E_{N,d} for the congruence averaging projector. The `sectorPeriod_dvd_iff_labels` proves that d(j)|d(k) exactly when j_p≤k_p at every prime p dividing N. The `congruenceProjector_sectorPeriod_tensor` identifies E_{N,d(k)} with the tensor of the local congruence projectors for p^k_p under the actual prime CRT permutation. Nesting and difference identities on the local register then give P_j E_{N,d(k)}=P_j when d(j)|d(k), and zero otherwise, in `globalSector_mul_congruence_of_dvd` and `globalSector_mul_congruence_of_not_dvd`.

For a nonzero eigenvector v of the cyclic translation T_N with eigenvalue λ, the order d=ord(λ) divides N. Let l be the unique label of period d from §2.2.32. The verified congruence-projector eigenvector identity gives E_{N,d}v=v. If d(j) does not divide d, then P_j E_{N,d}=0, so P_j v=0. If d(j) divides d but j≠l, then d does not divide d(j), E_{N,d(j)}v=0, and P_j E_{N,d(j)}=P_j again gives P_j v=0. The resolution of identity now gives P_l v=v. The `globalSector_mulVec_of_order` covers every eigenvector including zero. The divisor-indexed definition `exactPeriodProjector` and proposed `exactPeriodProjector_mulVec_of_order` thus identify the physical projector on the eigenspaces of exact order d; these eigenspaces span by `cyclicEnd_eigenspaces_span` from §2.2.29. This uses the physical shift and averaging projectors, not a prescribed arithmetic spectrum or classical correlation coefficient. The cutoff dimension and normalized global state remain subsequent obligations. These declarations passed the pinned Lean build, kernel replay and repository checks at the revision recorded in Chapter 4.

#### 2.2.34. Minimal cutoff register and selected period labels (verified)

**Verified.** For a nonnegative integer B, the definition `cutoffDimension` is the least common multiple L_B of the positive integers 1 through B, with L_0=1. The positivity, divisor inclusion and universal divisibility identities certify that this is the minimal positive common period, rather than a larger factorial period. The `finiteLCM_factorization_le` proves that a finite least common multiple of nonzero natural numbers cannot increase a prime exponent beyond a bound shared by all factors. For B≥1 and prime p, the proposed `cutoffDimension_factorization` gives v_p(L_B)=⌊log_p B⌋, the largest exponent e with p^e≤B. The lower bound follows because the power p^e itself divides L_B; the upper bound follows from the finite lcm exponent bound. The `mem_cutoffDimension_primeFactors` and `cutoffPrimeRegisterDim` identify the physical prime registers as exactly the primes p≤B with dimensions p^⌊log_p B⌋.

The definition `cutoffSectorLabels` retains precisely the tuples k in the actual prime registers of L_B with period d(k)≤B. The `cutoffSectorEquiv` and its application identity give a bijection of these labels with the integers 1 through B: every such integer divides L_B, and §2.2.32 provides its unique label. Consequently `cutoffSector_sum_totient` reindexes the sum of the sector totient weights as D(B)=Σ_{1≤d≤B} φ(d), where φ is Euler's totient. This is a prerequisite for the actual spectral cutoff projector and the success probability D(B)/L_B, not yet a proof of the normalized global state. These declarations passed the pinned Lean build, kernel replay and repository checks at the revision recorded in Chapter 4.

#### 2.2.35. Physical cutoff projector and normalized global state (verified)

**Verified.** Define D(B) by `cutoffTotientWeight`, the natural-number sum of φ(d) for 1≤d≤B. It is positive for B≥1 because it contains φ(1)=1. The `cutoffProjector` is the sum of the actual global sector projectors P_k on Fin L_B for the labels satisfying d(k)≤B. Orthogonality of distinct sectors and idempotence of each sector imply that this sum is self-adjoint and idempotent. The `cutoffProjector_mulVec_of_order` shows it fixes every physical translation eigenvector with order at most B and annihilates the others. Spectral spanning from §2.2.29 identifies it as the genuine spectral cutoff, not an assigned arithmetic amplitude operator.

By the arithmetic trace and diagonal identities and reindexing from §§2.2.32–34, the proposed `cutoffProjector_trace` and `cutoffProjector_diagonal` give Tr(P_{≤B})=D(B) and P_{≤B}(x,x)=D(B)/L_B for every localized coordinate x. The `cutoffProjector_projectedBasis_normSq` derives the squared norm of P_{≤B}|x⟩ from self-adjoint idempotence; the postselection probability is D(B)/L_B, not a separately stipulated probability. The `cutoffKetWeight` is the positive square root of that ratio for B≥1. The `cutoffState` is its inverse times the actual projection of the physical origin ket |0⟩. The normalization and range identities show the state has unit squared norm and lies in the spectral cutoff range. For B=0 the definition is total, with zero projection; unit normalization is asserted only for B≥1. These declarations passed the pinned Lean build, kernel replay and repository checks at the revision recorded in Chapter 4.

Next derive the tensor product of physical projected origin kets under the actual prime CRT coordinates, identify the positive product of their local normalization factors, and prove the normalized tensor-ket expansion with coefficients √(φ(d)/D(B)). The later observables and reduced states must be derived from this state.

#### 2.2.36. Derived tensor expansion of the physical cutoff state (verified)

**Verified.** For N>0 and bounded label k, the proposed `globalProductKet` is the product of the actual normalized local projected coordinate kets under the prime CRT permutation. Its local reference coordinate at prime p is the CRT coordinate of the original physical localized ket. The `globalKetWeight` is the product of their positive normalization weights. By multiplicativity of φ and the prime-register dimension product, its square equals φ(d(k))/N and its positive value equals the corresponding square root. The `globalSector_projectedBasis_tensor` derives the projected global column as this weight times the product ket directly from the entrywise physical tensor projector. The `globalProductKet_pair` identifies an orthonormal family at fixed localized coordinate a, using the local orthonormality and CRT pairing; this does not assert that the selected local sector kets span their entire prime-power registers.

For N=L_B and the physical origin, the verified normalization weight of the cutoff is √(D(B)/L_B). The `cutoffProductCoefficient` cancels this common factor against the product weight, giving √(φ(d(k))/D(B)). Consequently `cutoffState_tensor_expansion` derives Ψ_B as the sum of those normalized tensors over selected k. The `cutoffState_tensor_expansion_period` reindexes by d=1,…,B, while `cutoffSectorEquiv_symm_factorization` identifies each local label with v_p(d). Thus the target expansion is derived from the genuine spectral projection rather than imposed as a definition. These declarations passed the pinned Lean build, kernel replay and repository checks at the revision recorded in Chapter 4. Next develop local compressed observables, factorized matrix elements and arithmetic summation identities for M012.1 and M012.3, followed by the physical reduced state and purity for M012.2.

#### 2.2.37. Physical local correlation and coherence compressions (verified)

**Verified.** Let U=(T+T†)/2 on the actual prime-power residue register. The `ketPair_adjoint`, right additivity and scalar identities establish the necessary sesquilinear matrix-element calculations. The `symmetricTranslation` and its self-adjointness identify U; `primeUnitKet_symmetricTranslation` computes its compression on the normalized projected local kets at a fixed localized coordinate x. The diagonal is μ(p^k)/φ(p^k), and distinct sector labels have zero matrix element. This uses the verified shift matrix elements and adjoint, without assuming that any individual normalized ket line is invariant.

The `primeThreshold` sums the physical sector projections for e≤j≤h. It is self-adjoint and acts on the normalized sector ket k by the indicator of e≤k. The `primeCorrelationOperator` is P_{≥e}U on the full physical register, and its compression has matrix element 1_{j=k, e≤k} μ(p^k)/φ(p^k). The `ketOuter` and `ketOuter_mulVec` implement the full physical rank-one operator |u⟩⟨v|. The `primeCoherenceOperator` is |0⟩⟨e|U, with local sector kets formed at x (in the elected state x is the localized residue origin). Its compression has matrix element 1_{j=0, e=k} μ(p^k)/φ(p^k). Here |0⟩ means the normalized period-one ket, not the localized residue basis vector.

The physical operators are defined before their compressed elements are computed. No restriction to an invariant one-dimensional ket subspace is used. Next verify full-register projector/commutation and contraction properties, tensor matrix-element factorization and global observables, and derive the exact finite expectations, with physical dephasing for M012.3 and reduced-state purity for M012.2 still required. These declarations passed the pinned Lean build, kernel replay and repository checks at the revision recorded in Chapter 4.

#### 2.2.38. Full-register observable algebra and physical tensor compression (verified)

**Verified.** The `primeThreshold_idempotent` proves that the physical threshold is an orthogonal projector by the local sector resolution and pairwise orthogonality. Commutation of the sectors with the shift and its adjoint gives commutation of the threshold with U=(T+T†)/2, and the `primeCorrelationOperator_selfAdjoint` establishes self-adjointness of the product P_{≥e}U on the full physical register.

The `physicalTensorOperator` pulls an arbitrary family of local physical matrices back by the actual prime CRT equivalence. Its self-adjointness for self-adjoint factors, identity property and `physicalTensorOperator_compression` are derived from the coordinate permutation and the finite product-ket identities. In particular a matrix element between global product sector kets is the product of the corresponding local matrix elements, even when the local operators do not preserve the one-dimensional ket lines.

The `globalCorrelationOperator` uses P_{p,≥v_p(n)}U_p for p dividing n and identity otherwise, and is self-adjoint; for n=1 it is the identity. The `globalCoherenceTransition` uses the full physical local transition |0⟩⟨v_p(n)|U_p at the actual CRT reference coordinates, with identities on the remaining factors. Its Hermitian average `globalCoherenceObservable` is self-adjoint. For the elected observables take N=L_B and the localized origin, with 1≤n≤B for correlation and 2≤n≤B for coherence. The factorization and local compressions enable the exact finite expectations in the next blocks. Full physical contraction bounds, exact arithmetic summations, dephasing and the reduced density/purity remain obligations. These declarations passed the pinned Lean build, kernel replay and repository checks at the revision recorded in Chapter 4.

#### 2.2.39. Euclidean local contraction bounds and exact global matrix elements (verified)

**Verified.** The `registerNorm` is the Euclidean L² norm of the actual residue-coordinate ket, through Mathlib's EuclideanSpace rather than the supremum norm of the bare function type. The `ketPair_eq_inner`, `ketPair_self_norm` and `ketPair_norm_le` identify the physical pairing with the complex Hilbert inner product and its Cauchy–Schwarz bound. The `registerContraction` requires norm nonincrease on every physical input vector. Identity, composition, unitary matrices, self-adjoint idempotents, averages and normalized rank-one matrices satisfy this property. In particular the `symmetricTranslation_contraction`, `primeCorrelationOperator_contraction` and `primeCoherenceOperator_contraction` prove the full local physical bounds (for the required prime and bounded exponent), without any assumption of invariance of the normalized ket lines.

The `globalCorrelationOperator_compression` and `globalCoherenceTransition_compression` compute the actual global matrix elements as products of the local indicators and Möbius/totient ratios. Outside the prime factors of n the local matrix element is the Kronecker delta. On the selected primes the correlation factor is diagonal and requires k_p≥v_p(n); the transition factor requires j_p=0 and k_p=v_p(n). For the transition the hypotheses n>0 and n|N guarantee the selected exponent is within the physical prime dimension. The Hermitian average of the transition will use these matrix elements and their adjoints. Next prove the tensor contraction and adjoint bounds on the full physical register, reduce the product indicators to arithmetic period constraints and sum the derived cutoff amplitudes. The exact finite expectations, dephasing and reduced density/purity remain obligations. These declarations passed the pinned Lean build, kernel replay and repository checks at the revision recorded in Chapter 4.

#### 2.2.40. Full physical tensor contraction bounds (verified)

**Verified.** The `registerContraction_iff_posSemidef` identifies the Euclidean norm contraction on every physical input vector with positive semidefiniteness of I−A†A, by evaluating its quadratic form as the difference of squared norms. The `registerContraction_adjoint` derives the same bound for the adjoint by Cauchy–Schwarz. The `physicalTensorOperator_mul` and `physicalTensorOperator_adjoint` transport multiplication and adjoint of tensor factors through the actual CRT permutation.

For positive local factors, the `physicalTensorOperator_posSemidef` uses their Gram factorizations to exhibit the full physical tensor as a Gram matrix. The `physicalTensorOperator_sub_single` factors the difference of product operators that differ in a single factor. Induction over the selected factors then proves `physicalTensorOperator_defect_posSemidef`: if 0≤A_p≤I for each local factor in the positive-semidefinite matrix order, the tensor lies between zero and identity (positivity follows from the preceding tensor positivity result). Apply this to the local Gram matrices A_p†A_p to derive `physicalTensorOperator_contraction`, with no restriction to product input vectors. The global correlation, coherence transition and Hermitian coherence observable contraction theorems complete the intended unit norm bound on the actual register, including entangled inputs. For coherence assume n>0 and n|N so local exponents are bounded. These declarations passed the pinned Lean build, kernel replay and repository checks at the revision recorded in Chapter 4.

Next reduce the verified global matrix-element products to arithmetic period indicators and use the derived tensor expansion to establish the exact finite expectations, then dephasing and reduced density/purity, followed by asymptotics. No new scientific assumptions are required for these steps.

#### 2.2.41. Arithmetic period support and physical expectation expansion (verified)

**Verified.** For n>0 dividing the physical dimension N, `sectorPeriod_dvd_iff_exponents` translates the arithmetic divisibility n|d(k) into the local exponent inequalities. The `globalCorrelationOperator_period_support` reduces the physical correlation matrix element to zero unless j=k and n divides d(k); in the allowed case it is the product `sectorCorrelationWeight` of the selected Möbius/totient ratios. The `sectorTransitionCompatible_iff` proves that the local transition support is exactly d(k)=n d(j) with gcd(d(j),n)=1, using prime factorization and coprimality. The `globalCoherenceTransition_period_support` then identifies the corresponding matrix element as the constant `sectorTransitionWeight` on that arithmetic support, zero elsewhere. These support identities do not assert nonvanishing when a Möbius factor is zero.

The `cutoffState_expectation_expand` expands the actual physical state's expectation for an arbitrary matrix into its double sum of product-sector matrix elements weighted by the verified positive amplitudes. The `cutoffCorrelation_expectation_sum` reduces the correlation double sum to a single weighted sum over the retained labels with n|d(j). No substitute state or observable is introduced. Next evaluate the selected local products via multiplicativity, reindex d=nm with gcd(m,n)=1, handle vanishing prime-power Möbius factors, and reduce the transition expectation to the matching pairs. The exact closed restricted-totient formulas, physical dephasing, reduced-state purity and asymptotic comparisons remain obligations. These declarations passed the pinned Lean build, kernel replay and repository checks at the revision recorded in Chapter 4.

#### 2.2.42. Multiplicative correlation weights and exact finite expectation (verified)

**Verified.** The divisor prime-product identities derive μ(d) and φ(d) from the actual prime labels. In particular `sectorTransitionWeight_eq` gives the constant transition multiplier μ(n)/φ(n) for n|N. For each period d(k)=nm, `sectorCorrelationWeight_mul_totient` evaluates the product of the physical diagonal compression and its arithmetic multiplicity φ(d(k)): it is μ(n)φ(m) if gcd(m,n)=1, and zero otherwise. On primes dividing n, the local totient denominators cancel against the sector multiplicity; on the other primes the remaining factors give φ(m). When a prime divides both n and m, the exponent in d is at least two and its local Möbius factor vanishes. This is an exact arithmetic selection mechanism, not a probabilistic approximation.

The `cutoffCorrelation_expectation_exact` applies this identity to the genuine normalized cutoff state, reindexes retained sectors by their periods and the multiples of n by m=d/n, and obtains ⟨Ψ_B|O(n,B)|Ψ_B⟩ = μ(n) Σ_{1≤m≤⌊B/n⌋, gcd(m,n)=1} φ(m)/D(B) for 1≤n≤B. The restricted sum is spelled out in the register module to maintain its independence from the classical arithmetic research module; its identification with the existing restrictedTotientSum is deferred to the comparison. Next use the verified transition support to derive the coherent expectation and dephasing, then the reduced state and purity and the limiting comparisons. In particular the exact finite vanishing on nonsquarefree n and the coherence selection rule are promising features of the elected correspondence, not yet claims of scientific priority. These declarations passed the pinned Lean build, kernel replay and repository checks at the revision recorded in Chapter 4.

#### 2.2.43. Exact finite coherence and the correlation–coherence identity (verified)

**Verified.** The period-amplitude identity follows from φ(nm)=φ(n)φ(m) for coprime n and m: the amplitude of period nm is √φ(n) times that of m. The `cutoffCoherenceTransition_expectation_double` reindexes the genuine physical expectation using the verified transition support. Only pairs (m,nm) with gcd(m,n)=1 contribute, and both periods must lie within the cutoff. The amplitude product multiplied by μ(n)/φ(n) is μ(n)φ(m)/(√φ(n)D(B)). Summing the unique matching period for each m gives the exact transition expectation μ(n)S_n(⌊B/n⌋)/(√φ(n)D(B)). The expression is real, so Hermitian symmetrization preserves this expectation, as stated by `cutoffCoherenceObservable_expectation_exact`.

The `cutoffCorrelation_eq_scaled_coherence` yields the exact finite relation ⟨O(n,B)⟩=√φ(n)⟨C(n,B)⟩ for 1≤n≤B (the elected nontrivial coherence comparison is n≥2). Both observables are independently defined physical self-adjoint contractions; neither is defined as a scalar multiple of the other. The identity concerns their expectations on the specific coherent cutoff state, not equality of the matrices. The two support patterns differ: diagonal versus transitions between distinct periods for n>1. The next coherence milestone is a physical dephasing calculation demonstrating that these expectations do not in general behave alike under loss of coherence. Reduced density/purity, asymptotics, the final elected comparisons and the assessment of originality remain obligations. These declarations passed the pinned Lean build, kernel replay and repository checks at the revision recorded in Chapter 4.

#### 2.2.44. Physical period dephasing and Fourier diagonal vanishing (verified)

**Verified.** As required for M012.3, the `primeCoherenceOperator_sector_sandwich_zero` proves the zero diagonal block on the entire local register when e>0: a sector with k≠0 annihilates the output ket, while k=0 annihilates the input pairing after commuting the sector projection through the symmetric translation. For 1<n dividing N, some register prime has positive exponent in n; tensor multiplication then gives `globalCoherenceTransition_sector_sandwich_zero`, and taking the adjoint and the Hermitian average gives P_k C P_k=0 on the entire physical register. The independent correlation operator commutes with every period projection, by local orthogonality and the translation commutation identities.

The physical period dephasing map Δ(ρ)=Σ_k P_k ρ P_k and trace identities establish Tr(C Δ(ρ))=0 and Tr(O Δ(ρ))=Tr(Oρ) for arbitrary physical matrices ρ (in particular density matrices). This is a stronger vanishing result than the elected complete Fourier dephasing of coherence. It is not a claim that period dephasing removes all coherence or creates a separable mixture. The `coherence_diagonal_zero_of_eigen` uses the verified order projector identity to give zero diagonal expectation on every cyclic eigenvector, and `basisDephase_coherence_zero` gives zero trace on the rank-one pure-state dephasing in any cyclic eigenbasis. The rank-one mixture is expressed using the actual ket pair and outer product, not an assigned arithmetic distribution. The remaining explicit product-Fourier basis bridge, preservation of correlation under complete Fourier dephasing, squarefree nonvanishing, reduced density/purity, shared asymptotics and the three concluding statements remain obligations. These declarations passed the pinned Lean build, kernel replay and repository checks at the revision recorded in Chapter 4.

#### 2.2.45. Product Fourier dephasing and squarefree nonvanishing (verified)

**Verified.** The `productRegisterKet_translation_eigen` derives the global cyclic eigenvector property of products of local translation eigenvectors using the actual CRT rotation identity, rather than assuming a relation between the local and global Fourier bases. The `globalCorrelationOperator_product_eigen` proves that the physical correlation operator has these products as eigenvectors, from the threshold projection's action on translation eigenvectors and the adjoint translation eigenvalue. The product ket inner product and resolution of identity follow from the corresponding local identities via finite product sums. In particular `productFourierDephase_coherence_zero` gives zero coherence expectation in the product Fourier-dephased state, and `productFourierDephase_correlation_preserved` gives unchanged correlation on any product of normalized local translation eigenbases resolving the identity. The local Fourier bases are characterized by their eigenvector, normalization and resolution properties; these statements do not assign a substitute dephased state.

The `cutoffCoherence_expectation_ne_zero_iff_squarefree` proves the exact nonvanishing criterion for 1≤n≤B using the verified finite formula and the strictly positive restricted totient sum (the term m=1 alone contributes one). For the nontrivial coherence comparison n≥2, squarefree n thus gives a nonzero coherent expectation killed by the product Fourier dephasing, whereas nonsquarefree n gives zero already. This directly serves M012.3 and is not an entanglement witness against arbitrary separable states. The remaining explicit local Fourier basis existence/orthogonality bridge, reduced density and purity, nonseparability, shared asymptotic estimates and concluding three statements remain obligations. These declarations passed the pinned Lean build, kernel replay and repository checks at the revision recorded in Chapter 4.

#### 2.2.46. Physical prime bipartitions and reduced density matrices (verified)

**Verified.** The `coordinateBipartition` and `primeBipartitionEquiv` split the actual CRT coordinate register into the chosen prime register and its complement. The `partialTraceKetOuter` is the coordinate partial trace of the rank-one operator |u⟩⟨v|, summing over the full complementary physical coordinate basis. Its trace is ⟨v|u⟩; conjugate transposition exchanges u and v, and the reduced pure-state matrix is positive semidefinite by a rectangular Gram factorization. The `cutoffPrimeReducedState` is thereby independently defined from the actual physical cutoff state; the proposed trace, self-adjointness and positive semidefiniteness results establish the density-matrix properties.

The `partialTraceKetOuter_productRegisterKet` derives the product of the complementary inner products multiplying the local rank-one operator. The established orthogonality of period vectors then yields `partialTraceKetOuter_globalProductKet`: the contribution survives exactly when the two period tuples agree on every complementary prime, leaving the appropriate local outer product. By the verified cutoff state expansion and sesquilinearity of the coordinate partial trace, `cutoffPrimeReducedState_expansion` obtains the exact finite double sum over retained labels with the product of their physical cutoff amplitudes. The rank-one product trace identity supplies an algebraic input for purity. The reduction has not assumed any arithmetic reduced-state distribution. The next steps are the arithmetic evaluation of these entries via the restricted totient sum, purity and the nonseparability argument for every nontrivial prime bipartition, together with the common asymptotic estimates and concluding comparisons. These declarations passed the pinned Lean build, kernel replay and repository checks at the revision recorded in Chapter 4.

#### 2.2.47. Exact arithmetic entries of the prime reduced state (verified)

**Verified.** The complementary period of a retained sector is the product over all primes except the selected subsystem prime p. The `sectorComplementPeriod_eq_iff` derives equality of these products exactly when the complementary period exponents agree, using their prime factorizations. The product is coprime to p, and `sectorPeriod_eq_prime_mul_iff` identifies the unique decomposition of the period as a selected-prime power times a complementary coprime period.

The `cutoffPrimeReducedEntry` is the sesquilinear matrix element of the already verified physical reduced matrix between the normalized local sector vectors indexed by i and l. Their orthogonality turns the physical density expansion into a double sum with equal complementary periods and prescribed local exponents. The `cutoffPrimeReducedEntry_inner` collapses the inner sum by uniqueness of the column period with that complement; the selected-label equivalence identifies it if it fits within B. The larger exponent controls the joint cutoff. A finite bijection between eligible retained labels and coprime complementary integers, followed by multiplicativity of the totient amplitudes, yields the exact formula

ϱ_{p,B}(i,l) = √(φ(p^i)φ(p^l)) · S_p(B/p^{max(i,l)})/D(B).

This is a matrix entry of the coordinate partial trace, not a prescribed arithmetic matrix. The physical density matrix remains supported in the orthonormal family of local sector vectors. The next steps are the exact purity sum and its limiting geometric majorant, nonseparability across all nontrivial prime bipartitions, and the shared asymptotic estimates and concluding comparisons. These declarations passed the pinned Lean build, kernel replay and repository checks at the revision recorded in Chapter 4.

#### 2.2.48. Physical purity and arithmetic shells of the prime reduced state (verified)

**Verified.** The `ketFamilyReconstruction` is linear in the physical operator and fixes every outer product of vectors from an orthonormal family without requiring completeness. Applying it to the verified finite sector expansion gives `cutoffPrimeReducedState_reconstruction`: the actual reduced physical matrix equals the sum of local period outer products weighted by its independently derived matrix entries. This identifies the support exactly as needed for trace computations, with zero contribution from orthogonal directions. The rank-one trace identity then yields the `cutoffPrimeReducedState_purity_sum`, using the actual trace of the square and not a newly assigned arithmetic measure. The real-purity and linear-entropy definitions are Tr(ϱ²) (real part) and 1 − Tr(ϱ²), respectively.

Writing R_{p,B}(j) = S_p(B/p^j)/D(B) and e = v_p(L_B), multiplicativity and the square-root factors in the verified entry formula give the exact double sum Tr(ϱ²) = Σ_{i,l=0}^e φ(p^i)φ(p^l) R_{p,B}(max(i,l))². The finite `sum_max_weighted_range` groups it by shells of constant maximum index. The local totient cumulative identity Σ_{i=0}^j φ(p^i) = p^j gives the one-dimensional `cutoffPrimePurity_shell`: Tr(ϱ²) = Σ_{j=0}^e W_p(j) R_{p,B}(j)², with W_p(0)=1 and W_p(j)=p^{2j}−p^{2j−2} for j≥1.

The `primePurityShellWeight_scaled_sum` evaluates the limiting geometric kernel exactly at each finite cutoff r: Σ_{j=0}^r W_p(j)/p^{4j} = 1 + p^{−2} − p^{−2(r+1)}. For prime p this supplies the candidate limiting kernel mass before multiplication by the square of the density ratio. It does not by itself establish convergence of physical purity: the uniform totient ratio bound, passage to the limit, explicit evaluation of the density ratio and the nonseparability proof remain obligations, as do the other AQC comparisons. These declarations passed the pinned Lean build, kernel replay and repository checks at the revision recorded in Chapter 4.

#### 2.2.49. Logarithmic totient estimates and uniform inverse-square majorant (verified)

**Verified.** The `restrictedTotientSum_sub_density_log_le` applies Mathlib's harmonic bound to the previously verified divisor estimate: for integers X ≥ 1 and q ≥ 1,

|S_q(X) − δ(q)X²/2| ≤ X τ(q) (3/2 + log X).

The `restrictedTotientSum_normalized_tendsto` uses the vanishing normalized logarithmic error to obtain S_q(X)/X² → δ(q)/2. Since δ(1)>0, the `restrictedTotientSum_one_eventually_lower` gives D(B) ≥ δ(1)B²/4 for all sufficiently large B, independently of any subsystem.

For every X and q, the elementary estimate 0 ≤ S_q(X) ≤ X² follows from φ(m) ≤ m. Consequently the `restrictedTotientSum_ratio_eventually_le` provides, simultaneously for every q and every positive integer a, the majorant

0 ≤ S_q(⌊B/a⌋)/D(B) ≤ (4/δ(1))/a².

It applies to all prime powers (including beyond the cutoff) without a cutoff depending on the exponent; this is the uniform input needed for summable domination of the purity shells. The quantitative fixed-divisor ratio and limit, identification with the physical ratios, passage to the purity limit, explicit Fourier basis bridge, finite nonseparability and the three concluding comparisons remain obligations. These declarations passed the pinned Lean build, kernel replay and repository checks at the revision recorded in Chapter 4.

#### 2.2.50. Quantitative restricted totient ratios at a fixed divisor (verified)

**Verified.** For a positive integer a, the `quotient_square_error_le` bounds the difference between the squared integer quotient and the squared real quotient by 2B/a. Combining this floor correction, the verified logarithmic totient estimate and |δ(q)| ≤ 2τ(q) yields the `restrictedTotientSum_quotient_sub_density_log_le`, for 1 ≤ a ≤ B and q ≥ 1:

|S_q(⌊B/a⌋) − δ(q)(B/a)²/2| ≤ B τ(q) (7/2 + log B).

Define c(q,a) = δ(q)/(δ(1)a²). The denominator bound in §2.2.49 and the two logarithmic error estimates give the `restrictedTotientSum_ratio_eventually_error_le` for all sufficiently large B at fixed q,a ≥ 1:

|S_q(⌊B/a⌋)/D(B) − c(q,a)| ≤ (4/δ(1))(τ(q)+|c(q,a)|)(7/2 + log B)/B.

The `restrictedTotientSum_ratio_tendsto` therefore identifies the limit of the actual arithmetic ratio as c(q,a), and `restrictedTotientRatioLimit_eq_prime_product` evaluates it as a⁻² times the product of p/(p+1) over prime divisors p of q. The modulus and the cutoff divisor may differ. This is the common quantitative arithmetic input for the physical correlation and coherence (q=a=n), and pointwise purity shells (q=p, a=pʲ). The uniform majorant of §2.2.49 is separately needed to pass through the growing purity sum. The physical identifications, quantitative classical–quantum comparison, purity limit and finite nonseparability, explicit local Fourier basis bridge and concluding statements remain obligations. These declarations passed the pinned Lean build, kernel replay and repository checks at the revision recorded in Chapter 4.

#### 2.2.51. Physical arithmetic bridge and quantitative classical–quantum correlation (verified)

**Verified.** The bridge is placed in `ArithmeticQuantumResearch`, importing the independently defined `QuantumRegisterResearch`; the latter retains its original definitions and no dependency on the classical model. The `cutoffTotientWeight_real` identifies the retained spectral dimension D(B) with S₁(B), and `cutoffCorrelation_expectation_ratio` identifies the actual complex physical expectation with the real arithmetic expression μ(n)S_n(⌊B/n⌋)/D(B). The real `physicalCorrelationExpectation` and `physicalCoherenceExpectation` are the real parts of the original physical ket pairings, not newly assigned arithmetic observables. The finite identity between them is inherited from §2.2.43. For the entanglement calculation the `cutoffPrimeTotientRatio_eq_restricted` identifies every shell ratio with the independently bounded restricted sum ratio.

Using §2.2.50 and the verified classical covariance quotient, the `scaledCorrelationRatioLimit_eq_classical` identifies √n μ(n)c(n,n) with the classical R(n), without a new squarefree-density argument. The `physicalScaledCorrelation_tendsto` and `physicalScaledCoherence_tendsto` give, for fixed n≥1,

√n ⟨O(n,B)⟩ → R(n), and √(nφ(n)) ⟨C(n,B)⟩ → R(n).

The latter is used for n≥2 in the elected coherence theorem. The physical operators and state in these limits are precisely those of §§2.2.35–2.2.43. The `physicalScaledCorrelation_eventually_error_le` gives a logarithmic error bounded by K(n)(7/2+log B)/B, where K(n)=√n |μ(n)| times the ratio-error constant from §2.2.50. The `totientLogRate_le_rpow` bounds this rate factor by 6B raised to the power −1/3 for B≥1. Combining the already verified classical estimate with the quantum estimate, the `optimalClassicalQuantumCorrelation_eventually_error_le` yields

|ρ(B,H_B;n) − √n ⟨O(n,B)⟩| ≤ (4 A(n)+6 K(n)) B raised to the power −1/3,

for all sufficiently large B at fixed n≥1, with A(n) the existing `classicalRateConstant` and H_B the elected floor window. This uses a common complete sampling period and the verified period-independence result. The consolidated M012.1 statement, explicit local Fourier basis bridge for M012.3, the physical purity limit and finite nonseparability for M012.2, and the final elected statements remain obligations. These declarations passed the pinned Lean build, kernel replay and repository checks at the revision recorded in Chapter 4.

#### 2.2.52. Dominated convergence of physical prime purity and linear entropy (verified)

**Verified.** The `physicalPurityShellTerm` is the independently verified physical shell weight times the square of its restricted totient ratio. For a fixed prime p, the physical cutoff exponent is log_p B. When j exceeds it, pʲ>B, the integer quotient B/pʲ is zero and the shell term vanishes. The `physicalPrimePurity_eq_tsum` therefore identifies the finite trace of the square of the actual reduced state with the infinite series of these zero-extended shell terms for B≥p. The value of the fixed-prime wrapper at smaller cutoffs where p is absent is immaterial to the limit.

Since 0 ≤ W_p(j) ≤ p^{2j}, the verified uniform ratio bound yields the geometric majorant

0 ≤ W_p(j) R_{p,B}(j)² ≤ (4/δ(1))² p^{−2j}

simultaneously for all j and all sufficiently large B. The majorant is summable for every prime p. The already verified fixed-divisor ratio limit gives pointwise convergence to W_p(j)(δ(p)/δ(1))² p^{−4j}. The `physicalPrimePurity_tendsto` applies Mathlib's Tannery theorem (dominated convergence for series) to the zero-extended physical shell sums. The exact limiting kernel mass 1+p^{−2} follows from the verified finite telescoping formula and the vanishing geometric tail. Using δ(p)/δ(1)=p/(p+1), the limit is

lim Tr(ϱ_{p,B}²) = (p²+1)/(p+1)².

The `physicalPrimeLinearEntropy_tendsto` then yields the elected entropy law

lim E(p,B) = 2p/(p+1)².

These are limits of the physical reduced-state purity and entropy, not of prescribed arithmetic distributions. These declarations passed the pinned Lean build, kernel replay and repository checks at the revision recorded in Chapter 4. The identity with the square of the classical limiting correlation at p, finite nonseparability for B≥3, explicit Fourier basis bridge and consolidation of all three elected theorem statements remain obligations.

#### 2.2.53. Finite prime-bipartition nonseparability and the classical entropy identity (verified)

**Verified.** The `cutoffPrimeSeparable` predicate expresses a product factorization of the actual pure physical cutoff ket in the CRT coordinate bipartition consisting of the selected prime and its full complement. The complementary factor is arbitrary, not assumed itself a product. The `cutoffPrimeReducedEntry_minor_zero_of_separable` derives a rank-one reduced matrix, up to a scalar, from the coordinate partial trace, and consequently a zero principal two-by-two minor of its matrix entries in the period-sector vectors.

For B≥3 and any prime p≤B, either B or B−1 is coprime to p, and both are strictly above ⌊B/p⌋. The `restrictedTotientSum_prime_quotient_lt` uses that positive totient contribution to show S_p(⌊B/p⌋)<S_p(B); the smaller sum is already positive because it contains m=1. Hence R₁=S_p(⌊B/p⌋)/D(B) and R₀=S_p(B)/D(B) obey 0<R₁<R₀. In the first two local sector vectors (exponents zero and one) the verified reduced entries give the principal minor

ϱ₀₀ϱ₁₁−ϱ₀₁ϱ₁₀ = φ(p) R₁ (R₀−R₁) > 0.

The `cutoffPrime_nonseparable` contradicts the zero minor required by factorization, establishing nonseparability across every selected prime and its whole complement at every cutoff B≥3. This is a pure-state bipartite result, not a witness against arbitrary mixed separable states or a claim about all individual pairs of primes.

The `classicalCorrelationCoefficient_prime` specializes the verified classical coefficient to R(p)=−1/(√p(p+1)), using μ(p)=−1. The `primeLinearEntropy_eq_classical` identifies 2p/(p+1)² = 2p²R(p)², and `physicalPrimeLinearEntropy_tendsto_classical` combines this identity with the verified physical entropy convergence of §2.2.52. These declarations passed the pinned Lean build, kernel replay and repository checks at the revision recorded in Chapter 4. The stronger finite nonseparability across arbitrary nontrivial groups of prime registers specified in §2.1.3, explicit local Fourier basis bridge, entrywise padded reduced-state limit and consolidation of the three elected theorem statements remain obligations.

#### 2.2.54. Explicit orthonormal Fourier basis and canonical product dephasing (verified)

**Verified.** For N>0 the `localFourierRoot` is the canonical complex primitive N-th root ζ=exp(2πi/N). The `localFourierKet` assigns, in the actual residue coordinates x, the amplitudes ζ^(jx)/√N for each j in Fin N. The `localFourierKet_eigen` derives the inverse-phase eigenvalue ζ^(−j) of the physical forward translation from its inverse-coordinate permutation, including the cyclic wraparound. The `localFourierKet_pair` evaluates the geometric sum of the ratio of two phases, requiring only that its N-th power is one and that the ratio is not one for distinct indices. The family has pairings δ_ij. Its symmetric coordinate formula gives the `localFourierKet_resolution`, the identity on the complete local physical register, including the one-dimensional register.

The `canonicalProductFourierKet_pair` and `canonicalProductFourierKet_resolution` transport these results through the actual prime CRT tensor decomposition. The `canonicalProductFourierDephase` instantiates the previously verified rank-one product dephasing definition with these specific local Fourier eigenkets, without any eigenbasis-existence or orthonormality hypothesis. The `canonicalProductFourierDephase_coherence_zero` annihilates the coherence expectation whenever 1<n divides N; `canonicalProductFourierDephase_correlation_preserved` preserves the full correlation expectation for every input ket. These declarations passed the pinned Lean build, kernel replay and repository checks at the revision recorded in Chapter 4. The normalization of the dephased product mixture, general nontrivial bipartition extension and padded entrywise limit in §2.1.3, and consolidation of the three elected statements remain to be addressed.

#### 2.2.55. Normalized Fourier product mixture and padded reduced-state entries

**Verified.** For a normalized physical ket v and the complete normalized Fourier product family b_i of §2.2.54, the `pureBasisDephase_convex` derives the nonnegative overlap weights w_i=|⟨b_i,v⟩|² and their exact sum one. The proof uses the resolution of identity through preservation of the identity observable; each projector has trace one. The `canonicalProductFourierDephase_convex` specializes the convex decomposition to the actual product of normalized local Fourier kets, and `cutoffFourierDephase_convex` specializes further to the elected normalized cutoff preparation. Thus the dephased state is a separable mixture, with correlation preserved and coherence eliminated as proved in §2.2.54. This addresses that particular mixture and does not make the coherence observable a witness against all separable states.

For the M012.2 entrywise limit, `physicalPrimeReducedEntry` embeds the real entries of the independently defined reduced physical density into the fixed index set of nonnegative exponent pairs, with zero padding when the prime or an index is absent. The verified finite entry formula is real. The `physicalPrimeReducedEntry_eq` extends the exact formula to all exponent pairs at every cutoff B≥p: if an index is greater than log_p B, the restricted totient ratio vanishes because the quotient by p raised to the larger index is zero. Applying the fixed-divisor limit yields `physicalPrimeReducedEntry_tendsto` for every fixed prime p and fixed exponents i,l:

lim ϱ_{p,B}(i,l) = [p/(p+1)] √(φ(p^i)) √(φ(p^l)) / p^(2 max(i,l)).

The separately verified dominated shell limit in §2.2.52, rather than entrywise convergence alone, justifies passage to the trace of the square. These declarations passed the pinned Lean build, kernel replay and repository checks at the revision recorded in Chapter 4. Arbitrary nontrivial prime bipartitions and consolidation of the three elected statements remain obligations.

#### 2.2.56. Nonseparability across arbitrary nontrivial prime bipartitions

**Verified.** Let S be any nonempty proper subset of the prime indices of the actual register of dimension L_B. The `groupCoordinateEquiv` and `groupBipartitionEquiv` split its CRT coordinates into S and its complement. The `cutoffGroupSeparable` predicate expresses factorization into two arbitrary group kets in these physical coordinates, with no internal product assumption about either group.

The `cutoffSectorOverlap_eq` evaluates the overlap of the actual normalized coherent cutoff state with any product-sector ket: for a period d it is √(φ(d)/D(B)) if d ≤ B and zero otherwise. Here D(B) is the sum of φ(d) for 1 ≤ d ≤ B. In a factorized physical state, the `cutoffSectorOverlap_factor` splits this overlap into the product of two independently summed group overlaps. Therefore the `cutoffSectorOverlap_rectangle` requires all two-by-two rectangle determinants of sector amplitudes across S and its complement to vanish.

For B ≥ 3, choose a prime p from S and a prime q from its complement. Let a=p raised to the power log_p B (integer floor logarithm) and b=q raised to the power log_q B. The `cutoff_maxPrimePower_bounds` establishes a ≤ B < a² and b ≤ B < b²: the next power exceeds B, and each maximal power is at least its prime. Thus ab>B. The `topSectorLabel_period` identifies the periods of the four physical product labels with maximal exponents only at the specified indices as 1, b, a and ab. Their coefficient rectangle has a zero corner at ab and nonzero off-diagonal entries at a and b. Its determinant is −√(φ(a)φ(b))/D(B), which is nonzero. The `cutoffGroup_nonseparable` contradicts the rectangle identity, extending the prior single-prime result to every nontrivial bipartition. This is nonseparability of the elected pure state, not a claim about all individual pairs of primes or arbitrary mixed states.

These declarations passed the pinned Lean build, kernel replay and repository checks at the revision recorded in Chapter 4. Consolidation of the three elected statements remains the final formal verification obligation.

#### 2.2.57. The three elected Arithmetic–Quantum Correspondence statements

**Verified.** The following three declarations in `ArithmeticQuantumResearch` collect the exact elected conclusions from the independently verified classical and physical quantum calculations. They use the actual cutoff projector state, tensor observables and coordinate partial traces, not new arithmetic definitions of those objects.

- **M012.1, `classicalQuantumCorrelationTheorem`.** At every cutoff B ≥ n ≥ 1 it combines normalization, the identity D(B)=S₁(B), self-adjointness, contraction, and the exact correlation-observable expectation μ(n)S_n(⌊B/n⌋)/D(B). At fixed n the two actual classical variances are eventually positive; the floor window of §2.1.1 gives the bound from §2.2.51 and both scaled quantum and classical correlation converge to R(n). Here R(n)=μ(n)/(√n ∏_{p|n}(p+1)); it is nonzero exactly for squarefree n, with sign (−1) raised to the number of its prime factors on that support, and R(1)=1. The companion `mesoscopicClassicalQuantumCorrelation_eventually_error_le` also provides the requested general comparison for positive window sequences H(B) with H(B)/B→0 and √B/H(B)→0. Eventually both variances are positive and the absolute classical–quantum error is at most A(n)[B⁻² + H(B)²/B² + √B/H(B)] + K(n)(7/2+log B)/B, where A(n) and K(n) are the explicit nonnegative classical and quantum rate constants of §2.2.51. This implies the sought general order bound.
- **M012.2, `arithmeticEntanglementTheorem`.** It collects the physical reduced-state density properties, reconstruction in the sector vectors, exact entry formula and its padded entrywise limit, limiting purity (p²+1)/(p+1)² and linear entropy 2p/(p+1)², and the equality of this limiting entropy to 2p²R(p)² for every fixed prime p. The arbitrary nontrivial prime-register bipartition assertion for every B≥3 is included explicitly, not merely the single-prime case. The passage to the purity limit uses the independently verified domination argument of §2.2.52, rather than the entrywise limit alone.
- **M012.3, `moebiusQuantumCoherenceTheorem`.** For n≥2 and B≥n it combines self-adjointness, contraction, the real finite expectation μ(n) S_n(⌊B/n⌋)/(√φ(n)D(B)), the finite expectation relation with the independently defined correlation observable, squarefree nonvanishing, exact elimination of coherence by complete physical Fourier dephasing and preservation of correlation. For each fixed n≥2 the scaled coherent expectation converges to R(n) after multiplication by √(nφ(n)). The product-Fourier dephased state of each positive cutoff is explicitly a convex mixture of physical normalized product projectors.

The statements retain the scope and limitations of §2.1.5: no causal physical origin of the classical signal, Gaussian or Brownian limit, general mixed-state entanglement witness, or experimental advantage is implied. All three declarations and the general mesoscopic comparison passed the pinned Lean build, kernel replay and repository checks at the revision recorded in Chapter 4. The elected mathematical proof programme is complete. The project lead selected the [theorem-05 independent comparison candidate](../palomar/theorem-05/comparator.json), containing all three statements together with the general mesoscopic bound and R(1)=1 in the first statement. All three selected statements passed strict independent Comparator verification in Lean, NanoDa and con-ron in [Action #670](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50299092648) at commit b8dda14195aee1dc607d2b132d5c76a16b394c96. Promotion into Chapter 1, registry submission, and any originality or priority claim remain separate decisions.

[↑ Back to table of contents](../README.md#table-of-contents)
