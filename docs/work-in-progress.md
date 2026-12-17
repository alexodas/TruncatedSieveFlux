## 2. Work in progress

[↑ Back to table of contents](../README.md#table-of-contents)

### 2.1. Current research target

**M012 — The Arithmetic–Quantum Correspondence (AQC): Correlation, Entanglement and Coherence.**

The project lead has designated [M012](research-roadmap.md#m012--the-arithmeticquantum-correspondence-aqc) as the current stand-alone research target on the dedicated AQC branch. The goal is to establish three complementary theorems connecting the original classical Möbius rounding signal to a finite-dimensional quantum model defined independently by coherent arithmetic cutoff. All three are selected research objectives, not acquired, formally verified or externally registered results. Their scientific question is whether the same arithmetic structure controls classical correlations, the entanglement of prime subsystems and coherence-sensitive quantum expectations.

#### 2.1.1. Shared definitions and hypotheses

Let B and H be positive integers, with 1 ≤ H ≤ B, and let n be a fixed positive integer. Write μ for the Möbius function and φ for Euler's totient. For a positive integer d and an integer m, define the centered modular rounding error

f_d(m) = (m mod d)/d − (d−1)/(2d),

and the centered signal X(B,m) = Σ_{d≤B} μ(d) f_d(m), with X(0,m) = 0. For a positive integer scale r, let

Z_r(B,H;m) = [X(r(B+H),m) − X(rB,m)]/√(rH).

All classical means, variances and covariances in a comparison of scales 1 and n are taken for m uniformly distributed on a common complete period, for example modulo lcm(1,…,n(B+H)). Define ρ(B,H;n) as the Pearson correlation of Z₁ and Z_n whenever both variances are positive. Positivity for the asymptotic window regime is an explicit proof obligation. Set H_B = ⌊B raised to the power 5/6⌋. The intended limiting coefficient is denoted ρ(1,n); its existence and value are to be proved, not assumed. Define

δ(n) = (6/π²) ∏_{p|n} p/(p+1),

where all products indexed by p run over prime divisors. Define the candidate coefficient R(n) = μ(n)/(√n · ∏_{p|n}(p+1)), with empty product 1.

For the quantum model, let L_B = lcm(1,…,B), and let the cyclic register be the complex Hilbert space with orthonormal basis |j⟩ indexed by residues modulo L_B. The unitary translation T sends |j⟩ to |j+1 mod L_B⟩. For d dividing L_B, P_d denotes the orthogonal spectral projection onto Fourier eigenvectors whose eigenvalue under T has multiplicative order exactly d. The cutoff projection is P_{≤B} = Σ_{d≤B} P_d. Define the normalized pure state

|Ψ_B⟩ = P_{≤B}|0⟩ / ‖P_{≤B}|0⟩‖,

and D(B) = Σ_{d≤B} φ(d), the dimension of this cutoff subspace. The preparation uses a coherent global projection with postselection; neither μ nor a prescribed correlation coefficient occurs in its definition.

For each prime p ≤ B let E_p(B) be the largest integer e with p^e ≤ B. The Chinese remainder theorem identifies the register with a tensor product of registers of dimensions p^{E_p(B)}. Denote local cyclic translation by T_p. For 0 ≤ k ≤ E_p(B), write P_{p,k} for the local spectral projection onto fundamental period p^k and |k⟩_p for the normalized projection of the local residue-zero basis vector onto that sector. Thus these period-sector vectors are orthonormal; |0⟩_p denotes the period-one vector here, not a localized residue vector. The intended state expansion in this sector basis is

|Ψ_B⟩ = D(B)^(−1/2) Σ_{d≤B} √φ(d) ⊗_{p≤B} |v_p(d)⟩_p,

where v_p(d) is the exponent of p in d. Establish this expansion, its normalization and compatibility with the actual Fourier and Chinese remainder constructions. For any observable A on the register write ⟨A⟩_B = ⟨Ψ_B|A|Ψ_B⟩.

#### 2.1.2. M012.1 — The Classical–Quantum Correlation Theorem

**Selected prospective statement.** For n ≤ B, write n = ∏_{p|n} p^{e_p} with e_p = v_p(n) ≥ 1. Let P_{p,≥e} = Σ_{k≥e} P_{p,k}, with k ≤ E_p(B), and let U_p = (T_p + T_p†)/2, where † denotes adjoint. Define the self-adjoint observable

O(n,B) = ⊗_{p|n} (P_{p,≥e_p} U_p),

acting as the identity on all unspecified factors, including O(1,B) = I. Prove the norm bound ‖O(n,B)‖ ≤ 1 and the exact finite-cutoff formula

⟨O(n,B)⟩_B = μ(n) · S_n(B/n)/D(B),

where S_n(x) = Σ_{1≤m≤x, gcd(m,n)=1} φ(m) for real x ≥ 0 (the summation index is an integer).

For every fixed n, prove that the correlations exist for all sufficiently large B in the specified window regime, that

ρ(B,H_B;n) = √n · ⟨O(n,B)⟩_B + Oₙ(B^(−1/3)),

and that both sides converge to R(n). Here Oₙ means an absolute error bounded by a constant depending at most on n, independent of B. More generally, seek the error bound Oₙ(√B/H + H²/B² + log(2B)/B) whenever √B/H and H/B tend to zero; state any required eventual variance bound explicitly. The result gives negative or positive correlation according to the parity of the number of distinct prime factors of a squarefree n, and zero limiting correlation if n is divisible by a prime square. The case n = 1 is the self-correlation.

**Proof obligations.** Reuse the complete-period identity Cov(f_a,f_b) = (gcd(a,b)²−1)/(12ab). Separate resonant terms b = na from the remaining pairs of denominators B < a ≤ B+H and nB < b ≤ n(B+H). The resonant contribution is governed by μ(a)μ(na) = μ(n)μ(a)² times the indicator of gcd(a,n)=1. Prove the nonresonant sum of gcd(a,b)² is Oₙ(H³), using gcd(a,b) | (b−na) and counting multiples of the possible divisors. Control the −1 term as well. Establish the local squarefree count Hδ(n) + Oₙ(√B), using the established uniform-in-coprimality machinery where available. Derive the covariance limit μ(n)δ(n)/(12 n^(3/2)) and both variance limits 1/(2π²), with errors Oₙ(√B/H + H²/B²). Justify division by the limiting positive standard deviations. The choice H_B balances these two errors.

For the quantum branch, prove the cyclotomic trace identity Tr(T_p P_{p,k}) = μ(p^k) (with k = 0 giving 1). The real part has the same value. Use the tensor decomposition and sector weights to obtain the exact finite observable expectation. Prove S_n(x) = δ(n)x²/2 + Oₙ(x log(2x)) for x ≥ 1 and D(B) = S_1(B), for example using the elementary divisor formula for φ and coprimality counting. Consequently √n · ⟨O(n,B)⟩_B = R(n) + Oₙ(log(2B)/B). The arithmetic density shared by the classical squarefree count and the quantum totient count is the common local factor; no quantum dynamics is needed for the classical estimate.

#### 2.1.3. M012.2 — The Arithmetic Entanglement Theorem

**Selected prospective statement.** For a fixed prime p and B ≥ p, let ϱ_{p,B} be the reduced density operator of |Ψ_B⟩ across the bipartition consisting of the p-register and its complement. Define its linear entropy E(p,B) = 1 − Tr(ϱ_{p,B}²). Since the total state is pure, this is a measure of entanglement across that bipartition, not a measure of entanglement between two individual primes. Prove the limit exists and satisfies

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

**Selected prospective statement.** For 2 ≤ n ≤ B, use the same local sector vectors and U_p as above. Define the local transition operator K_{p,e} = |0⟩_p⟨e|_p U_p for e ≥ 1. Let K(n,B) = ⊗_{p|n} K_{p,e_p}, extended by identity on all other factors, and define the self-adjoint observable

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

No new M012 results have yet been acquired or formally verified. The proposed statements and proof strategies are recorded in §2.1 as objectives only. There are no unconsolidated acquired results from the preceding cycle. The [detailed scientific account](ideal-arithmetic-spectrometer.md) in §1.2.11 preserves the acquired arithmetic, analytic and algorithmic mathematics, including the conditional polynomial precision theorem. The exploratory finite zero certificate and raw diagonal multiplicity-loss proposals remain open, not established results. Their original mathematical drafts and the previous research objective are preserved in the [pre-consolidation research record](https://github.com/alexodas/TruncatedSieveFlux/blob/d5dacb5c1a01f0f930ce97cdbfc376d7c56054f2/docs/work-in-progress.md). Verification evidence is in [Chapter 4](building-and-verification.md#ideal-arithmetic-spectrometer-verification).

[↑ Back to table of contents](../README.md#table-of-contents)
