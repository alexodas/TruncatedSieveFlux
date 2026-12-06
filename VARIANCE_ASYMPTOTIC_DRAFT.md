# Variance asymptotic: mathematical working note (not yet Lean-verified)

This is a research draft, not a claim of novelty or a completed Comparator submission.
The project is directed by Alessandro Odasso, with AI-assisted mathematical exploration and Lean drafting. Independent expert review is pending.

Let B be a positive integer and let T be any positive common multiple of 1,...,B. Write V(B) for the centered empirical second moment in FourthMomentResearch.lean. Define
S(B) = sum_{a,b<=B} mu(a)mu(b) gcd(a,b)^2/(ab),
H(B) = sum_{a<=B} mu(a)/a.
The existing exact variance theorem implies 12 V(B) = S(B)-H(B)^2.
The new Lean draft isolates this identity and the finite error transfer. The analytic estimates below are not yet formalized.

## Square-root remainder

For q>=1 and real X>=1 let Q_q(X) count squarefree positive integers <=X coprime to q, and put delta(q)=zeta(2)^(-1) product_{p|q} p/(p+1).
Writing a=gr,b=gs with gcd(r,s)=1 gives the exact identity
S(B)=sum_{r,s<=B, gcd(r,s)=1} mu(r)mu(s)/(rs) Q_{rs}(B/max(r,s)).
Indeed mu(gr)mu(gs) vanishes unless g is squarefree and coprime to rs (and r,s are squarefree); otherwise it equals mu(g)^2 mu(r)mu(s).

Uniformly in q and X>=1,
Q_q(X)=delta(q) X + O(tau(q) sqrt(X)).
Expand mu(n)^2=sum_{d^2|n}mu(d). For (d,q)=1 the inner count of m<=X/d^2 coprime to q is (phi(q)/q)X/d^2+O(tau(q)), by inclusion-exclusion. The omitted tail of sum mu(d)/d^2 has absolute value O(X^(-1/2)); the full series over (d,q)=1 is the Euler product product_{p not dividing q}(1-p^-2). Multiplying by phi(q)/q gives delta(q).

Since tau(rs)<=tau(r)tau(s) and max(r,s)>=sqrt(rs), the total error is bounded by a constant times sqrt(B) [sum_{n>=1}tau(n)n^(-5/4)]^2, which converges by the absolutely convergent zeta series. The main-term double series converges absolutely: grouping by max(r,s)=m gives a bound 2 H_m/m^2. The tail m>B is O(log(2B)/B). Therefore
S(B)=12 C B+O(sqrt(B)),
C=(1/12) sum_{gcd(r,s)=1} mu(r)mu(s) delta(rs)/(rs max(r,s)).
The harmonic correction satisfies |H(B)|<=1+log B, so H(B)^2=O(sqrt(B)), yielding V(B)=CB+O(sqrt(B)).

## Positivity

Use gcd(a,b)^2=sum_{d|a,d|b}J_2(d), where J_2(d)=d^2 product_{p|d}(1-p^-2).
Then S(B)=sum_{d<=B} (J_2(d)/d^2) [sum_{k<=B/d}mu(dk)/k]^2.
Keeping only B/2<d<=B yields
S(B)>=(1/zeta(2)) sum_{B/2<d<=B}mu(d)^2.
Dividing by B and passing to the limit gives 12 C>=1/(2 zeta(2)^2), or C>=3/(2 pi^4)>0.

## Transfer of sharper squarefree estimates (conditional analytic ingredient)

Suppose Q_1(X)=delta(1) X+O(X^theta) for a fixed 0<theta<1.
The coefficients h_q of product_{p|q}(1+p^-z)^(-1) are supported on integers composed of primes dividing q, and have absolute value at most 1.
The finite convolution Q_q(X)=sum_{k<=X}h_q(k)Q_1(X/k) follows from the Euler-factor identity, or multiplicativity.
For every eta>0,
sum_{k>=1}|h_q(k)|/k^theta=product_{p|q}(1-p^-theta)^(-1) <= C(theta,eta) q^eta:
for sufficiently large p, each factor is <=p^eta; finitely many smaller primes contribute a constant. The missing tail of the main term is bounded using X/k <= (X/k)^theta when k>X. Thus uniformly Q_q(X)=delta(q)X+O_{theta,eta}(q^eta X^theta).
Choose 0<eta<theta/2. Then the error sum is bounded by B^theta times [sum_{n>=1}n^(-1-theta/2+eta)]^2. The main-term tail and harmonic correction are O(log^2(2B)) and hence O(B^theta).
Consequently the same squarefree exponent transfers to V(B), with no exponent loss.

Liu, On the distribution of squarefree numbers (J. Number Theory, 2016), gives theta=11/35+epsilon under RH. Keep RH explicit in any formal statement until the exact theorem and its proof dependency are integrated. The announced November 2026 RH proof is under scientific evaluation; the unconditional argument above does not depend on it.

## Provenance and next steps

Compare Ahmadreza Azimifard, A power-saving asymptotic for a Möbius-weighted GCD quadratic form, arXiv:2611.00525 (2026), which states a 2/3+epsilon remainder for S(B). The argument here appears to improve that exponent, but priority and mathematical significance require independent literature and expert review. The squarefree estimate is classical; no claim that its ingredients are original is made.

Formalization still required: the gcd-reindexing identity, coprime squarefree counting with uniform constants, absolute summability and tail estimates, Jordan positivity, and their assembly into the unconditional asymptotic. The sharper RH-dependent estimate is a separate task. Do not update Comparator or formalization.yaml to claim any new asymptotic has passed.
