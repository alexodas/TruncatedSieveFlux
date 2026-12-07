# TruncatedSieveFlux — Möbius rounding errors

**A progressive number-theory research project in Lean 4 and Mathlib.**

[![Zenodo concept DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.23736533.svg)](https://doi.org/10.5281/zenodo.23736533)

## Executive summary

This project studies the fluctuations of a deterministic sum of arithmetic
rounding errors, weighted by the Möbius function. The aim is to understand
their size, precision and underlying arithmetic structure through rigorous
mathematical proofs and formal verification.

**Theorem 1** proves that the variance over a complete period is
$V_B=CB+O(\sqrt B)$, with $C\ge1/384>0$. Thus the root-mean-square
fluctuation grows proportionally to $\sqrt B$. The result is unconditional,
has passed Lean and independent-kernel Comparator checks, and was
registered in the Palomar Registry on December 7, 2026:
[PALOMAR-2026-12-07-000028, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000028&version=1).

This is a human-directed, AI-assisted research experiment initiated and
maintained by Alessandro Odasso. The README is the central research
document: each completed theorem has its own chapter, with its statement,
plain-English explanation, mathematical significance, proof outline and
verification record. Future results will be added in further chapters.
Open questions are explicitly separated from proved results.

## Table of contents

- [Executive summary](#executive-summary)
- [Theorem 1 — Positive linear variance law](#theorem-1--positive-linear-variance-law)
  - [1.1 The result in plain English](#11-the-result-in-plain-english)
  - [1.2 What is being measured?](#12-what-is-being-measured)
  - [1.3 Why the theorem holds](#13-why-the-theorem-holds)
  - [1.4 Why the result is interesting](#14-why-the-result-is-interesting)
  - [1.5 Formal verification and reproducibility](#15-formal-verification-and-reproducibility)
- [Future research questions](#future-research-questions)
- [Repository organization](#repository-organization)
- [Human direction, AI assistance and limitations](#human-direction-ai-assistance-and-limitations)
- [Citation and license](#citation-and-license)

## Theorem 1 — Positive linear variance law

**Status: proved in Lean; independently checked by Comparator; registered in Palomar.**

**Registry record:** [PALOMAR-2026-12-07-000028 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000028&version=1), December 7, 2026.

### 1.1 The result in plain English

Dividing an integer by another integer and rounding down loses a fractional
part. This project studies what happens when many such rounding errors are
added together with the signs supplied by the Möbius function, a standard
function in number theory.

The sum is periodic. As more divisors are included, how large are its
fluctuations around its average? It is easy to obtain a rough bound on the
size of the sum by treating all terms separately. That does not tell us how
the terms actually interact.

The theorem proved here says that the **variance grows linearly with the
number of divisors allowed in the sum**, up to a square-root error. The
coefficient of the linear term is strictly positive. In particular, the
root-mean-square fluctuation grows like the square root of the cutoff.

More precisely, there are real constants $C\ge 1/384$ and $K\ge 0$ such that

$$
\boxed{|V_B-CB|\le K\sqrt B}
$$

for every positive integer cutoff $B$. Here $V_B$ is the variance over a
complete period of the rounding error, as defined below. The same constants
work for every positive common period, however large it is. Neither
constant depends on $B$ or on the period.

Equivalently, $V_B=CB+O(\sqrt B)$ and $V_B/B$ tends to $C>0$.
This is an unconditional theorem: it does not assume the Riemann hypothesis
or any conjecture about the distribution of primes.

The complete mathematical development, including the positive lower bound
for $C$, passed the Lean build and kernel replay at
[commit 3362703](https://github.com/alexodas/TruncatedSieveFlux/commit/3362703244ace4112d25ea6a826173734b363bd1)
([verification run 47722281906](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/47722281906)).
This edition packages that result as a single independently stated
Comparator challenge. The dedicated theorem passed Lean, NanoDa and
con-ron in [verification run 47723920545](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/47723920545)
at [commit cc7c16b](https://github.com/alexodas/TruncatedSieveFlux/commit/cc7c16ba5e272572b2488498bb85d84364459b58).

### 1.2 What is being measured?

The Möbius function $\mu(d)$ is zero if $d$ is divisible by the square of a
prime. Otherwise it is $+1$ or $-1$ according to whether the number of
distinct prime factors is even or odd. In particular, $\mu(1)=1$.

For an integer $m\ge 0$ and a positive integer cutoff $B$, define

$$
E_B(m)=\sum_{d=1}^{B}\mu(d)\left\{\frac m d\right\},
\qquad \left\{\frac m d\right\}=\frac{m\bmod d}{d}.
$$

The braces denote the fractional part. Equivalently, this is the
difference between a sum using real quotients and the corresponding sum
using integer quotients:

$$
E_B(m)=m\sum_{d\le B}\frac{\mu(d)}d
       -\sum_{d\le B}\mu(d)\left\lfloor\frac m d\right\rfloor.
$$

This makes the connection with truncated divisor sums and sieve methods
explicit. The error is deterministic, not noise generated by a random
process.

Every positive integer $T$ divisible by each of $1,\ldots,B$ is a period
of $E_B$. For example, $B!$ always works. Choose an integer uniformly
from $0,\ldots,T-1$. The mean and variance of the resulting value are

$$
\overline E_{B,T}=\frac1T\sum_{m=0}^{T-1} E_B(m),
\qquad
V_{B,T}=\frac1T\sum_{m=0}^{T-1}
                 (E_B(m)-\overline E_{B,T})^2.
$$

These do not depend on which complete common period is used, so we write
$V_B$ for the variance. The averaging condition matters: the theorem does
not assert the same asymptotic on an arbitrary short interval.

For a small example, take $B=2$. The term with $d=1$ vanishes and
$\mu(2)=-1$. The error is zero on even integers and $-1/2$ on odd integers.
Its mean is $-1/4$ and its variance is $1/16$, on every positive even period.
The theorem describes the behavior of this same quantity as $B$ becomes
large, not just for small examples.

### 1.3 Why the theorem holds

The proof has six main steps. All six are implemented in
[VarianceResearch.lean](VarianceResearch.lean).

#### Step 1 — An exact formula for the variance

Two modular fractional parts are correlated because their denominators
may share prime factors. Over a common period, the centered covariance
of the terms with denominators $a$ and $b$ is exactly

$$
\frac{\gcd(a,b)^2-1}{12ab}.
$$

This formula is valid even when $a$ and $b$ are not coprime. The Lean proof
uses the Chinese remainder theorem after separating their common divisor.
Expanding the square in the variance therefore gives

$$
V_B=\frac1{12}\sum_{a,b\le B}
          \frac{\mu(a)\mu(b)(\gcd(a,b)^2-1)}{ab}.
$$

Introduce the GCD quadratic form $S(B)$ and the harmonic correction $H(B)$:

$$
S(B)=\sum_{a,b\le B}\frac{\mu(a)\mu(b)\gcd(a,b)^2}{ab},
\qquad H(B)=\sum_{d\le B}\frac{\mu(d)}d.
$$

The exact relation is $12V_B=S(B)-H(B)^2$. This is an identity,
not yet an estimate of the variance.

#### Step 2 — Count squarefree integers instead of summing correlations

Write $a=gr$ and $b=gs$, where $g=\gcd(a,b)$ and $\gcd(r,s)=1$.
Let $Q_q(X)$ count the positive squarefree integers at most the integer
$X$ that are coprime to $q$. Möbius multiplicativity gives

$$
S(B)=\sum_{\substack{r,s\le B\\\gcd(r,s)=1}}
 \frac{\mu(r)\mu(s)}{rs}
 Q_{rs}\left(\left\lfloor\frac{B}{\max(r,s)}\right\rfloor\right).
$$

This reorganization is important. Instead of bounding a large signed
double sum directly, the proof uses an ordinary counting problem.

#### Step 3 — Obtain a uniform counting estimate

Using the classical Möbius inclusion-exclusion identities for squarefree
integers and coprimality, the count is a finite sum of integer quotients.
Replacing each quotient by its real counterpart and bounding the
remaining series gives a density $\delta(q)$ with

$$
|Q_q(X)-X\delta(q)|\le 4\tau(q)\lfloor\sqrt X\rfloor
$$

for $q,X\ge1$, where $\tau(q)$ is the number of positive divisors of $q$.
The formalization defines the density by an absolutely convergent series:

$$
\delta(q)=\sum_{d\ge1}\sum_{e\mid q}
      \frac{\mu(d)\mu(e)}{\operatorname{lcm}(d^2,e)}.
$$

It does not need to evaluate this series as an Euler product.
The error estimate is uniform in $q$, which is essential because
$q=rs$ varies throughout the quadratic form.

#### Step 4 — Sum the errors without losing the square-root exponent

Define the finite constant

$$
D=\sum_{r,s\ge1}\frac{\tau(r)\tau(s)}{(rs)^{5/4}}.
$$

The convergence follows from the divisor-weighted $p$-series
$\sum_{n\ge1}\tau(n)n^{-p}$ for $p>1$, proved in Lean by grouping a product
of two convergent series. The inequality
$\max(r,s)\ge\sqrt{rs}$ lets the square-root counting errors be bounded
by this same summable expression.

The leading coefficient of $S(B)$ is given by the absolutely convergent
series

$$
A=\sum_{\substack{r,s\ge1\\\gcd(r,s)=1}}
 \frac{\mu(r)\mu(s)\delta(rs)}{rs\max(r,s)}.
$$

Bounding the accumulated finite counting errors contributes at most
$6D\sqrt B$. Bounding the missing tail of the coefficient series
contributes at most another $2D\sqrt B$. Thus

$$
|S(B)-AB|\le 8D\sqrt B.
$$

#### Step 5 — Return to the variance

The harmonic correction does not require an analytic hypothesis.
The exact identity
$\sum_{d\le B}\mu(d)\lfloor B/d\rfloor=1$ follows from the usual Möbius
divisor-sum identity. The rounding error bound then gives $|H(B)|\le2$.

Consequently, with $C=A/12$,

$$
|V_B-CB|\le\frac{8D\sqrt B+4}{12}.
$$

For $B\ge1$, we can take $K=(8D+4)/12$ in the headline theorem.
This is an explicit choice of a finite error constant, although it
is not claimed to be numerically optimal.

#### Step 6 — Prove that the linear term is genuinely positive

A linear asymptotic with an unspecified coefficient would not rule out
the possibility that the coefficient is zero.

Use the second Jordan totient $J_2$, characterized by
$\sum_{d\mid n}J_2(d)=n^2$. The GCD form becomes a sum of squares:

$$
S(B)=\sum_{d\le B}J_2(d)
      \left(\sum_{\substack{a\le B\\d\mid a}}\frac{\mu(a)}a\right)^2.
$$

An elementary divisor-sum estimate gives $J_2(d)\ge d^2/4$.
Every summand is nonnegative. When $B/2<d\le B$, the only positive
multiple of $d$ at most $B$ is $d$ itself. If $d$ is squarefree, its
summand is therefore at least $1/4$.

The previously proved counting estimate, together with
$\delta(1)\ge1/4$, supplies a positive linear number of such indices
up to a square-root error. Comparing this lower bound with the
asymptotic for $S(B)$ proves $A\ge1/32$, hence $C\ge1/384$.
The Lean proof makes the comparison along cutoffs $B=2n^2$ to simplify
the estimates, which is sufficient because $A$ is a universal constant.

### 1.4 Why the result is interesting

The exact covariance formula is useful, but by itself it says nothing
about how a sum containing approximately $B^2$ signed terms grows.
The theorem determines its actual leading order, with a quantitative
remainder and a nonzero leading constant. It therefore goes beyond an
exact finite identity or an upper bound obtained by ignoring signs.

One consequence is that the root-mean-square deviation is asymptotic
to $\sqrt C\sqrt B$. The relative error in the variance tends to zero
at least as fast as $B^{-1/2}$. These conclusions concern full-period
averages. They do not assert that every individual error has this size,
that a fixed proportion of errors are large, or that the normalized
errors have a Gaussian distribution.

There is also a direct connection with recent work on GCD matrices.
Ahmadreza Azimifard's preprint,
[*A power-saving asymptotic for a Möbius-weighted GCD quadratic form*](https://arxiv.org/abs/2611.00525)
(31 October 2026), studies exactly the form $S(B)$ above. Its stated
Theorem 1.1 gives a positive linear main term and a remainder
$O_\varepsilon(B^{2/3+\varepsilon})$. The bound proved in this repository
has exponent $1/2$ instead, using the coprime-pair squarefree counting
decomposition before summing the errors. Both asymptotics concern the
same function, so their leading coefficients must agree by uniqueness.
This comparison is mathematical context, not a claim of priority or a
complete literature review; the equivalence of the two series formulas
for the coefficient is not separately formalized here.

The covariance calculation itself has a known antecedent: Robert
Israel's answer to Eric Naslund,
[*A sum of fractional parts*](https://math.stackexchange.com/questions/140499/a-sum-of-fractional-parts)
(2012). The arithmetic ingredients, including Möbius inversion and
Jordan's identity, are classical. For a broader related research setting,
see Granville, Koukoulopoulos and Maynard,
[*Sieve weights and their smoothings*](https://arxiv.org/abs/1606.06781);
their objects are different from the periodic variance studied here.

The project does not claim that these classical identities are new,
that the square-root exponent is optimal or unprecedented, or that
the result has been independently accepted as publication-worthy.
An independent mathematical and bibliographic assessment is invited.

A stronger fourth-moment estimate of order $B^2$, which could help
control the distribution of large fluctuations, is not proved.
The second moment alone cannot establish that conclusion.

### 1.5 Formal verification and reproducibility

The main result is submitted as one statement in
[VarianceChallenge.lean](palomar/theorem-01/VarianceChallenge.lean):

    TruncatedSieveFluxComparator.variance_asymptotic

The Challenge imports only Mathlib and defines the Möbius function,
fractional-part sum, mean and variance directly. It does not import the
research proof. Its one intentional `sorry` is the statement placeholder
required by Comparator.

[VarianceSolution.lean](palomar/theorem-01/VarianceSolution.lean) repeats those definitions
and proves the statement by an exact bridge to the research module.
The main proof and its supporting arithmetic are in
[VarianceResearch.lean](VarianceResearch.lean) and
[SieveSupport.lean](SieveSupport.lean). Neither completed proof module
nor the Comparator solution is intended to contain a `sorry` or custom
axiom. The only permitted foundational axioms in the Comparator
configuration are `propext`, `Quot.sound` and `Classical.choice`.

Theorem 1 has its own [Comparator configuration](palomar/theorem-01/comparator.json)
and [formalization metadata](palomar/theorem-01/formalization.yaml). The configuration
selects the headline theorem, including the explicit lower bound on $C$.
The original registration files are preserved without changes in this folder.
The public Palomar record remains tied to its original, immutable submission.

To reproduce the checks, use the pinned toolchain and Mathlib revision:

    lake exe cache get
    lake build SieveSupport VarianceResearch VarianceChallenge VarianceSolution
    lake env leanchecker SieveSupport
    lake env leanchecker VarianceResearch
    lake env leanchecker VarianceSolution
    bash scripts/check.sh palomar/theorem-01/comparator.json

The last command requires Linux sandbox prerequisites and the external
kernel binaries supplied by the pinned toolchain. GitHub Actions runs
the build, kernel replay and Comparator with NanoDa and con-ron.
The dedicated configuration passed in
[run 47723920545](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/47723920545),
including Lean build, module kernel replay and independent-kernel
Comparator. Only the headline theorem is selected as a named Comparator
claim; its proof dependencies are checked as part of that comparison.
See [Actions](https://github.com/alexodas/TruncatedSieveFlux/actions)
for verification of later snapshots.

The registered version remains available at its original commit. On the
current repository layout, the configuration and metadata are located in
`palomar/theorem-01/`. The current CI checks the relocated Comparator files;
it does not change the original registry entry.

## Future research questions

The following are proposed directions, **not completed theorems**. A new
chapter will be added only when a result has been established; conditional
results will retain their hypotheses explicitly.

| Direction | Question | Status |
| --- | --- | --- |
| The leading constant | Can the already proved convergent series for $C$ yield a narrow certified numerical interval or stronger lower bound? | Open |
| Sharper remainder | Can improved squarefree counting estimates, possibly conditional on the Riemann hypothesis, give a smaller error exponent? | Open |
| Prime counting | Can a rigorous bridge connect full-period fluctuations to errors in counting primes up to a fixed cutoff? | Exploratory |
| Fourth moment | Can the fourth centered moment be bounded by $O(B^2)$? | Open |

## Repository organization

The main README is the single narrative of the research. Mathematical
proof modules remain at the repository root; the registration and
independent verification files for each theorem have their own directory.

```text
README.md
SieveSupport.lean
VarianceResearch.lean
palomar/
  theorem-01/
    VarianceChallenge.lean
    VarianceSolution.lean
    comparator.json
    formalization.yaml
scripts/
  check.sh
```

Theorem 1's registration files are preserved in
[`palomar/theorem-01/`](palomar/theorem-01/). Future theorem-specific
registrations can use `palomar/theorem-02/`, and so on. Git history
preserves the exact source layout of each submitted commit.

## Human direction, AI assistance and limitations

**Human experimenter and repository maintainer: Alessandro Odasso.**

**AI system: OpenAI GPT-6 series, including GPT-6.2.**

This repository is an experiment in the use of large language models
for scientific and mathematical research. Alessandro Odasso is not a
professional mathematician. He initiated the project, directed the
research and verification process, selected its objectives, and
maintains the public repository. His interest is in exploring what
LLMs can achieve when mathematical reasoning is combined with formal
proof tools.

The AI performed substantial mathematical exploration, developed the
proof strategy, constructed the Lean proofs, wrote supporting code,
debugged compiler errors, and assisted in interpreting verification
results and preparing the documentation, under human direction.

Alessandro cannot independently guarantee mathematical correctness,
originality or scientific significance. Lean verification provides
evidence of the validity of the formal statements within the stated
assumptions and foundations. It does not, by itself, establish the
fidelity of every informal explanation, the novelty of the theorem
or the scientific value of the work. Independent expert human review
has not yet been completed.

The project is public to make the experiment transparent and
reproducible, and to invite mathematicians and formal-methods
researchers to examine, criticize, reproduce or extend it.

## Citation and license

[Zenodo concept DOI: 10.5281/zenodo.23736533](https://doi.org/10.5281/zenodo.23736533)
identifies the project across versions. Cite the version-specific DOI
of the actual archived release when available, or the full Git commit
for an exact snapshot. See [CITATION.cff](CITATION.cff).

License: Apache-2.0.
