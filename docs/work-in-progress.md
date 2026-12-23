## 2. Work in progress

[↑ Back to table of contents](../README.md#table-of-contents)

### 2.1. Current research target

**[M014](research-roadmap.md#m014--optimal-quantum-protection) — Optimal Quantum Information Protection in Truncated Prime-Register Systems**

Alessandro Odasso designated this question as the eighth principal research target. The unified theorem passed Lean compilation and kernel replay in [Action #769](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/51390262202) at [bfd2b74](https://github.com/alexodas/TruncatedSieveFlux/commit/bfd2b747946b7079592b93872b2345432bd11310). Independent comparison remains pending.

**Question.** Several distinct period labels can occupy one point of the geometry. If the environment cannot tell them apart, how large a quantum message can we protect? Can any encoding do better by combining several points?

**Channel to construct.** Fix a set P of s ≥ 2 distinct primes and an integer cutoff B ≥ max P. Write Q for their product. Use the occupied period labels m from 1 through B whose prime factors all belong to P, including the label 1. Let U(m) consist of the positive integers u coprime to Q with m u ≤ B. Write φ for Euler's totient and T(m) for the sum of φ(u) over U(m). Each support contains 1.

In a common environment basis indexed by u, let z(m) have amplitude √(φ(u)/T(m)) on U(m) and zero elsewhere. Define the isometry on the period basis by

**V |m⟩ = |m⟩ ⊗ |z(m)⟩.**

Trace out the environment after applying V to obtain the channel. The input may now carry an arbitrary message. The earlier theorem studied a state with fixed amplitudes. Establish explicitly that this channel multiplies the matrix entry at (m,n) by the earlier normalized coherence K(m,n).

**Verified finite theorem.** Group labels by equality of U(m). Let M(B) be the largest class size. For one use of this channel, the maximum dimension of an isometrically encoded logical space admitting exact deterministic quantum recovery is M(B). Recovery must preserve the identity channel on the logical system, including entanglement with an external reference. The decoder has no access to the environment.

**Verified growth law.** With P fixed and B sufficiently large, the proof bounds M(B) above and below by positive constants depending only on P times (log B)^(s−1). The maximum number of whole logical qubits therefore satisfies

**⌊log₂ M(B)⌋ = (s−1) log₂(log B) + O_P(1).**

Here log denotes the natural logarithm and the bounded remainder may depend on P. This concerns exact recovery for one use. It makes no claim about asymptotic channel capacity, approximate correction or a physical device.

**Proof plan.**

1. Normalize the environment vectors and prove their overlap formula. Show that equality of supports is equivalent to equality of the vectors and to K = 1.
2. On the span of one class, factor out the common environment vector. Prove exact protection for all superpositions and construct a deterministic decoder.
3. Prove the converse for arbitrary codes. Use the necessary Knill–Laflamme condition and an extremal residual index to isolate one class on the active rows. Compare the rank of the resulting operator with the size of that class.
4. Check small cutoffs by enumerating the residual supports and grouping labels with identical supports. Bound every class from above and group the occupied rectangle corners by residual cutoff for the lower bound. Derive the whole-qubit estimate with the floor included.

### 2.2. Intermediate results

**Established inputs.** The [seventh principal result](../README.md#117-emergent-logarithmic-geometry-and-asymptotic-separability-in-prime-register-quantum-states) supplies the physical reduction, the nested residual sets and the coherence formula K(m,n) = √(T(n)/T(m)) for m ≤ n. In [PrimeMarginalCRT.lean](../PrimeMarginalCRT.lean), the namespace `SieveThreshold.CRT` contains `mass_eq_iff_residues_eq` and `periodCoherence_one_iff`. These identify the classes before any logarithmic distance is introduced. See the [proof record](logarithmic-geometry.md#intermediate-results) and [verification history](building-and-verification.md#logarithmic-geometry-verification).

**Normalized environment overlap verified.** [PrimeEnvironment.lean](../PrimeEnvironment.lean) uses the namespace `SieveThreshold.CRT.Protection`. In a common environment with coordinates in U(1), the vector for m is zero outside U(m). For m ≤ n, the overlap sum reduces to U(n). Its numerator is T(n), while its denominator is √T(m) · √T(n). Thus the overlap is √(T(n)/T(m)). The diagonal case gives normalization.

The project lead confirmed the successful Lean Action at [b7218b8](https://github.com/alexodas/TruncatedSieveFlux/commit/b7218b8a281d4b73be5e2f16c2ea9da941f66c79). The checked declarations include `overlap_self`, `overlap_eq_coherence` and `coherence_one_iff_amplitude_eq`. The last identifies equal vectors in the fixed positive frame, a stronger statement than equality of measurement probabilities for general complex amplitudes.

**Channel step verified.** In the same module, form a diagonal Kraus matrix for each discarded label u. Its entry at i is the amplitude of u for the assigned period m(i). Summing the conjugations gives the channel. [Action #755](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/51340738014) passed the Lean verification job at [768349d](https://github.com/alexodas/TruncatedSieveFlux/commit/768349d8379d6370a35737cdc83e6d853609516b). The Comparator was skipped. The checked declarations `channel_apply` and `channel_physical` compute its action entry by entry on arbitrary complex matrices. The diagonal overlaps are one on occupied labels, giving `kraus_complete` and `channel_trace`.

The verified `channel_fixed` covers every matrix whose nonzero entries connect only equal residual supports. The index can include a finite reference, with the period map ignoring that coordinate. The ambient channel then preserves coherences within each class.

**Coordinate recovery verified.** The project lead confirmed the successful Action at [0594d25](https://github.com/alexodas/TruncatedSieveFlux/commit/0594d25268315681654ebc426e305c26a93eda0a). Let e inject a nonempty finite logical basis into one residual class. The matrix W of this inclusion encodes X as W X Wᴴ. The checked `inclusion_isometry` gives Wᴴ W = I. The decoder uses Wᴴ and one extra Kraus operator for each unused coordinate, mapping it to a fixed logical basis vector. Its extra operators vanish on the code. Their squared effects sum to the missing projection I − W Wᴴ, so `decoder_complete` covers the entire physical space without postselection.

The checked `recover_class` uses `channel_fixed` on encoded matrices and `decode_encoded` to return every logical matrix exactly. This gives achievability for any nonempty class by choosing its inclusion. The converse below covers arbitrary isometries, including codes spread across several classes.

**Converse, first step verified.** The project lead confirmed the successful Lean Action for [ba339ae](https://github.com/alexodas/TruncatedSieveFlux/commit/ba339ae813f2545b0391992107901f92469166d4). In [PrimeEnvironment.lean](../PrimeEnvironment.lean), `identity_branches_scalar` considers any finite family of complex Kraus matrices A(t) whose combined action is the identity on every logical matrix. Testing a diagonal matrix unit away from its occupied position gives a sum of squared moduli equal to zero. Each off-diagonal entry of each A(t) must therefore vanish. Testing all matrix units gives a second identity. The sum over t of the squared moduli of the differences |A(t)ᵢᵢ − A(t)ⱼⱼ|² is zero. Thus every A(t) is a scalar multiple of the identity, with zero allowed.

**Necessary condition verified.** The project lead confirmed the successful Action at [6e5a9b8](https://github.com/alexodas/TruncatedSieveFlux/commit/6e5a9b8348301e991716b7cdbe7cfaf7e623de98). The predicate `exactCode` requires an isometry W, a complete finite decoder family D(t) and exact recovery of every logical matrix. The verified `class_exactCode` packages the explicit coordinate decoder in this same framework. Its extra index represents compression.

For a nonempty logical basis, `exactCode.branch` applies the verified scalar lemma to the composite operators D(t) K(u) W, where K(u) is the physical Kraus operator for residual label u. For any u and v, multiply the adjoint of the first branch by the second and sum over t. Decoder completeness removes D, leaving (K(u) W)ᴴ (K(v) W) equal to a scalar multiple of the logical identity. This is the verified `exactCode.knill_laflamme`. No coordinate restriction is imposed on W.

**Dimension bound verified.** The project lead confirmed the successful Action at [65fe78e](https://github.com/alexodas/TruncatedSieveFlux/commit/65fe78e8fc67627342714b416de2b3d9dc22e5b4). The checked `exactCode.dimension_bound` needs only one class for each encoder. Call a row active if it has a nonzero entry. An isometry with a nonempty logical basis has at least one active row. Among them choose i maximizing ⌊B/m(i)⌋, then choose the largest residual index u in its support. Every other active support is nested inside this one. If it contains u it must contain every smaller allowed residual index too. It therefore agrees with the support of i.

Put A = K(u) W. Its row i is nonzero and its nonzero rows all belong to the class of i. The diagonal case of Knill–Laflamme gives Aᴴ A = c I. A nonzero entry rules out c = 0 by a sum of squares. Hence A has a left inverse and its rank equals the logical dimension. The number of rows in this class bounds that rank. This argument avoids constructing all class projectors and applies even to encoders mixing several classes.

**Finite optimum verified.** The project lead confirmed the successful Lean Action at [1b8a852](https://github.com/alexodas/TruncatedSieveFlux/commit/1b8a8525919c14028f9dadfb6b388d09617d7250). In [PrimeEnvironment.lean](../PrimeEnvironment.lean), `recoverable` quantifies over isometric encoders and complete finite Kraus decoders for a positive logical dimension k. For a finite nonempty coordinate set with all periods between 1 and B, `maxClass` is the maximum size M of a residual class. The verified `recoverable_iff` combines the verified upper bound with an injection of k basis elements into a maximizing class whenever 1 ≤ k ≤ M. Applying the explicit decoder to that injection supplies the converse.

The verified `recoverable_qubits_iff` specializes the dimension to 2^q. The exact criterion is q ≤ ⌊log₂ M⌋, including q = 0 when M = 1. This finite statement allows arbitrary period maps. For the arithmetic growth law the index set must enumerate the occupied prime periods without duplication.

**Prime specialization and ratio bound verified.** The project lead confirmed the successful Action at [fb48e5b](https://github.com/alexodas/TruncatedSieveFlux/commit/fb48e5b7107a04faba49f146dc0d90d27c6091df). [PrimeClassBounds.lean](../PrimeClassBounds.lean) restricts the period basis to occupied labels. The verified `occupied_injective` applies unique factorization with residual factor 1 to rule out duplicate periods. The verified `prime_optimum` then specializes the exact dimension and qubit criteria to two distinguished primes and any additional finite family, all distinct.

For positive occupied periods m and n with the same support, `same_class_ratio` proves n < (Q + 1)m. Indeed, let t = ⌊B/n⌋ ≥ 1. If n ≥ (Q + 1)m, the integer Qt + 1 is coprime to Q, exceeds t and is at most ⌊B/m⌋. This contradicts equality of the supports. The factor depends only on the primes. With all but one prime exponent fixed, this bounds the spread of the remaining exponent independently of B.

**Upper count verified.** The project lead confirmed the successful Action at [9b9306d](https://github.com/alexodas/TruncatedSieveFlux/commit/9b9306dbdf98cc2cedf25febc85e41237482d5e1). For s observed primes, the verified `primeMaximum_upper` bounds the largest class by Q · (⌊log₂ B⌋ + 1)^(s−1). Encode an occupied label by its exponent of p modulo Q and the full exponents of the other s−1 primes. Each full exponent is at most ⌊log₂ B⌋ because its prime power divides the period. If two labels in one class agree on this encoding but differ in the first exponent, the exponent gap is at least Q. Their period ratio is then at least p^Q ≥ Q + 1, contradicting the verified strict ratio bound. Counting the available encodings gives the estimate. The constant Q need not be optimal.

**Lower count verified.** The project lead confirmed the successful Action at [a2c476a](https://github.com/alexodas/TruncatedSieveFlux/commit/a2c476ac13e326f2c6e34c4ff9e1a37c396e0f63). The verified `keys_le_primeMaximum` reuses the disjoint rectangles in [PrimeMarginal.lean](../PrimeMarginal.lean). For B ≥ q, take the corner with period m = q · root for each key. The rectangle embedding makes these labels distinct. The checked `root_bounds` gives m ≤ B < p m. Thus the residual cutoff ⌊B/m⌋ takes values from 1 through p−1. Every group with a fixed cutoff lies in a single residual class, so the number of keys is at most (p−1) M(B). This works even if neither 2 nor 3 is observed. No assumption on which class is largest is needed.

Write R for the product of the additional primes, with empty product 1. The existing `log_count` bound then yields the verified `primeMaximum_lower` inequality

**(log B / log(q³ R))^(s−1) ≤ (p−1) M(B).**

Together with the finite upper count this establishes the growth order for fixed primes.

**Whole-qubit law verified.** The project lead confirmed the successful Action at [fdb31fa](https://github.com/alexodas/TruncatedSieveFlux/commit/fdb31fa1253c714f676d8dfe2951ee1dae234ce3). Write d = s−1, L = ln(q³ R), and Q for the product of the observed primes. For every integer B ≥ q, the verified `prime_qubit_growth` gives

**|⌊log₂ M(B)⌋ − d log₂(ln B)| ≤ C**, where

**C = max(ln(p−1) + d ln L + ln 2, ln Q − d ln((ln 2)/2)) / ln 2.**

The lower estimate allows a loss of less than one qubit on rounding down. The upper estimate uses ⌊log₂ B⌋ + 1 ≤ 2 ln B / ln 2 for B ≥ 2. The constant is uniform in B for fixed primes and is not claimed to be sharp. The finite arithmetic model allows B ≥ q. For a physical realization retaining every selected register, also require B at least the largest selected prime.

**Finite check.** For primes 3 and 5 at B = 10 the occupied periods are 1, 3, 5 and 9. Their residual supports are {1, 2, 4, 7, 8}, {1, 2}, {1, 2} and {1}, respectively. The largest class has size two and protects exactly one qubit. The class with support {1} has size one. This direct enumeration illustrates why the proof does not assume that a particular class maximizes the count.

**Unified statement verified in Lean.** [PrimeClassBounds.lean](../PrimeClassBounds.lean) proves `SieveThreshold.CRT.Protection.optimal_prime_protection` for two distinguished primes and any finite family of additional primes, all distinct. Physical charts exist for all sufficiently large cutoffs. For each positive cutoff the period map is injective, the Kraus family is complete and the channel preserves trace. In any available physical chart the residual classes coincide with unit-coherence classes and the channel acts entrywise by measured coherence. The maximum class size is positive and attained. The theorem includes the exact dimension and qubit criteria, the upper count, and, for B ≥ q, the lower count and uniform qubit estimate. The axiom report lists only `propext`, `Classical.choice` and `Quot.sound`. Action #769 ran `lake env leanchecker PrimeClassBounds` successfully. The Comparator job was skipped.

The [independent protection candidate](../palomar/theorem-08/comparator.json) now pairs a Mathlib-only statement with a Solution deriving it from the theorem checked in Action #769. Independent comparison is pending. Run `bash scripts/check.sh palomar/theorem-08/comparator.json` to check this package alone. Record the comparison separately from the earlier kernel replay.

[↑ Back to table of contents](../README.md#table-of-contents)
