## 4. Building and verification

[↑ Back to table of contents](../README.md#table-of-contents)

### 4.1. Canonical Lean module catalogue

[↑ Back to table of contents](../README.md#table-of-contents)

| Module | Role |
| --- | --- |
| [SieveSupport](../SieveSupport.lean) | Finite divisor and rounding identities. |
| [VarianceResearch](../VarianceResearch.lean) | Periodicity, covariance, moments, squarefree estimates, positive linear variance asymptotic. |
| [ArithmeticQuantumResearch](../ArithmeticQuantumResearch.lean) | Multiscale Möbius classical correlation, mesoscopic limits and restricted totient density estimate (verified); logarithmic totient estimate, normalized convergence and uniform ratio majorant (verified); quantitative fixed-divisor ratio and limit (verified); physical arithmetic bridge and quantitative classical–quantum correlation (verified); dominated convergence of physical prime purity and linear entropy (verified); finite prime/complement nonseparability and entropy–correlation comparison (verified); padded reduced-state entrywise limit (verified); three consolidated correlation, entanglement and coherence statements and mesoscopic comparison (verified). |
| [QuantumRegisterResearch](../QuantumRegisterResearch.lean) | Physical finite cyclic register, spectral spanning, prime-factor CRT, global sector projections, tensor algebra, divisor-label bijection, totient weights, exact global spectral-order identification, cutoff dimension, selected period labels, physical cutoff projector, normalized global state, derived tensor expansion, local compressions, full-register observable algebra, Euclidean local contractions, global product-sector matrix elements, full physical tensor contractions, arithmetic period support, exact finite correlation and coherence expectations and their relation, physical period dephasing and Fourier diagonal vanishing, product Fourier dephasing, squarefree nonvanishing, prime bipartitions and reduced density, exact arithmetic entries, physical purity and its finite shell reduction (verified); exported shell bounds (verified); physical product-factorization minor criterion (verified); explicit orthonormal local and product Fourier bases and canonical product dephasing (verified); normalized Fourier product mixture (verified); arbitrary prime-group bipartition nonseparability (verified). |
| [Threshold](../Threshold.lean) | [Prime marginal witnesses](prime-marginal-details.md#proof-and-supporting-results). Scalar PPT and signal bounds, finite sums, a conditional two-prime determinant test and exact residue counts. |
| [PrimeMarginal](../PrimeMarginal.lean) | [Quantitative prime marginal theorem](prime-marginal-details.md#12136-from-a-matrix-test-to-the-distance-theorem). Normalized partial trace in period coordinates, disjoint supports, spectral bounds, PPT and separable distances. |
| [PrimeMarginalCRT](../PrimeMarginalCRT.lean) | [Physical joint marginal](prime-marginal-details.md#12137-the-physical-crt-marginal). Trace over complementary CRT coordinates, compression, partial transpose and the quantitative bound on the full observed space. Also proves [coherence reconstruction, logarithmic rigidity and the separable limit](logarithmic-geometry.md). |
| [PrimeEnvironment](../PrimeEnvironment.lean) | Environment Gram matrix, channel, exact decoder, necessary Knill–Laflamme condition and optimal one-use code dimension. |
| [PrimeClassBounds](../PrimeClassBounds.lean) | [Occupied prime periods and arithmetic bounds on residual classes](quantum-protection.md#counting-periods-and-whole-qubits). |
| [SpectrographResearch](../SpectrographResearch.lean) | M007 fixed-cutoff covariance, Dirichlet-series formula, continuation and exact zero and pole multiplicities. |
| [GeneralSpectrographResearch](../GeneralSpectrographResearch.lean) | Universal rectangular covariance and noncancellation, finite noisy covariance inversion, calibrated spectral correspondence, unknown-sign diagonal visibility and sparse identifiability, explicit real and rational inverse and correctness, full reciprocal-zeta series, exact ideal spectrum, auxiliary prime-product gaps, and conditional global polynomial precision with unconditional finite-range corollary (all verified). |
| [OscillationResearch](../OscillationResearch.lean) | M006 foundations: canonical variance, averaging, bounded correction, Dirichlet series, Mellin continuation, pole analysis and positive-measure Landau principle. |
| [OscillationZetaBridge](../OscillationZetaBridge.lean) | Verified Zeta23 adapter, unconditional poles, real-axis regularity, direct Landau application, quantitative boundary comparison and M006 energy and integral variance oscillation theorems. |
| [VarianceChallenge](../palomar/theorem-01/VarianceChallenge.lean) | Independent Mathlib-only theorem statement, one intentional placeholder. |
| [VarianceSolution](../palomar/theorem-01/VarianceSolution.lean) | Archived first statement's proof using the substantive library. |
| [OscillationChallenge](../palomar/theorem-02/OscillationChallenge.lean) | Independent Mathlib-only M006 statement, one intentional statement placeholder. |
| [OscillationSolution](../palomar/theorem-02/OscillationSolution.lean) | Proof of the registered M006 statement using the verified substantive library. |
| [SpectrographChallenge](../palomar/theorem-03/SpectrographChallenge.lean) | Mathlib-only M007 statement with a single statement placeholder. |
| [SpectrographSolution](../palomar/theorem-03/SpectrographSolution.lean) | M007 proof linking the independent definitions to the substantive spectrograph results. |
| [GeneralSpectrographChallenge](../palomar/theorem-04/GeneralSpectrographChallenge.lean) | Archived Mathlib-only Challenge with eight selected statements and fixed definitions, including the executable rational decoder. |
| [GeneralSpectrographSolution](../palomar/theorem-04/GeneralSpectrographSolution.lean) | Proof of all eight selected statements, with exact bridges from complete-period observations to the substantive arithmetic inverse and spectral results. |
| [AQCChallenge](../palomar/theorem-05/AQCChallenge.lean) | Registered Mathlib-only package with three selected statements and fixed physical and arithmetic definitions; strict comparison passed. |
| [AQCSolution](../palomar/theorem-05/AQCSolution.lean) | Solution connecting the three statements to the verified substantive proofs; strict independent verification passed in all three kernels. |
| [GeometryChallenge](../palomar/theorem-07/GeometryChallenge.lean) | Independent specification of the ten conclusions using Mathlib. |
| [GeometrySolution](../palomar/theorem-07/GeometrySolution.lean) | Translates the coordinate charts and derives all ten conclusions from the unified theorem. |
| [ProtectionChallenge](../palomar/theorem-08/ProtectionChallenge.lean) | Mathlib-only statement of optimal one-use quantum protection. |
| [ProtectionSolution](../palomar/theorem-08/ProtectionSolution.lean) | Transfers the proved dimension, qubit and counting results to the independent statement. |
| [MarginalChallenge](../palomar/theorem-06/MarginalChallenge.lean) | Mathlib-only formulation of the physical marginal theorem with an explicit finite-sum definition of full separability. |
| [MarginalSolution](../palomar/theorem-06/MarginalSolution.lean) | Proves the selected statement from the CRT marginal theorem, including equivalence of the two comparison classes. |
| [Zeta23.Defs](../Zeta23/Defs.lean) | Imported Zeta23 foundation; compilation and module kernel replay verified. |
| [Zeta23.Hypotheses](../Zeta23/Hypotheses.lean) | Imported Zeta23 foundation; compilation and module kernel replay verified. |
| [Zeta23.Defs.Counting](../Zeta23/Defs/Counting.lean) | Imported Zeta23 foundation; compilation and module kernel replay verified. |
| [Zeta23.Statement](../Zeta23/Statement.lean) | Imported Zeta23 foundation; compilation and module kernel replay verified. |
| [Zeta23.Prelude.InstancePriorities](../Zeta23/Prelude/InstancePriorities.lean) | Imported Zeta23 foundation; compilation and module kernel replay verified. |
| [Zeta23.Statement.Seam](../Zeta23/Statement/Seam.lean) | Imported Zeta23 foundation; compilation and module kernel replay verified. |
| [Zeta23.ZetaReflect](../Zeta23/ZetaReflect.lean) | Imported Zeta23 foundation; compilation and module kernel replay verified. |
| [Zeta23.Statement.SeamClosed](../Zeta23/Statement/SeamClosed.lean) | Imported Zeta23 foundation; compilation and module kernel replay verified. |
| [Zeta23.GammaFacts](../Zeta23/GammaFacts.lean) | Imported Gamma/Stirling foundation for Riemann–von Mangoldt; compilation and module kernel replay verified. |
| [Zeta23.GammaFacts.Series](../Zeta23/GammaFacts/Series.lean) | Imported Gamma/Stirling foundation for Riemann–von Mangoldt; compilation and module kernel replay verified. |
| [Zeta23.Analytic.Stirling](../Zeta23/Analytic/Stirling.lean) | Imported Gamma/Stirling foundation for Riemann–von Mangoldt; compilation and module kernel replay verified. |
| [Zeta23.GammaFacts.Mu](../Zeta23/GammaFacts/Mu.lean) | Imported Gamma/Stirling foundation for Riemann–von Mangoldt; compilation and module kernel replay verified. |
| [Zeta23.GammaFacts.IntMu](../Zeta23/GammaFacts/IntMu.lean) | Imported Gamma/Stirling foundation for Riemann–von Mangoldt; compilation and module kernel replay verified. |
| [Zeta23.GammaFacts.StirlingVert](../Zeta23/GammaFacts/StirlingVert.lean) | Imported Gamma/Stirling foundation for Riemann–von Mangoldt; compilation and module kernel replay verified. |
| [Zeta23.GammaFacts.Complete](../Zeta23/GammaFacts/Complete.lean) | Imported Gamma/Stirling foundation for Riemann–von Mangoldt; compilation and module kernel replay verified. |
| [Zeta23.FromPNTPlus.StrongPNTPrefix](../Zeta23/FromPNTPlus/StrongPNTPrefix.lean) | Imported PrimeNumberTheoremAnd auxiliary infrastructure; compilation and module kernel replay verified. |
| [Zeta23.FromPNTPlus.ResidueCalcOnRectangles](../Zeta23/FromPNTPlus/ResidueCalcOnRectangles.lean) | Imported PrimeNumberTheoremAnd auxiliary infrastructure; compilation and module kernel replay verified. |
| [Zeta23.FromPNTPlus.ZetaConj](../Zeta23/FromPNTPlus/ZetaConj.lean) | Imported PrimeNumberTheoremAnd auxiliary infrastructure; compilation and module kernel replay verified. |
| [Zeta23.FromPNTPlus.Rectangle](../Zeta23/FromPNTPlus/Rectangle.lean) | Imported PrimeNumberTheoremAnd auxiliary infrastructure; compilation and module kernel replay verified. |
| [Zeta23.FromPNTPlus.Tactic.AdditiveCombination](../Zeta23/FromPNTPlus/Tactic/AdditiveCombination.lean) | Imported PrimeNumberTheoremAnd auxiliary infrastructure; compilation and module kernel replay verified. |
| [Zeta23.FromPNTPlus.Auxiliary](../Zeta23/FromPNTPlus/Auxiliary.lean) | Imported PrimeNumberTheoremAnd auxiliary infrastructure; compilation and module kernel replay verified. |
| [Zeta23.FromPNTPlus.Fourier](../Zeta23/FromPNTPlus/Fourier.lean) | Imported PrimeNumberTheoremAnd auxiliary infrastructure; compilation and module kernel replay verified. |
| [Zeta23.FromPNTPlus.Mathlib.Analysis.SpecialFunctions.Log.Basic](../Zeta23/FromPNTPlus/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean) | Imported PrimeNumberTheoremAnd auxiliary infrastructure; compilation and module kernel replay verified. |
| [Zeta23.FromPNTPlus.EulerMaclaurin](../Zeta23/FromPNTPlus/EulerMaclaurin.lean) | Imported PrimeNumberTheoremAnd auxiliary infrastructure; compilation and module kernel replay verified. |
| [Zeta23.FromPNTPlus.Sobolev](../Zeta23/FromPNTPlus/Sobolev.lean) | Imported PrimeNumberTheoremAnd auxiliary infrastructure; compilation and module kernel replay verified. |
| [Zeta23.FromPNTPlus.ZetaBounds](../Zeta23/FromPNTPlus/ZetaBounds.lean) | Imported Riemann–von Mangoldt proof infrastructure; compilation and module kernel replay verified. |
| [Zeta23.Analytic.RectangleLogDeriv](../Zeta23/Analytic/RectangleLogDeriv.lean) | Imported Riemann–von Mangoldt proof infrastructure; compilation and module kernel replay verified. |
| [Zeta23.WeilEF.XiLogDeriv](../Zeta23/WeilEF/XiLogDeriv.lean) | Imported Riemann–von Mangoldt proof infrastructure; compilation and module kernel replay verified. |
| [Zeta23.RvM.Defs](../Zeta23/RvM/Defs.lean) | Imported Riemann–von Mangoldt proof infrastructure; compilation and module kernel replay verified. |
| [Zeta23.RvM.LocalCount](../Zeta23/RvM/LocalCount.lean) | Imported Riemann–von Mangoldt proof infrastructure; compilation and module kernel replay verified. |
| [Zeta23.RvM.GammaSide](../Zeta23/RvM/GammaSide.lean) | Imported Riemann–von Mangoldt proof infrastructure; compilation and module kernel replay verified. |
| [Zeta23.RvM.Backlund](../Zeta23/RvM/Backlund.lean) | Imported Riemann–von Mangoldt proof infrastructure; compilation and module kernel replay verified. |
| [Zeta23.RvM.Fold](../Zeta23/RvM/Fold.lean) | Imported Riemann–von Mangoldt proof infrastructure; compilation and module kernel replay verified. |
| [Zeta23.RvM.NcountWindow](../Zeta23/RvM/NcountWindow.lean) | Imported Riemann–von Mangoldt proof infrastructure; compilation and module kernel replay verified. |
| [Zeta23.RvM.ZetaGrowth](../Zeta23/RvM/ZetaGrowth.lean) | Imported Riemann–von Mangoldt proof infrastructure; compilation and module kernel replay verified. |
| [Zeta23.RvM.Halving](../Zeta23/RvM/Halving.lean) | Imported Riemann–von Mangoldt proof infrastructure; compilation and module kernel replay verified. |
| [Zeta23.RvM.BacklundDefs](../Zeta23/RvM/BacklundDefs.lean) | Imported Riemann–von Mangoldt proof infrastructure; compilation and module kernel replay verified. |
| [Zeta23.RvM.ReZeroCount](../Zeta23/RvM/ReZeroCount.lean) | Imported Riemann–von Mangoldt proof infrastructure; compilation and module kernel replay verified. |
| [Zeta23.RvM.CountByIntegral](../Zeta23/RvM/CountByIntegral.lean) | Imported Riemann–von Mangoldt proof infrastructure; compilation and module kernel replay verified. |
| [Zeta23.RvM.MainTerm](../Zeta23/RvM/MainTerm.lean) | Imported Riemann–von Mangoldt proof infrastructure; compilation and module kernel replay verified. |
| [Zeta23.RvM.Statement](../Zeta23/RvM/Statement.lean) | Imported Riemann–von Mangoldt proof infrastructure; compilation and module kernel replay verified. |

The two original substantive modules retain their established names and locations. The default comparison uses [quantum protection comparison](../palomar/theorem-08/comparator.json). The repository guard checks the exact file inventories and identities of all seven earlier packages. Seven packages have registry records (01, 02, 04, 05, 06, 07 and 08). Package 03 remains available for historical reproduction.

#### Quantum protection verification

[§1.1.8](../README.md#118-optimal-quantum-information-protection-in-truncated-prime-register-systems) · [Proof and intermediate results](quantum-protection.md) · [Challenge](../palomar/theorem-08/ProtectionChallenge.lean) · [Solution](../palomar/theorem-08/ProtectionSolution.lean) · [Configuration](../palomar/theorem-08/comparator.json) · [Formalization](../palomar/theorem-08/formalization.yaml)

The [development record](https://github.com/alexodas/TruncatedSieveFlux/blob/6d29ee7a98de9d68a8a8bf18d13231111ad11e5a/docs/work-in-progress.md) preserves the successful intermediate Lean checks reported during development.

- [b7218b8](https://github.com/alexodas/TruncatedSieveFlux/commit/b7218b8a281d4b73be5e2f16c2ea9da941f66c79) — Normalized environment overlap.
- [768349d](https://github.com/alexodas/TruncatedSieveFlux/commit/768349d8379d6370a35737cdc83e6d853609516b) — Channel step. [Action #755](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/51340738014) ran Lean alone.
- [0594d25](https://github.com/alexodas/TruncatedSieveFlux/commit/0594d25268315681654ebc426e305c26a93eda0a) — Coordinate recovery.
- [ba339ae](https://github.com/alexodas/TruncatedSieveFlux/commit/ba339ae813f2545b0391992107901f92469166d4) — Converse, first step.
- [6e5a9b8](https://github.com/alexodas/TruncatedSieveFlux/commit/6e5a9b8348301e991716b7cdbe7cfaf7e623de98) — Necessary condition.
- [65fe78e](https://github.com/alexodas/TruncatedSieveFlux/commit/65fe78e8fc67627342714b416de2b3d9dc22e5b4) — Dimension bound.
- [1b8a852](https://github.com/alexodas/TruncatedSieveFlux/commit/1b8a8525919c14028f9dadfb6b388d09617d7250) — Finite optimum.
- [fb48e5b](https://github.com/alexodas/TruncatedSieveFlux/commit/fb48e5b7107a04faba49f146dc0d90d27c6091df) — Prime specialization and ratio bound.
- [9b9306d](https://github.com/alexodas/TruncatedSieveFlux/commit/9b9306dbdf98cc2cedf25febc85e41237482d5e1) — Upper count.
- [a2c476a](https://github.com/alexodas/TruncatedSieveFlux/commit/a2c476ac13e326f2c6e34c4ff9e1a37c396e0f63) — Lower count.
- [fdb31fa](https://github.com/alexodas/TruncatedSieveFlux/commit/fdb31fa1253c714f676d8dfe2951ee1dae234ce3) — Whole-qubit law.

[Action #769](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/51390262202) at [bfd2b74](https://github.com/alexodas/TruncatedSieveFlux/commit/bfd2b747946b7079592b93872b2345432bd11310) compiled the unified theorem `SieveThreshold.CRT.Protection.optimal_prime_protection` and ran `lake env leanchecker PrimeClassBounds`. Comparison was skipped in that run.

[Action #770](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/51394352495) at [6d29ee7](https://github.com/alexodas/TruncatedSieveFlux/commit/6d29ee7a98de9d68a8a8bf18d13231111ad11e5a) ran only the new comparison and its prerequisites. The general verification job was skipped. The Mathlib-only Challenge selects `TruncatedSieveFluxProtectionComparator.optimal_prime_protection`. The Solution translates the chart and derives the statement from the unified theorem. Comparator passed with the permitted foundations `propext`, `Quot.sound` and `Classical.choice`. The independent kernels con-ron and nanoda accepted the Solution. This check is separate from registry acceptance and expert review.

[Action #771](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/51397223467) ran both full verification and independent comparison on [fc37b3c](https://github.com/alexodas/TruncatedSieveFlux/commit/fc37b3cba138060645db68930ef50f8ea4fb1940). The [earlier metadata](https://github.com/alexodas/TruncatedSieveFlux/blob/fc37b3cba138060645db68930ef50f8ea4fb1940/palomar/theorem-08/formalization.yaml) summarized the result in fewer words than §1.1.8. The revised account keeps the hypotheses, finite bounds and uniform qubit estimate in both places. The Lean statement, proof and comparison configuration are unchanged.

Run `bash scripts/check.sh palomar/theorem-08/comparator.json` for this package alone. The repository check compares the project name and literal description in `palomar/theorem-08/formalization.yaml` with §1.1.8. The scientific text ends before the proof links, figure and navigation. Schema validation remains a separate check.

**Registry record.** Palomar registered the [eighth principal result](../README.md#118-optimal-quantum-information-protection-in-truncated-prime-register-systems) on December 24, 2026 as [PALOMAR-2026-12-24-000146 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000146&version=1).

#### Logarithmic geometry verification

[Emergent Logarithmic Geometry and Asymptotic Separability in Prime-Register Quantum States](../README.md#117-emergent-logarithmic-geometry-and-asymptotic-separability-in-prime-register-quantum-states) is proved by `SieveThreshold.CRT.radial_geometry_separable_limit` in [PrimeMarginalCRT.lean](../PrimeMarginalCRT.lean) at [e6bd6a0](https://github.com/alexodas/TruncatedSieveFlux/commit/e6bd6a00c537d7d5bdbbbfb3884b196be5a2a357). The [intermediate verification history](logarithmic-geometry.md#intermediate-results) records the individual steps.

[Action #750](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/51196309356) passed verification and the [independent comparison](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/51196309356/job/158129533210) at [535a269](https://github.com/alexodas/TruncatedSieveFlux/commit/535a269e08637ead1aca48c1415aaf90e82750cb). The selected declaration is `TruncatedSieveFluxGeometryComparator.radial_geometry_separable_limit`. Its reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The [comparison history](logarithmic-geometry.md#independent-comparison) distinguishes the skipped job in #747 and the failures in #748 and #749 from the successful run.

Run only this comparison with `bash scripts/check.sh palomar/theorem-07/comparator.json`. See the [configuration](../palomar/theorem-07/comparator.json) and [formalization metadata](../palomar/theorem-07/formalization.yaml). Independent scientific review is separate from registration.

**Registry record.** Palomar registered the [seventh principal result](../README.md#117-emergent-logarithmic-geometry-and-asymptotic-separability-in-prime-register-quantum-states) on December 23, 2026 as [PALOMAR-2026-12-23-000110 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000110&version=1).

#### Prime marginal verification

[Run 687](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50831323779) on [447efa1](https://github.com/alexodas/TruncatedSieveFlux/commit/447efa1f3d0875d26dee80c68215f6dbc6ccc73b) passed the source and package guards, repository build and kernel replay. The [verification job](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50831323779/job/156879177648) explicitly built and replayed the [original Threshold module](https://github.com/alexodas/TruncatedSieveFlux/blob/447efa1f3d0875d26dee80c68215f6dbc6ccc73b/Threshold.lean). Its ten printed dependency reports list only subsets of `propext`, `Classical.choice` and `Quot.sound`. This evidence covers the [scalar lemmas and conditional certificates](prime-marginal-details.md#proof-and-supporting-results) at that revision. Comparator was skipped. Later extensions require their own checks.

The project lead reported a successful research-branch Action for [bbcfde8](https://github.com/alexodas/TruncatedSieveFlux/commit/bbcfde897c3a790f38d6ca715acc2a0ec8b809b5). The [PrimeMarginal module](../PrimeMarginal.lean) passed local compilation and `leanchecker PrimeMarginal` with the pinned Lean and Mathlib versions. The printed dependencies of `SieveThreshold.uniform_prime_marginal_bound` are `propext`, `Classical.choice` and `Quot.sound`. To reproduce the focused check with dependencies available, run `lake build PrimeMarginal` and `lake env leanchecker PrimeMarginal`. This is separate from the earlier repository run. That run predates the physical extension and the comparison package.

The [physical extension](../PrimeMarginalCRT.lean) passed local Lean compilation and kernel replay with the pinned versions. Its dependencies include `QuantumRegisterResearch` and `PrimeMarginal`. The printed reports for `SieveThreshold.CRT.compressed_physical`, `SieveThreshold.CRT.transpose_compress` and `SieveThreshold.CRT.physical_prime_marginal_bound` list only `propext`, `Classical.choice` and `Quot.sound`. Reproduce the focused check with `lake build PrimeMarginalCRT` and `lake env leanchecker PrimeMarginalCRT`. The project lead reported that **Action #689** passed on the research branch for [fb35a6d](https://github.com/alexodas/TruncatedSieveFlux/commit/fb35a6d705572014565c1061ad5c151fc12784ae). This establishes the repository build and replay record for the physical theorem before packaging. The new candidate requires separate verification.

<a id="prime-marginal-candidate"></a>

#### Palomar registration — Prime marginals

Palomar registered [A Logarithmic Lower Bound for Entanglement in Prime Marginals](../README.md#116-a-logarithmic-lower-bound-for-entanglement-in-prime-marginals) on December 22, 2026 as [PALOMAR-2026-12-22-000045 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000045&version=1). The [comparison package](../palomar/theorem-06/) contains the statement, solution and verification configuration.

The [statement](../palomar/theorem-06/MarginalChallenge.lean) and [proof](../palomar/theorem-06/MarginalSolution.lean) select one declaration, `TruncatedSieveFluxMarginalComparator.physical_prime_marginal_bound`. The [scientific account](prime-marginal-details.md#12130-statement-and-scope) is consolidated in [§1.1.6](../README.md#116-a-logarithmic-lower-bound-for-entanglement-in-prime-marginals). The Challenge imports only Mathlib and contains one deliberate statement placeholder. The Solution uses the physical register and the CRT proof, with no import of the Challenge. It identifies the physical projection, the distance sets and finite-sum separability, and derives the exponent s−1 from nontriviality of the split.

**Local evidence.** Both modules compiled with the pinned toolchain and local dependency cache. The Solution passed kernel replay. Its selected declaration depends only on `propext`, `Classical.choice` and `Quot.sound`. A separate diagnostic compared the elaborated public definitions, auxiliary statements with their proofs and the selected theorem type in the two environments. The printed terms agreed. The diagnostic is separate from the independent check below.

For the focused build, run these commands from the repository root.

```bash
python3 scripts/check-repository.py
lake build MarginalChallenge MarginalSolution
lake env leanchecker MarginalSolution
```

The project lead confirmed the successful focused Action on [e11b278](https://github.com/alexodas/TruncatedSieveFlux/commit/e11b27880798671727b5d40a55934c605fcb082a). This covers the candidate build and Solution replay. [Action #691](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50890365267) on [d587489](https://github.com/alexodas/TruncatedSieveFlux/commit/d5874896f5e8da2e26b0fb341ddc966f7ca43b01) passed the [theorem-06 Comparator job](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50890365267/job/157084886799), including the independent kernels step. The full repository replay job was skipped as intended. The [metadata at verification time](https://github.com/alexodas/TruncatedSieveFlux/blob/d5874896f5e8da2e26b0fb341ddc966f7ca43b01/palomar/theorem-06/formalization.yaml) predates the comparison. The current metadata matches the title and scientific text in [§1.1.6](../README.md#116-a-logarithmic-lower-bound-for-entanglement-in-prime-marginals), records the outcome and links all four earlier project registrations. The Challenge, Solution and Comparator configuration are unchanged. Registration does not establish mathematical originality or constitute independent specialist review.

**Package paths.** Use the root Lake project, [palomar/theorem-06/comparator.json](../palomar/theorem-06/comparator.json) and [palomar/theorem-06/formalization.yaml](../palomar/theorem-06/formalization.yaml). The metadata was checked against the [v0.4 schema](https://github.com/mathlib-initiative/formalization.yaml/blob/main/schema/v0.4.schema.json). The script accepts `bash scripts/check.sh palomar/theorem-06/comparator.json` for a separate strict comparison. The workflow offers `run_marginal_comparator=true` on revisions with that input. Select `comparator_only=true` with it to build and compare just the candidate and its dependencies. See [current comparison instructions](#45-running-independent-verification) for the default.

### 4.2. Lean toolchain and build commands

[↑ Back to table of contents](../README.md#table-of-contents)

The pinned Lean version is **4.35.0-rc2** in [lean-toolchain](../lean-toolchain); the Mathlib revision and dependency lock are in [lakefile.toml](../lakefile.toml) and [lake-manifest.json](../lake-manifest.json). Do not run `lake update` during routine verification.

```bash
python3 scripts/check-repository.py
lake exe cache get
lake build Zeta23 SieveSupport VarianceResearch ArithmeticQuantumResearch QuantumRegisterResearch Threshold PrimeMarginal PrimeMarginalCRT PrimeEnvironment PrimeClassBounds SpectrographResearch GeneralSpectrographResearch OscillationResearch OscillationZetaBridge VarianceChallenge VarianceSolution OscillationChallenge OscillationSolution SpectrographChallenge SpectrographSolution GeneralSpectrographChallenge GeneralSpectrographSolution AQCChallenge AQCSolution MarginalChallenge MarginalSolution GeometryChallenge GeometrySolution ProtectionChallenge ProtectionSolution
lake env leanchecker SieveSupport
lake env leanchecker VarianceResearch
lake env leanchecker ArithmeticQuantumResearch
lake env leanchecker QuantumRegisterResearch
lake env leanchecker Threshold
lake env leanchecker PrimeMarginal
lake env leanchecker PrimeMarginalCRT
lake env leanchecker PrimeEnvironment
lake env leanchecker PrimeClassBounds
lake env leanchecker GeometrySolution
lake env leanchecker ProtectionSolution
lake env leanchecker SpectrographResearch
lake env leanchecker GeneralSpectrographResearch
lake env leanchecker SpectrographSolution
lake env leanchecker GeneralSpectrographSolution
lake env leanchecker AQCSolution
lake env leanchecker MarginalSolution
lake env leanchecker OscillationResearch
lake env leanchecker OscillationZetaBridge
lake env leanchecker VarianceSolution
lake env leanchecker OscillationSolution
lake env leanchecker Zeta23.Defs
lake env leanchecker Zeta23.Hypotheses
lake env leanchecker Zeta23.Defs.Counting
lake env leanchecker Zeta23.Statement
lake env leanchecker Zeta23.Prelude.InstancePriorities
lake env leanchecker Zeta23.Statement.Seam
lake env leanchecker Zeta23.ZetaReflect
lake env leanchecker Zeta23.Statement.SeamClosed
lake env leanchecker Zeta23.GammaFacts
lake env leanchecker Zeta23.GammaFacts.Series
lake env leanchecker Zeta23.Analytic.Stirling
lake env leanchecker Zeta23.GammaFacts.Mu
lake env leanchecker Zeta23.GammaFacts.IntMu
lake env leanchecker Zeta23.GammaFacts.StirlingVert
lake env leanchecker Zeta23.GammaFacts.Complete
lake env leanchecker Zeta23.FromPNTPlus.StrongPNTPrefix
lake env leanchecker Zeta23.FromPNTPlus.ResidueCalcOnRectangles
lake env leanchecker Zeta23.FromPNTPlus.ZetaConj
lake env leanchecker Zeta23.FromPNTPlus.Rectangle
lake env leanchecker Zeta23.FromPNTPlus.Tactic.AdditiveCombination
lake env leanchecker Zeta23.FromPNTPlus.Auxiliary
lake env leanchecker Zeta23.FromPNTPlus.Fourier
lake env leanchecker Zeta23.FromPNTPlus.Mathlib.Analysis.SpecialFunctions.Log.Basic
lake env leanchecker Zeta23.FromPNTPlus.EulerMaclaurin
lake env leanchecker Zeta23.FromPNTPlus.Sobolev
lake env leanchecker Zeta23.FromPNTPlus.ZetaBounds
lake env leanchecker Zeta23.Analytic.RectangleLogDeriv
lake env leanchecker Zeta23.WeilEF.XiLogDeriv
lake env leanchecker Zeta23.RvM.Defs
lake env leanchecker Zeta23.RvM.LocalCount
lake env leanchecker Zeta23.RvM.GammaSide
lake env leanchecker Zeta23.RvM.Backlund
lake env leanchecker Zeta23.RvM.Fold
lake env leanchecker Zeta23.RvM.NcountWindow
lake env leanchecker Zeta23.RvM.ZetaGrowth
lake env leanchecker Zeta23.RvM.Halving
lake env leanchecker Zeta23.RvM.BacklundDefs
lake env leanchecker Zeta23.RvM.ReZeroCount
lake env leanchecker Zeta23.RvM.CountByIntegral
lake env leanchecker Zeta23.RvM.MainTerm
lake env leanchecker Zeta23.RvM.Statement
```

The cache is an optional speed-up, not a substitute for compilation and kernel checking.

### 4.3. Palomar and independent statement verification

[↑ Back to table of contents](../README.md#table-of-contents)

The first registered result, `TruncatedSieveFluxComparator.variance_asymptotic`, has a historical comparison package. The current default is the [quantum protection comparison](../palomar/theorem-08/comparator.json). The [registered ideal arithmetic spectrometer](#ideal-arithmetic-spectrometer-verification) is archived. Historical configurations remain explicitly selectable locally. [Running independent verification](#45-running-independent-verification) · [M007 independent comparison candidate](#m007-independent-comparison-candidate)

The first principal result was submitted as one statement in
[VarianceChallenge.lean](../palomar/theorem-01/VarianceChallenge.lean):

    TruncatedSieveFluxComparator.variance_asymptotic

The Challenge imports only Mathlib and defines the Möbius function,
fractional-part sum, mean and variance directly. It does not import the
research proof. Its one intentional `sorry` is the statement placeholder
required by Comparator.

[VarianceSolution.lean](../palomar/theorem-01/VarianceSolution.lean) repeats those definitions
and proves the statement by an exact bridge to the research module.
The main proof and its supporting arithmetic are in
[VarianceResearch.lean](../VarianceResearch.lean) and
[SieveSupport.lean](../SieveSupport.lean). Neither completed proof module
nor the Comparator solution is intended to contain a `sorry` or custom
axiom. The only permitted foundational axioms in the Comparator
configuration are `propext`, `Quot.sound` and `Classical.choice`.

Theorem 1 has its own [Comparator configuration](../palomar/theorem-01/comparator.json)
and [formalization metadata](../palomar/theorem-01/formalization.yaml). The configuration
selects the headline theorem, including the explicit lower bound C ≥ 1/384 for the leading variance coefficient (see [§1.1.1](../README.md#111-positive-linear-variance-law-for-periodic-möbius-rounding-errors)).
The original registration files are preserved without changes in this folder.
The public Palomar record remains tied to its original, immutable submission.

The independent check command in §4.5 requires Linux sandbox prerequisites and the external
kernel binaries supplied by the pinned toolchain. GitHub Actions runs the build and module kernel replay for research changes; independent Comparator checks with NanoDa and con-ron are conditional (see §4.5).
The dedicated configuration passed in
[run 47723920545](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/47723920545),
including Lean build, module kernel replay and independent-kernel
Comparator. Only the headline theorem is selected as a named Comparator
claim; its proof dependencies are checked as part of that comparison.
See [Actions](https://github.com/alexodas/TruncatedSieveFlux/actions)
for verification of later snapshots.

The registered version remains available at its original commit. On the
current repository layout, the configuration and metadata are located in
`palomar/theorem-01/`. The current CI checks the integrity of the relocated package; conditional independent verification uses those same files. It does not change the original registry entry.

The full mathematical proof passed in [run 47722281906](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/47722281906). The reorganized package passed in [run 47796553157](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/47796553157). The registration is [PALOMAR-2026-12-07-000028, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000028&version=1), submitted from the immutable [commit a83465bf056496334a1af008d3295a52a99917fb](https://github.com/alexodas/TruncatedSieveFlux/tree/a83465bf056496334a1af008d3295a52a99917fb). The original four package files are preserved byte-for-byte; the current layout does not alter that entry.

<details>
<summary>Exact preserved registry-facing project description (historical notation retained)</summary>

A Lean 4 proof that the variance of the signed fractional-part sum E_B(m) = sum_{1 <= d <= B} mu(d) * (m mod d)/d grows linearly: V_B = C B + O(sqrt(B)), with C >= 1/384 > 0. More precisely, universal constants C and K satisfy |V_B - C B| <= K sqrt(B) for every positive integer B and every positive averaging period divisible by all integers from 1 to B. The proof turns the exact GCD covariance identity into a uniform squarefree counting problem, controls the sum of errors by a convergent divisor series, and uses Jordan's totient to prove positivity. It is unconditional and goes beyond the finite covariance identity by determining the leading order of the fluctuations. The same GCD quadratic form is studied in Azimifard's arXiv:2611.00525, which states a 2/3+epsilon remainder; this development proves a square-root remainder. No priority, optimality or publication-level novelty claim is made. This is an AI-assisted research experiment initiated and directed by Alessandro Odasso, a non-professional mathematician and repository maintainer. GPT-6 performed substantial mathematical exploration and Lean proof construction under his direction. Independent expert mathematical review remains pending.

</details>

The M006 finite-cutoff averaging foundations in `OscillationResearch.lean`
passed compilation and module kernel replay in
[run 48063856505](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48063856505)
on commit [d451e5b](https://github.com/alexodas/TruncatedSieveFlux/commit/d451e5be76b4d04487b0e82daa175fc062f76870).
The independent Comparator check of the first registered theorem also passed.
The exact integral representation subsequently passed compilation and
module kernel replay in [run 48066529195](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48066529195)
on commit [5ed212a](https://github.com/alexodas/TruncatedSieveFlux/commit/5ed212afb8997132dcee2add1c8ff3dfebfb89fa).
The independent Comparator job also passed. The conditional transfer of
quarter-power oscillations passed compilation and module kernel replay in
[run 48068469156](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48068469156)
on commit [3a1f320](https://github.com/alexodas/TruncatedSieveFlux/commit/3a1f320ac5909586af21437c1f49cdef0f8678d8);
the existing Comparator claim also passed. The finite Riesz sum representation passed compilation and module kernel
replay in [run 48074012680](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48074012680)
on commit [9413e48](https://github.com/alexodas/TruncatedSieveFlux/commit/9413e486bde8e581af6258ca9575393cef84a2de).
The existing Comparator claim also passed. The arithmetic formula for the Dirichlet coefficients passed compilation
and module kernel replay in [run 48083843237](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48083843237)
on commit [497e63d](https://github.com/alexodas/TruncatedSieveFlux/commit/497e63dfb0011c813030f080617f25baebe5b905).
The existing Comparator claim also passed. The common-factor triple expansion and its absolute convergence passed
compilation and module kernel replay in [run 48090008151](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48090008151)
on commit [36a5390](https://github.com/alexodas/TruncatedSieveFlux/commit/36a53900fc1ae42c2a557858192d4c2db9875dbe).
The existing Comparator claim also passed. The identification and regrouping of the coefficient series passed
compilation and module kernel replay in [run 48092264221](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48092264221)
on commit [6671713](https://github.com/alexodas/TruncatedSieveFlux/commit/667171380678e1d1456b591b2aff0ff9f4eb438c).
The existing Comparator claim also passed. The squarefree common-factor Euler product passed compilation and module kernel replay in
[run 48093617189](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48093617189)
on commit [3184dcd](https://github.com/alexodas/TruncatedSieveFlux/commit/3184dcd779ce0e894301ebb30b4753c9af1b7b1c).
The existing Comparator claim also passed. The updated research workflow passed
the ordinary verification checks in [run 48095545682](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48095545682)
on commit [4eb29d5](https://github.com/alexodas/TruncatedSieveFlux/commit/4eb29d5b9cd62b4641a336777f791629e18c544f).
The zeta quotient and the finite excluded-prime correction passed compilation and
module kernel replay in [run 48100713945](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48100713945)
on commit [d9cc0c5](https://github.com/alexodas/TruncatedSieveFlux/commit/d9cc0c58041623c38317879ba95e3d074e74fd3c).
In these two runs, the archived Comparator was skipped as intended.
The factorization of the energy Dirichlet series passed compilation and module kernel replay
in [run 48102269742](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48102269742)
on commit [c24410f](https://github.com/alexodas/TruncatedSieveFlux/commit/c24410f010947e723f1e6dd96f4806ad0f8ab791).
The archived Comparator was skipped as intended.
The uniform subpolynomial estimate for the finite prime correction passed compilation and
module kernel replay in [run 48106225442](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48106225442)
on commit [ab4bb57](https://github.com/alexodas/TruncatedSieveFlux/commit/ab4bb57f776d4976387cd8274d8e283e5634e9dd).
The archived Comparator was skipped as intended.
The absolute and uniform convergence and half-plane boundedness of the arithmetic factor
passed compilation and module kernel replay in [run 48108442309](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48108442309)
on commit [91b715f](https://github.com/alexodas/TruncatedSieveFlux/commit/91b715fbaa683f5a1ec2e85a8a80582880908d85).
The archived Comparator was skipped as intended.
Holomorphy of the arithmetic factor throughout the open positive half-plane passed compilation and
module kernel replay in [run 48110399663](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48110399663)
on commit [265886f](https://github.com/alexodas/TruncatedSieveFlux/commit/265886f2422200192a63a7c5ed0abdeb96f5fcf7).
The archived Comparator was skipped as intended.
The exponential rightward decay, uniform limit and positive modulus bound for the arithmetic factor
passed compilation and module kernel replay in [run 48112059779](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48112059779)
on commit [4cb2d4d](https://github.com/alexodas/TruncatedSieveFlux/commit/4cb2d4dfcac6f281736e77904c411c4c9fda7dda).
The archived Comparator was skipped as intended.
The local Jensen zero-count bound and geometric strip cover passed compilation and
module kernel replay in [run 48114752115](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48114752115)
on commit [39ef060](https://github.com/alexodas/TruncatedSieveFlux/commit/39ef0608c8f83218ebeafbb71a9530df4a701fe7).
The archived Comparator was skipped as intended.
The global linear multiplicity bound for zeros of the arithmetic factor in a fixed positive strip
passed compilation and module kernel replay in [run 48118578982](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48118578982)
on commit [929c42f](https://github.com/alexodas/TruncatedSieveFlux/commit/929c42fd33175e0b8ccdda08de9438071cdf6016).
The archived Comparator was skipped as intended.
The finite-order and meromorphic multiplicity-balance results, together with the conditional
non-cancellation criterion, passed compilation and module kernel replay in
[run 48121400244](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48121400244)
on commit [81bf64c](https://github.com/alexodas/TruncatedSieveFlux/commit/81bf64c3c26984f2a58de80037c5a341e5b7d68b).
The archived Comparator was skipped as intended.
The finite zeta zero windows, local order properties and conditional half-strip
multiplicity comparison passed compilation and module kernel replay in
[run 48124925261](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48124925261)
on commit [e3f87b0](https://github.com/alexodas/TruncatedSieveFlux/commit/e3f87b021909f7dd043b5d2b17cd77be7712166d).
The archived Comparator was skipped as intended.
The dyadic candidate-set comparison and conditional unbounded-pole implication passed
compilation and module kernel replay in [run 48127379258](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48127379258)
on commit [9a8b709](https://github.com/alexodas/TruncatedSieveFlux/commit/9a8b709b65a9ce0eac9b42177659143d56b2403d).
The archived Comparator was skipped as intended.
The nonvanishing analytic functional multiplier and local order transport under
z ↦ 1−z passed compilation and module kernel replay in
[run 48130985341](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48130985341)
on commit [3364521](https://github.com/alexodas/TruncatedSieveFlux/commit/3364521404d4f8bb9e6af3fd2623ea4a5a2bc31c).
The archived Comparator was skipped as intended.
The unconditional conjugation and reflection symmetry results and the pole implication
with only the dyadic count premise passed compilation and module kernel replay in
[run 48134351883](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48134351883)
on commit [92d1cab](https://github.com/alexodas/TruncatedSieveFlux/commit/92d1cabe6485f02205a95df3c3d8a4d60bd7ac27).
The archived Comparator was skipped as intended.
The open-strip count equivalence, multiplicity compatibility and reduction of the
logarithmic error bound passed compilation and module kernel replay in
[run 48138186731](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48138186731)
on commit [27af8ec](https://github.com/alexodas/TruncatedSieveFlux/commit/27af8ec52ecaa9e301b89df826ba297307326529).
The archived Comparator was skipped as intended.
The precise classical dyadic estimate interface and its implication of unbounded poles
passed compilation and module kernel replay in
[run 48140354454](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48140354454)
on commit [0786c52](https://github.com/alexodas/TruncatedSieveFlux/commit/0786c5272151a8bc1fdb80dab9e79f8eb45a9b15).
The archived Comparator was skipped as intended.
The first eight Zeta23 foundation modules passed compilation and module kernel replay
in the verify job of [run 48141666239](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48141666239)
on commit [61721cb](https://github.com/alexodas/TruncatedSieveFlux/commit/61721cb6bcb2c09a92b3b1c5ea4f03fe78da441a).
The archived Comparator was still running when the verification job was checked.
The seven Gamma and Stirling modules passed compilation and module kernel replay,
and the archived Comparator also passed, in
[run 48143065349](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48143065349)
on commit [b45aacc](https://github.com/alexodas/TruncatedSieveFlux/commit/b45aacc08d68aadca6c124ac4829dbd44c4708cd).
The ten FromPNTPlus auxiliary modules passed compilation and module kernel replay in
[run 48146738653](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48146738653)
on commit [db98180](https://github.com/alexodas/TruncatedSieveFlux/commit/db98180e48b8d8b9de442ea9bda9db0fb80fc4b9).
The archived Comparator was skipped as intended.
The complete 41-module Zeta23 source closure passed compilation, module kernel replay
and transitive foundational-dependency inspection in
[run 48156080060](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48156080060)
on commit [88a10c0](https://github.com/alexodas/TruncatedSieveFlux/commit/88a10c0e5af126005ca658ff5bc6e9de8b75e27b).
The actual log output for both `Zeta23.RvM.rvM_main` and
`Zeta23.gammaFacts` lists exactly propext, Classical.choice and Quot.sound.
The archived Comparator was skipped as intended.
The square-root growth bound for the averaged energy remainder passed
compilation and module kernel replay in
[run 48164468338](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48164468338)
on commit [3c16fdc](https://github.com/alexodas/TruncatedSieveFlux/commit/3c16fdc03ae966f62ad7bf6469fb3fa04cb48cfd).
The archived Comparator was skipped as intended.
The integrability and exact evaluation of the first-Riesz Mellin kernel
passed compilation and module kernel replay in
[run 48167823797](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48167823797)
on commit [a8dda61](https://github.com/alexodas/TruncatedSieveFlux/commit/a8dda61fdb41b1fe19a47477c6b701bf58778d71).
The archived Comparator was skipped as intended.
The absolute integral control and zero extension of the first-Riesz kernel
passed compilation and module kernel replay in
[run 48170711166](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48170711166)
on commit [f02ae7b](https://github.com/alexodas/TruncatedSieveFlux/commit/f02ae7b98ca0261045af0269e45aea31b7015f24).
The archived Comparator was skipped as intended.
The absolute coefficient convergence and termwise Mellin–Riesz integration
passed compilation and module kernel replay in
[run 48173425793](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48173425793)
on commit [ba6cb68](https://github.com/alexodas/TruncatedSieveFlux/commit/ba6cb6837bf3a6bfc1f27e19acaabe9330f8243d).
The archived Comparator was skipped as intended.
The pointwise Riesz kernel identification, absolute integrability, and
centered averaged energy Mellin identity passed compilation and module kernel replay in
[run 48176932362](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48176932362)
on commit [5c41ca6](https://github.com/alexodas/TruncatedSieveFlux/commit/5c41ca6755f6fc7ee0e371a6d21685442fdc2b82).
The archived Comparator was skipped as intended.
The holomorphy of the centered remainder Mellin transform on Re z > 1/2
passed compilation and module kernel replay in
[run 48179605278](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48179605278)
on commit [04a2585](https://github.com/alexodas/TruncatedSieveFlux/commit/04a2585c7a850474839e243ba15e465e7aa03af5).
The archived Comparator was skipped as intended.
The centered meromorphic continuation on Re z > 0 and preservation of nonreal
pole orders passed compilation and module kernel replay in
[run 48181766863](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48181766863)
on commit [b7329b1](https://github.com/alexodas/TruncatedSieveFlux/commit/b7329b1823d38efc94e74f8f4832b9e639c3809c).
The archived Comparator was skipped as intended.
Meromorphic uniqueness on Re z > 1/2 and removability at one and one half
passed compilation and module kernel replay in
[run 48184271987](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48184271987)
on commit [94c5935](https://github.com/alexodas/TruncatedSieveFlux/commit/94c5935561b3cef3676e7ef8286b348fd368e7c8).
The archived Comparator was skipped as intended.
Positive real-axis regularity and unbounded nonreal poles of the centered
continuation passed compilation and module kernel replay in
[run 48186475476](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48186475476)
on commit [03cbc70](https://github.com/alexodas/TruncatedSieveFlux/commit/03cbc7049099122ecdeee80c28a8e0930c2b3e6d).
The archived Comparator was skipped as intended.
The positive exponential transform convergence and moment-series criterion
passed compilation and module kernel replay in
[run 48188745822](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48188745822)
on commit [fc8f85d](https://github.com/alexodas/TruncatedSieveFlux/commit/fc8f85d582d9afde8ed88db319df58a273bc7064).
The archived Comparator was skipped as intended.
Landau's finite convergence boundary principle for positive exponential
transforms passed compilation and module kernel replay in
[run 48192384175](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48192384175)
on commit [c99f7b1](https://github.com/alexodas/TruncatedSieveFlux/commit/c99f7b1775d54852bf553c76ea2b528795fbb6f3).
The archived Comparator was skipped as intended.
Forced convergence up to a regular real threshold, meromorphic germ
uniqueness, and exclusion of interior poles passed compilation and module
kernel replay in
[run 48194702759](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48194702759)
on commit [5667466](https://github.com/alexodas/TruncatedSieveFlux/commit/56674667268987b55ffacb40fc35c107bfd68a86).
The archived Comparator was skipped as intended.
The positive measure bridge for a one-sided energy remainder bound,
including the equivalence of genuine integrability, passed compilation and
module kernel replay in
[run 48196849398](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48196849398)
on commit [ba65b53](https://github.com/alexodas/TruncatedSieveFlux/commit/ba65b53b638e21ac5e20ea89bb639a439169a9f4).
The archived Comparator was skipped as intended.
The explicit reflected Mellin continuation of the positive exponential
transform, its initial convergence and the reflection of meromorphic orders
passed compilation and module kernel replay in
[run 48198488923](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48198488923)
on commit [27727c6](https://github.com/alexodas/TruncatedSieveFlux/commit/27727c687ecf53d6306e9c1431162be2657cc6d7).
The archived Comparator was skipped as intended.
The direct application of the positive-measure Landau principle, the exclusion
of interior poles, the quantitative comparison at a nonreal boundary pole,
and the unconditional two-sided energy and integral variance oscillation
theorems passed compilation (8,984 build jobs) and kernel replay of every
completed module in
[run 48204123924](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48204123924)
on commit [d70293f](https://github.com/alexodas/TruncatedSieveFlux/commit/d70293fcc9ac9ac43a956398c9c26f4674c0b267).
The registered-package integrity, source inventory and proof-hole checks passed.
The build log reports exactly the following transitive dependencies for both
`TruncatedSieveFlux.energy_quarterPower_oscillation` and
`TruncatedSieveFlux.variance_quarterPower_oscillation_integral`:
`propext`, `Classical.choice`, `Quot.sound`. The Riemann–von Mangoldt
input audit also passed with those same three foundations. The selected
Comparator for the first registered result was skipped, as intended for
ordinary research edits; at that historical stage no independent comparison of M006 had been run.
The M006 results were originally recorded in Chapter 2 and are now consolidated in §1.1.2 and §1.2.9. These runs certify their respective
snapshots, not subsequent proof-relevant changes.

For the M006 analytic dependency audit, the pinned Mathlib provides
`AnalyticOnNhd.circleAverage_log_norm` in
[Complex/JensenFormula.lean](https://github.com/leanprover-community/mathlib4/blob/v4.35.0-rc2/Mathlib/Analysis/Complex/JensenFormula.lean)
and `analyticOn_riemannZeta`, `riemannZeta_one_sub` in
[RiemannZeta.lean](https://github.com/leanprover-community/mathlib4/blob/v4.35.0-rc2/Mathlib/NumberTheory/LSeries/RiemannZeta.lean).
The external Apache-2.0 Zeta23 archive contains
[`Zeta23.RvM.rvM_main`](https://github.com/PalomarArchive/anthropics--zeta-23-lean--94784dd69547/blob/main/Zeta23/RvM/MainTerm.lean),
a dyadic zero-count estimate with logarithmic error, taking a `GammaFacts`
argument; [`Zeta23.gammaFacts`](https://github.com/PalomarArchive/anthropics--zeta-23-lean--94784dd69547/blob/main/Zeta23/GammaFacts/Complete.lean)
constructs that argument unconditionally in the external development.
[`zeta_reflect_zero` and `zeta_mult_reflect`](https://github.com/PalomarArchive/anthropics--zeta-23-lean--94784dd69547/blob/main/Zeta23/ZetaReflect.lean)
address zero reflection and multiplicities. This is a source-level
dependency identification only: Zeta23 uses Lean/Mathlib 4.33.0-rc2,
whereas this project uses 4.35.0-rc2. The initial identification did not establish the transitive dependency closure,
axiom audit, adaptation or build compatibility. No external module was imported.

The source-level dependency closure for the two entry points
`Zeta23.RvM.riemannVonMangoldt` and `Zeta23.gammaFacts` was subsequently
traced at the immutable [Zeta23 revision cec57f9](https://github.com/PalomarArchive/anthropics--zeta-23-lean--94784dd69547/tree/cec57f919ccf34e5fa5372b4ba332f7c848bbb6e).
The 41 distinct local modules identified (excluding Mathlib and Batteries)
are listed below by path relative to the `Zeta23/` directory, omitting
the `.lean` suffix:

- RvM: Statement, MainTerm, Defs, LocalCount, GammaSide, Backlund, Fold,
  NcountWindow, ZetaGrowth, Halving, BacklundDefs, ReZeroCount, CountByIntegral.
- GammaFacts: GammaFacts (root), Complete, Mu, IntMu, StirlingVert, Series.
- Analytic: RectangleLogDeriv, Stirling.
- Other roots: Defs, Defs/Counting, Hypotheses, Statement, Statement/Seam,
  Statement/SeamClosed, ZetaReflect, Prelude/InstancePriorities, WeilEF/XiLogDeriv.
- FromPNTPlus: StrongPNTPrefix, ResidueCalcOnRectangles, ZetaConj, Rectangle,
  Tactic/AdditiveCombination, ZetaBounds, Auxiliary, Fourier,
  Mathlib/Analysis/SpecialFunctions/Log/Basic, EulerMaclaurin, Sobolev.

These modules include upstream PrimeNumberTheoremAnd code. Preserve the
original file headers and both upstream and archive attribution,
including the archive's [LICENSE](https://github.com/PalomarArchive/anthropics--zeta-23-lean--94784dd69547/blob/cec57f919ccf34e5fa5372b4ba332f7c848bbb6e/LICENSE)
and [NOTICE](https://github.com/PalomarArchive/anthropics--zeta-23-lean--94784dd69547/blob/cec57f919ccf34e5fa5372b4ba332f7c848bbb6e/NOTICE).
An initial line-oriented source screen found no active proof placeholders
or new foundational declarations in the inspected closure; the two
declarations named `qc` and `hqc` in the additive-combination tactic
are part of a fenced example inside a block comment. This is not a
parser-based or transitive kernel audit. The existing conservative
repository guard also scans comments, so any future import must reconcile
that guard with preserved attribution and document the treatment of
comment-only matches; do not silently weaken proof checking.

The exact count bridge is now verified in §1.2.7.6, including open-strip
boundaries, half-open height endpoints and agreement of analytic and
meromorphic multiplicities. Zeta23's `rvM_main` estimate uses
`zetaZeroConfig.N`, which is equal to `Ncount` by `zetaZeroConfig_N`;
the estimate's leading logarithm is `ell1 T = log(T/(2π)) + 2 log 2 − 1`.
The integration proceeded in stages, with a pinned, license-preserving source closure, an explicit Lake inventory, compilation, kernel replay and an axiom audit of the count theorem on the project's existing toolchain. The first eight foundational modules are now staged as explicit Lake
roots (see §4.1), with the original Apache-2.0 [LICENSE](../Zeta23/LICENSE)
and [NOTICE](../Zeta23/NOTICE). Seven module blobs are unchanged from the
pinned archive; in Hypotheses.lean only two descriptive comment phrases
are reworded, with a modification notice, to retain the conservative
textual guard without an exception. All eight roots have passed compilation and module kernel replay.
The second staged block comprises seven unmodified archive modules for
Gamma facts, digamma series, Stirling estimates and assembly of the
GammaFacts proposition. Their original Git blob identities match the
pinned archive; compilation and module kernel replay on the project toolchain passed.
The third staged block contains ten modules from the Zeta23
FromPNTPlus subtree, covering rectangle and residue calculus,
Fourier and Sobolev tools, conjugation, and elementary analytic estimates.
Eight original Git blobs are unchanged. StrongPNTPrefix and
Tactic/AdditiveCombination have only comment changes, documented in
their headers: a descriptive phrase is reworded, and a fenced
documentation example uses explicit parameters instead of global
postulates. The executable Lean code was initially unchanged. The Mathlib 4.35 port
then replaced two applications of finite-product monotonicity in
StrongPNTPrefix with the nonnegative-factor variant
`Finset.prod_le_prod₀`; the mathematical statements are unchanged.
Original attribution is preserved and the modification is documented in
the file header. The existing source-token guard remains in force without
exceptions. Compilation and module kernel replay passed for this block.
The final staged block adds the remaining 16 archive modules, including
the zeta growth estimates, rectangle logarithmic derivative, Backlund
bounds, local zero counts and Riemann–von Mangoldt assembly. All 16 original blob identities initially matched the pinned archive.
Three proof steps in RectangleLogDeriv and GammaSide were subsequently
adapted to explicit pointwise-function products for the logarithmic
derivative product rule in Mathlib 4.35. Statements, copyright and license
notices are preserved; modifications are recorded in the source headers.
All 41 modules passed compilation and module kernel replay on the pinned
toolchain. The log of run 48156080060 reports exactly the three permitted
foundations for each of the two theorem inputs.
The unconditional bridge to the project's own count and pole theorems in
OscillationZetaBridge.lean passed compilation and module kernel replay in
[run 48161027856](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48161027856)
on commit [a9f7326](https://github.com/alexodas/TruncatedSieveFlux/commit/a9f73261f0e712b92e0757e1a9319a52c57efe3d).
The earlier exported definitional equality was replaced by a propositional proof without changing its statement.
At that historical stage the adapter used ordinary Lean imports because the verified Zeta23
sources used the legacy import system. OscillationResearch retains its
existing module boundary and exports a count-definition equation for
the adapter; no verified external source is changed by this separation.
CI also prints the transitive foundational dependencies of
`energyZetaClassical_RvM` and
`energyZetaContinuation_unbounded_poles`. The actual output of that run lists exactly propext, Classical.choice and
Quot.sound for both declarations, as well as for the two Zeta23 inputs.
The archived Comparator was skipped as intended. The acquired unconditional
pole theorem is recorded in §1.2.7.8; the later Mellin and oscillation steps
are recorded and verified in §1.2.8.5–§1.2.9.8 and the subsequent runs above.
The toolchain and dependency lock are unchanged. The existing Lake-change
Comparator trigger is retained.


#### M006 Palomar registration

Palomar registered `TruncatedSieveFluxOscillationComparator.variance_quarterPower_oscillation` as [PALOMAR-2026-12-12-000034 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000034&version=1) on December 12, 2026. The [combined statement](../README.md#112-unconditional-two-sided-quarter-power-oscillations-of-averaged-möbius-rounding-variance) uses one leading coefficient for the full-period variance law and the two-sided oscillations of its averaged remainder.

| Submission detail | Value |
| --- | --- |
| Source revision | [`28b1c10f01f9dce305d556ff7bc3b8a540f052f4`](https://github.com/alexodas/TruncatedSieveFlux/tree/28b1c10f01f9dce305d556ff7bc3b8a540f052f4) |
| Lean project | Repository root |
| Comparator configuration | [`palomar/theorem-02/comparator.json`](../palomar/theorem-02/comparator.json) |
| Formalization metadata | [`palomar/theorem-02/formalization.yaml`](../palomar/theorem-02/formalization.yaml) |
| Submitted | `2026-12-11T06:55:14Z` |
| Palomar verification | [Run 48732094962](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/48732094962) |
| Registered | `2026-12-12T09:12:19Z` |

The [Mathlib-only Challenge](../palomar/theorem-02/OscillationChallenge.lean) and [Solution](../palomar/theorem-02/OscillationSolution.lean) fix all six defining expressions. Comparator checks them through the theorem's dependency closure with an empty definition-hole list. The four files match the [submitted package](https://github.com/alexodas/TruncatedSieveFlux/tree/28b1c10f01f9dce305d556ff7bc3b8a540f052f4/palomar/theorem-02). The disclaimer in `status.scope` predates the registry decision and remains part of the original metadata. The [public record](https://data.palomar-registry.org/entries/PALOMAR-2026-12-12-000034-v1.json) documents the subsequent registration.

The project lead first authorized independent comparison and later approved consolidation in §1.1.2. The repository checks below are separate from Palomar's verification run. The first registered package remains unchanged.

Current [Palomar intake requirements](https://palomar-registry.org/how-to-submit)
require module-system headers in all regular Lean sources.
The initial legacy Solution passed compilation and module kernel replay in
[run 48206362852](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48206362852)
on commit [c1b3f8e](https://github.com/alexodas/TruncatedSieveFlux/commit/c1b3f8eece7a84291e133eff70c6f4b8b400aeef),
but the Comparator reported a constant mismatch at
`TruncatedSieveFluxOscillationComparator.averagedRemainder`.
The candidate module migration converts the legacy Zeta23 closure, adapter
and Solution, preserving the existing mathematical statements, copyright
and license notices. The one already module-based imported file is left
unchanged. The tactic module uses the public meta section convention of its
Mathlib upstream. The Solution uses the same public-definition visibility as
the Mathlib-only Challenge, with internal imports of the substantive proof.
The subsequent migration and strict comparison passed in the run recorded below. The metadata follows the v0.4
[formalization.yaml schema](https://github.com/mathlib-initiative/formalization.yaml).

### 4.4. Human direction and AI-generated mathematics

[↑ Back to table of contents](../README.md#table-of-contents)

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

### 4.5. Running independent verification


#### Arithmetic–Quantum Correspondence independent comparison candidate

The project lead selected one new independent comparison package for all three elected conclusions (now consolidated in [§1.1.5](../README.md#115-correlation-quantum-coherence-and-multipartite-entanglement-in-truncated-möbius-systems)). The [Challenge](../palomar/theorem-05/AQCChallenge.lean), [Solution](../palomar/theorem-05/AQCSolution.lean), [configuration](../palomar/theorem-05/comparator.json) and [metadata](../palomar/theorem-05/formalization.yaml) occupy a new parallel directory. The Challenge imports only Mathlib, contains 793 physical lines and 37,933 UTF-8 bytes, and fixes the classical and physical quantum definitions. It is below the submission limits of 1,000 lines and 100 KiB, above the recommended 300 lines and 32 KiB. Three selected statement placeholders are intentional; the Solution has none. The first statement also includes the verified general mesoscopic comparison and R(1)=1, while the other two reproduce the elected statements. The configuration has three named theorem targets, an empty definition-target list and the standard three foundational axiom allowlist. All four earlier packages remain byte-for-byte unchanged and guarded.

The substantive theorems already passed the build and module kernel replay at commit 2d806f5fbabb267174dba996bf97ec94fa7c3945. [Run 50275757670](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50275757670) on commit fbd2ef3883bc8bbcc0f0780056667c28f49a8167 additionally passed the full build and module replay, including the newly packaged Solution, but strict Comparator reported a constant mismatch at `localFourierRoot`. The draft now specifies the natural-to-complex cast of the numeral two in both files and retains an elaborated-definition diff on comparison failure. This does not change the mathematical statement. [Run 50278983233](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50278983233) on commit 1c956f6528a8cd2092274b41949ad9942df5b7a2 passed the candidate build but strict Comparator reported a mismatch at `modEq_finset_prod`. The diagnostic also identified module-specific auxiliary declarations in period sectors, bipartitions and numeric casts. The subsequent candidate spells out these constructions, uses named proofs of inverse identities and explicit finite congruence proof steps; the selected conclusions remain the same. [Run 50281755847](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50281755847) on commit b0fa0af452c4fdaf265d59caf7b0014370356295 was cancelled after the job timeout; Lean had reported an unsolved first-projection goal in `coordinateSplit_join`. The corrected proof rewrites the dependent conditional directly; the Solution's designated theorem elaborations now have a finite heartbeat budget, and the script builds the Challenge before the Solution, with bounded build times. [Run 50294463390](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50294463390) on commit 5db0413c87984ccd8fdd996f220684bedd5a138b compiled the Challenge successfully but failed to transfer the three research theorems to the refactored Solution definitions using direct definitional equality. The next revision adds explicit, individually checked equality bridges within the Solution (including extensional equalities for coordinate equivalences), and rewrites the selected goals using these bridges before applying the existing proofs. The Challenge and the three selected theorem types are unchanged. [Run 50297353815](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50297353815) on commit 364aab34bf5405a283e4eefc3da37966d1038cad compiled the Challenge but failed in the Solution because the simplifier did not unfold unapplied functions in the equality bridges. The subsequent revision explicitly delta-unfolds the two compared definitions in each such proof and uses the already proved dependency equations; the cutoff dimension is locally reducible only within the bridge section to resolve dependent type transparency. The selected statements are unchanged. [Run 50298292713](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50298292713) on commit e0b28bb5c1a0cdfd6f7a4be122a0d7dde2f1e58e reported only the disallowed local reducibility-attribute commands; no errors were reported for the equality bridges or selected proof terms. The unnecessary attribute is removed for the next run. Candidate-only research pushes run the independent comparison without redundant full replay. The strict comparison subsequently passed. Selection alone did not authorize consolidation or registry submission.

**Successful strict comparison — Action #670.** [Run 50299092648](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50299092648) ([Comparator job 155148509026](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50299092648/job/155148509026)) at [commit b8dda14](https://github.com/alexodas/TruncatedSieveFlux/commit/b8dda14195aee1dc607d2b132d5c76a16b394c96) compiled both candidate modules and accepted all three named theorems in Lean, NanoDa and con-ron. The con-ron log reports 63,709 verified declarations and the final Comparator message is `Your solution is okay!`. The definition-target list is empty; the permitted axioms are exactly `propext`, `Quot.sound` and `Classical.choice`. The 76 private equality bridges establish the equivalence of the refactored fixed definitions to those of the substantive proofs. No separate per-theorem axiom-use inventory is claimed. The exact [verified package snapshot](https://github.com/alexodas/TruncatedSieveFlux/tree/b8dda14195aee1dc607d2b132d5c76a16b394c96/palomar/theorem-05) is preserved. The full repository build and replay passed earlier in runs 50271340558 and 50275757670; the full replay job was intentionally skipped in #670, which verified the final candidate only. Subsequently the project lead authorized scientific consolidation under the title **Correlation, Quantum Coherence, and Multipartite Entanglement in Truncated Möbius Systems** in [§1.1.5](../README.md#115-correlation-quantum-coherence-and-multipartite-entanglement-in-truncated-möbius-systems) and [§1.2.12](main-result-details.md#1212-correlation-quantum-coherence-and-multipartite-entanglement-in-truncated-möbius-systems). The active metadata title and scientific statement descriptions were aligned with those sections; the precise statement and proof source, Comparator configuration and earlier packages are unchanged. The earlier metadata and package are preserved at the immutable verified snapshot. The subsequent external registration is recorded in [Palomar registration — Correlation, quantum coherence and multipartite entanglement](#palomar-registration--correlation-quantum-coherence-and-multipartite-entanglement). Before any merge, exact-head full replay and the applicable independent comparison remain required under Chapter 6.

[↑ Back to table of contents](../README.md#table-of-contents)

#### Current comparison and pre-merge checks

From the repository root, use the pinned toolchain, Linux sandbox prerequisites and external kernel binaries to run the selected comparison.

```bash
bash scripts/check.sh palomar/theorem-08/comparator.json
```

The [workflow](../.github/workflows/lean.yml) distinguishes ordinary research verification from independent comparison. Pushes to main and research branches, other pull requests and manual dispatches determine the relevant changed paths. Same-repository research pull requests use exact-head push verification. Ordinary Lean changes run the registered-package integrity check, tracked Lake-root inventory and conservative textual proof-hole check, compilation and kernel replay of every completed module. Ordinary documentation changes skip proof checking. The explicit pre-merge request below also covers documentation changes. The guard checks the exact file identities and inventories of the seven retained packages. Each Challenge has one authorized placeholder per selected statement. The [quantum protection package](#quantum-protection-verification) has one. The script checks its inventory, Lake roots, Mathlib-only imports, selected name and axiom allowlist.

For historical reproduction of theorem-06, research pushes confined to its Lean or JSON files and accompanying documentation trigger a focused build and kernel replay of its Solution. Lake builds every required dependency. The initial addition also qualifies when the Lake configuration consists exactly of the previous configuration plus the two new roots and default targets, with only the corresponding package, workflow, guards and documentation changing. A change to a prior proof, pinned dependency or existing Lake target takes the full verification path. The source guard runs in both modes.

On research branches, `[compare-protection] ` at the start of the commit subject selects theorem-08. For isolated package changes, including the initial addition of its two Lake targets, the comparison job runs independently of the full Lean build. It still builds the required dependencies. The older `[compare-geometry] ` and `[compare-marginal] ` prefixes select the corresponding historical comparisons.

For the [pre-merge audit](maintenance-rules.md#61-scientific-record-and-navigation), begin the research commit subject with `[pre-merge]` followed by a space. This requests the full build and kernel replay followed by the theorem-08 comparison. Check that the run is on the proposed commit and that both jobs actually ran. A successful documentation run can skip the mathematical checks.

For the equivalent manual run, set `run_protection_comparator=true` and `comparator_only=false` and leave the other comparison inputs off. With every input false, the workflow runs full verification alone. With `comparator_only=true` and no explicit selection, it compares theorem-08. The older comparisons remain available by explicit selection.


The script defaults to theorem-08. Pass an explicit configuration in theorem-01 through theorem-07 for historical reproduction. The archived theorem-04 comparison may also be selected by manual dispatch with `run_general_spectrograph_comparator=true`. All eight source directories resolve through the root Lake project. CI checks the retained packages' exact file identities and inventories, Mathlib-only Challenge imports, explicit theorem selections and permitted foundational allowlists. The source guard enforces module headers, the 10,000-line bound and stricter Challenge limits. A successful result must be recorded against its exact source commit.


**Module migration and strict-definition comparison.** The module-header guard,
Lean build and all completed-module replays passed in
[run 48208875652](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48208875652)
at [f0ba2b6](https://github.com/alexodas/TruncatedSieveFlux/commit/f0ba2b603e62f038f9506e24ef3913943a1a052a).
The strict Comparator still failed at `averagedRemainder` on both attempts.
The candidate now supplies the real normed-group, scalar-space and volume
arguments explicitly in the identical Challenge and Solution definitions.
This preserves the Lebesgue integral and the theorem statement, without
allowing definition-value holes. On failure the comparison script prints
fully elaborated definitions in both environments and their textual diff,
while preserving Comparator's nonzero exit status. Post-correction
verification was pending at that stage.

The subsequent [run 48212843931](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48212843931)
passed compilation and all completed-module replays at
[5873e2e](https://github.com/alexodas/TruncatedSieveFlux/commit/5873e2eb2967ecfd9f04ee9be3738dfdbf2f2932).
Its diagnostic isolated exactly one difference in the printed definitions:
`instOfNatAtLeastTwo` for the real denominator `2` contained an automatically
generated module-private proof constant, with different module-qualified
names. Both candidate definitions now use the mathematically identical
real denominator `(1 + 1)` instead; the Solution invokes `one_add_one_eq_two`
when transferring the integral oscillation theorem. No definition targets
or foundational exceptions are introduced. Verification of this correction
was pending at that stage.


**Final strict M006 verification and consolidation.** On commit [400bd2e](https://github.com/alexodas/TruncatedSieveFlux/commit/400bd2e745d8637308d2a9690a94760c5683d4c3), [run 48214542436](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48214542436) completed successfully. Source inventory, module-header and source-size guards, registered-package integrity, Lean compilation and replay of every completed module, and the Riemann–von Mangoldt axiom audit passed. The strict Comparator job [148002236970](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48214542436/job/148002236970) accepted `TruncatedSieveFluxOscillationComparator.variance_quarterPower_oscillation` with `definition_names: []`; con-ron verified 69,417 declarations, NanoDa accepted the solution, Lean's default kernel accepted the solution, and the log concluded `Your solution is okay!`. The substantive energy theorem, integral variance theorem and selected combined theorem use only `propext`, `Classical.choice`, and `Quot.sound`. The two Challenge placeholders are the only intentional exceptions in the source guard; neither is in the corresponding Solution's proof closure. The initial comparison with definition targets in run 48206238673 also passed its kernels but did not check definition bodies as strictly and is not the final evidence. The corrected shared definition uses the explicit real integral instances and the denominator 1 + 1, provably equal to 2, avoiding module-private numeral proof names. This preserves the mathematical meaning and the full comparison boundary.

The project lead authorized consolidation of M006 as [§1.1.2](../README.md#112-unconditional-two-sided-quarter-power-oscillations-of-averaged-möbius-rounding-variance); the 41 intermediate statements and their formal references are preserved in §1.2.4–§1.2.9 with stable original M006 identifiers. The scientific description in §1.1.2 matches the registered metadata verbatim. The later clarification distinguishes the explicitly compared pointwise law and two-sided averaged oscillations from the derived averaged outer bounds; the earlier description remains preserved in the verified candidate snapshot and Git history. Neither the compared statement nor its proof is changed. The [verified candidate snapshot](https://github.com/alexodas/TruncatedSieveFlux/tree/400bd2e745d8637308d2a9690a94760c5683d4c3/palomar/theorem-02) retains its original metadata and exact source artifacts in Git; the active metadata records the successful run and the clarified scientific description without changing the selected statement or proof. The [Palomar registration](#m006-palomar-registration) refers to the later submission from `28b1c10`. The first registered package is unchanged. The consolidation changes documentation and metadata only, not the verified Lean statements, proof closure, toolchain or Comparator configuration. Exact-head checks remain required before any proposed merge.

#### M007 fixed-cutoff spectrograph verification

[Run 48781525947](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48781525947) passed the repository guards, Lean build with the full pinned Mathlib configuration and module kernel replay on [commit 02c0f60](https://github.com/alexodas/TruncatedSieveFlux/commit/02c0f60811fdecc1169dcb12ffa89526ee312f54). This covers the five results now in [§1.2.10](main-result-details.md#1210-fixed-cutoff-covariance-and-exact-spectral-correspondence), including the exact zero and pole correspondences. The targeted local foundation audit reported only `propext`, `Classical.choice` and `Quot.sound` for the M007 declarations checked there.

#### M007 independent comparison candidate

The [third candidate package](../palomar/theorem-03/) contains the [Challenge](../palomar/theorem-03/SpectrographChallenge.lean), [Solution](../palomar/theorem-03/SpectrographSolution.lean), [Comparator configuration](../palomar/theorem-03/comparator.json) and [formalization metadata](../palomar/theorem-03/formalization.yaml). The comparison selects `TruncatedSieveFluxSpectrographComparator.fixed_cutoff_two_spectrograph` and uses fixed definitions throughout. The selected statement includes period independence, the absolutely convergent formula, the continuations and the exact recovery of zeros and pole orders with multiplicity. The Challenge imports only Mathlib.

From the repository root, run the M007 comparison with:

```bash
bash scripts/check.sh palomar/theorem-03/comparator.json
```

M007 was previously selected in GitHub Actions. Its configuration remains available for explicit local historical reproduction; the workflow later selected theorem-04 and then theorem-05. See [§4.5](#45-running-independent-verification) for the current selection. For prospective Palomar submission use the repository root as the Lean project and supply the explicit configuration and metadata paths inside `palomar/theorem-03/`.

The full build and module kernel replay passed on [commit 5a6b91c](https://github.com/alexodas/TruncatedSieveFlux/commit/5a6b91c4ba4cc4e5ee66ce5b4287d230bdc782ef). The [strict M007 Comparator job](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48823368912/job/150122039810) accepted the selected statement with `definition_names: []`. Con-ron verified 59,026 declarations, NanoDa accepted the solution, and the Lean comparison reported `Your solution is okay!`. The declared dependencies are `propext`, `Classical.choice` and `Quot.sound`.

The project lead authorized consolidation as [§1.1.3](../README.md#113-an-exact-arithmetic-spectrograph-for-the-nontrivial-zeros-of-the-riemann-zeta-function) and approved the title used in the active metadata. The five supporting results are retained in [§1.2.10](main-result-details.md#1210-fixed-cutoff-covariance-and-exact-spectral-correspondence) with their stable identifiers. The description in §1.1.3 matches `project.description` verbatim. The [pre-consolidation snapshot](https://github.com/alexodas/TruncatedSieveFlux/tree/0724f0b5df6f09ff82dd408d4b28fb17a44628d3/palomar/theorem-03) retains the previous title and description and passed [strict Comparator again](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48825862131/job/150130347934). The editorial update preserves the selected statement, proof, configuration and both earlier candidate packages. Palomar submission is a separate stage.


#### M008 initial general-reference covariance verification

The following entries preserve chronological evidence from the research cycle. Statements about pending work or the size of earlier selections describe those historical snapshots, not the current consolidated result. The former Chapter 2 sections are preserved in the [research record](https://github.com/alexodas/TruncatedSieveFlux/blob/d5dacb5c1a01f0f930ce97cdbfc376d7c56054f2/docs/work-in-progress.md); the current scientific account is [§1.2.11](main-result-details.md#1211-general-covariance-inversion-and-ideal-arithmetic-spectrometry). Final verification evidence is given in the [current candidate record](#ideal-arithmetic-spectrometer-verification).

[Run 48985926639](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48985926639) passed repository guards, Lean compilation, kernel replay of every completed module, and the existing Riemann–von Mangoldt input audit on [commit d56ed0d](https://github.com/alexodas/TruncatedSieveFlux/commit/d56ed0df20ae87ebe8ef239743002fcc610c7cf2). The new module `GeneralSpectrographResearch` establishes the rectangular covariance formula, common-period independence, the diagonal and cutoff-two compatibility, the weighted increment identity and coefficient recovery conditional on a nonzero reference weight. Independent Comparator was skipped; no M008 candidate has been selected. The new small-reference declarations are not covered by this historical run and require their own compilation and kernel replay.


[Run 48987132536](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48987132536) passed compilation, module kernel replay and repository guards on [commit ae48fc8](https://github.com/alexodas/TruncatedSieveFlux/commit/ae48fc867dd8984df517018599caac020f9d1156). This verifies `generalReferenceWeight_two`, `generalReferenceWeight_succ_le`, `generalReferenceWeight_le_small`, `generalReferenceWeight_ne_zero_small` and `generalSpectrographCoefficient_eq_fixed_small`. The independent comparison was skipped. Subsequent reference-range extensions require new checks.


[Run 48988315950](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48988315950) passed compilation, module kernel replay and repository guards on [commit 7983382](https://github.com/alexodas/TruncatedSieveFlux/commit/79833822afa30bcd4c2cb25ef03bfc57c7f605b3). This verifies `generalReferenceWeight_middle_formula`, `generalReferenceWeight_ne_zero_middle`, `generalSpectrographCoefficient_eq_fixed_through_nine`, `generalReferenceWeight_exists_isolating_prime` and `generalReferenceWeight_isolating_multiples`. Independent Comparator was skipped. The subsequent integer numerator and denominator-isolation declarations require their own verification.


[Run 48989646796](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48989646796) passed compilation, module kernel replay and repository guards on [commit 9f9522a](https://github.com/alexodas/TruncatedSieveFlux/commit/9f9522a726cf3ef60fb13f84fdef02661dabc215). This verifies `generalReferenceWeight_eq_integer_numerators`, `generalReferenceWeight_prime_free_denominator`, `generalReferenceWeight_prime_filter` and `generalReferenceWeight_scaled_split`. Independent Comparator was skipped. The modular noncancellation and universal recovery declarations added subsequently are not covered by this run.


[Run 48991330092](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48991330092) passed compilation, module kernel replay and repository guards on [commit e368412](https://github.com/alexodas/TruncatedSieveFlux/commit/e368412100399caef5befcbeb565ca9d1ee4e1f9). This verifies `generalReferenceIsolatedNumerator_ne_zero_zmod`, `generalReferenceWeight_ne_zero_of_isolated_residue`, `generalReferenceWeight_ne_zero` and `generalSpectrographCoefficient_eq_fixed_all`. Independent Comparator was skipped. The subsequent finite-precision declarations require their own verification.


[Run 48992916596](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48992916596) passed compilation, module kernel replay and repository guards on [commit 6c4206b](https://github.com/alexodas/TruncatedSieveFlux/commit/6c4206b630c70e1451d6a7ece1a1cf0cd0ba1b6b). This verifies `generalMeasuredCoefficient_error_lt_half`, `generalMeasuredCoefficient_unique_integer` and `generalMeasuredCoefficient_exact_integer`. Independent Comparator was skipped. The least-common-multiple precision declarations added subsequently require their own verification.


[Run 48994577365](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48994577365) passed compilation, module kernel replay and repository guards on [commit 511962d](https://github.com/alexodas/TruncatedSieveFlux/commit/511962d58e5f8e2a32a506da4e99daa1449b32b8). This verifies `generalReferenceLCM_pos`, `dvd_generalReferenceLCM`, `generalReferenceWeight_clear_denominators`, `generalReferenceWeight_abs_lower_bound`, `generalReferenceWeight_abs_lower_bound_lcm` and `generalMeasuredCoefficient_exact_integer_lcm`. Independent Comparator was skipped. The single-calibration declarations added subsequently require their own verification.


[Run 48995723231](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48995723231) passed compilation, module kernel replay and repository guards on [commit 5ed4a53](https://github.com/alexodas/TruncatedSieveFlux/commit/5ed4a53efd51ebf212dd21173dd9333f3be53d6b). This verifies `generalReferenceWeight_eq_calibration`, `generalCovariance_calibration_ne_zero` and `generalCalibratedCoefficient_eq_moebius`. Independent Comparator was skipped. The calibrated Dirichlet series and Euler-product declarations added subsequently require their own verification.


[Run 48997032737](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48997032737) passed compilation, module kernel replay and repository guards on [commit 1e3cf21](https://github.com/alexodas/TruncatedSieveFlux/commit/1e3cf213fe6aa749933ff4d95e77bc92a8774c92). This verifies `generalReferencePrimeProduct_primeFactors`, `generalCalibratedDirichletSeries_hasSum` and `generalCalibratedEulerFactor_ne_zero`. Independent Comparator was skipped. The subsequent analytic continuation and order declarations require their own verification.


[Run 48999026563](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/48999026563) passed compilation, module kernel replay and repository guards on [commit d0a05fe](https://github.com/alexodas/TruncatedSieveFlux/commit/d0a05fed2d24c84c85533ae4c150330a013a8cb6). This verifies `generalCalibratedZeroFunction_analyticAt`, `generalCalibratedZeroFunction_half`, `generalCalibratedZeroFunction_half_ne_zero`, `generalCalibratedZeroFunction_eq_zero_iff`, `generalCalibratedZeroFunction_order`, `generalCalibratedZeroFunction_zero_order_iff`, `generalCalibratedContinuation_meromorphicAt`, `generalCalibratedContinuation_eq_dirichletSeries` and `generalCalibratedContinuation_pole_order_iff`. Independent Comparator was skipped. The unified statement and explicit varying-reference and rounding corollaries added subsequently require their own verification.


[Run 49000073183](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/49000073183) passed compilation, module kernel replay and repository guards on [commit 8f17d65](https://github.com/alexodas/TruncatedSieveFlux/commit/8f17d65fd476b4213e683f6824e4b28604ee054f). This verifies `generalVariableReferenceDirichletSeries_hasSum`, `generalMeasuredCoefficient_lcm_integer_iff` and the unified `general_arithmetic_spectrograph` theorem. Independent Comparator was skipped; no M008 comparison candidate has been designated. This verification concerns the covariance-reference results of §2.2.1, not the remaining M008 research objectives or scientific priority.


#### General-reference independent comparison candidate

The project lead requested independent comparison of the established §2.2.1 results in multiple statements. The new package [theorem-04](../palomar/theorem-04/comparator.json) selects universal nonvanishing and inversion, simultaneous finite noisy covariance recovery, and exact calibrated spectral correspondence. Previous packages remain unchanged. The Mathlib-only [Challenge](../palomar/theorem-04/GeneralSpectrographChallenge.lean) and [Solution](../palomar/theorem-04/GeneralSpectrographSolution.lean) use the same selected statement text and fixed definitions. The configuration has an empty definition allowlist and the three standard foundations. The [metadata](../palomar/theorem-04/formalization.yaml) distinguishes arithmetic inversion, diagonal identifiability and stability from the classical Euler product and states the remaining raw diagonal spectral loss and finite zero-counting questions. The original three-statement selection passed compilation, kernel replay and strict comparison; the expanded six- and eight-statement selections passed strict comparison. The final eight-statement selection is described below. Run `bash scripts/check.sh palomar/theorem-04/comparator.json`; submission project path is the repository root, Comparator config `palomar/theorem-04/comparator.json`, metadata `palomar/theorem-04/formalization.yaml`. Independent selection did not itself imply scientific promotion. The project lead subsequently authorized scientific consolidation. No external submission was claimed at that stage; the final selection was later registered as documented in [Palomar registration — Ideal arithmetic spectrometer](#palomar-registration--ideal-arithmetic-spectrometer).


The initial §2.2.2 declarations use arbitrary real coefficients, separately from the Möbius-specific covariance development. The active theorem-04 candidate is unchanged mathematically; its explicit natural-to-real numeral in `decode` addresses the definition elaboration discrepancy reported in [run 49006230806](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/49006230806). Verification is pending.


[Run 49007391200](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/49007391200) passed Lean compilation, kernel replay, source guards and the active strict theorem-04 Comparator on [commit c242c99](https://github.com/alexodas/TruncatedSieveFlux/commit/c242c99165241975a4665ef2e34c347c6b5cc848). This verifies the initial unknown-sign covariance model, its diagonal increment, prime invisibility and half-gap discrimination. The theorem-04 three-statement package passed strict comparison independently of the diagonal research; its selected statements do not yet include diagonal inversion. The next noncancellation declarations require separate verification.


[Run 49012020288](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/49012020288) passed Lean compilation and kernel replay on [commit 965f398](https://github.com/alexodas/TruncatedSieveFlux/commit/965f398163b1004893d69c3d7b5a23648c8d77bd), verifying `DiagonalSignModel.coefficient_integer` and `diagonalOddResponse_ne_zero`. The active Comparator was still running when the result was checked. The subsequent first-visible increment and local recovery declarations require separate verification.


[Run 49013321554](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/49013321554) passed Lean compilation and kernel replay on [commit 03aa5e7](https://github.com/alexodas/TruncatedSieveFlux/commit/03aa5e7c3f2ccf6284377b7696bb42b7a230dedb), verifying the first-visible prime row, exact increment, and local noisy sign uniqueness. The active Comparator was still running when checked. The subsequent sparse exact and noisy identifiability statements are pending verification.


[Run 49014465618](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/49014465618) passed the full verification and original three-statement strict Comparator at [commit 21f4dde](https://github.com/alexodas/TruncatedSieveFlux/commit/21f4ddedb28188111666cb64319c7a35f2bd667a). The current candidate adds three statements on first observable diagonal cutoff, sparse exact identifiability and sparse noisy identifiability, with the original statement texts retained. The Challenge uses only Mathlib and defines the unknown-sign signal and actual complete-period diagonal variance directly. Its source size is 177 lines, below the 1,000-line and 100 KiB guards. The expanded strict comparison passed in run 49016391448. The uniform polynomial precision bound and finite zero certification are not selected.


**Verified expanded selection.** [Run 49016391448](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/49016391448), [job 150767465572](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/49016391448/job/150767465572), at [commit de4bfe7](https://github.com/alexodas/TruncatedSieveFlux/commit/de4bfe7d72b5c65bc5beb01c433f2cdeabacafa7), passed strict Comparator on all six selected statements, with `definition_names: []`. The source guard passed, con-ron accepted 59,927 declarations, NanoDa and Lean's default kernel accepted the solution, and the final log reported `Your solution is okay!`. The six declarations use only `propext`, `Classical.choice` and `Quot.sound`. The full repository replay was intentionally skipped in this Comparator-only run; full compilation and replay of the identical Lean sources passed in [run 49016202469](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/49016202469) at commit 5fb20fe. This is formal evidence, not specialist assessment or registration.


[Run 49018340039](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/49018340039) passed compilation and full kernel replay at commit 0afae95. The unchanged Comparator was intentionally skipped. The new local polynomial separation and data-only inverse with full reciprocal-zeta spectral connection are pending verification; the global polynomial precision guarantee is not yet formalized.


The sequential real decoder's initial build in [run 49020074982](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/49020074982) reported one dependent rewrite error in the squarefree completion proof. The error is addressed by explicit squarefree cases. The new rational realization, its agreement with the real recursion and its data-derived Dirichlet series are pending verification. The unchanged six-statement Comparator is intentionally not rerun.


[Run 49020976952](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/49020976952) passed full compilation and kernel replay on [commit 9fc80d0](https://github.com/alexodas/TruncatedSieveFlux/commit/9fc80d06e6011a4d4ef623a0404eb0b13f365c1a). The explicit real and rational inverse, correctness, full reciprocal-zeta series, unified spectrum and local conditional polynomial gap are verified substantively. The expanded candidate retains the six previously accepted statements and adds `rational_diagonal_decoder_correct` and `ideal_zeta_spectrometer`. The latter proves existence of exact rational observations, universal compatible-model correctness and the meromorphic spectrum of the series formed from the very same decoder's output. Challenge: 248 lines. The eight-statement strict comparison is pending. Uniform global polynomial precision, finite zero certification and raw diagonal spectral loss remain open.


Run 49022794048 compiled the eight-statement Challenge and Solution but the strict comparison rejected the generated recursion helper `greedySigns._f`. Both package definitions now use an explicit natural-number recursor; this preserves the algorithm and statements. Run 49023499118 is the corresponding comparison. The subsequent research-only declarations implement the global polynomial identification argument conditional on the prime-distribution tail p ≥ 53, including an explicit finite-range corollary. These declarations require full Lean verification; they are not yet selected in the Comparator.


#### Ideal arithmetic spectrometer verification

The [fourth principal theorem](../README.md#114-an-ideal-arithmetic-spectrometer-for-the-riemann-zeta-function) and its [supporting account](ideal-arithmetic-spectrometer.md) are now the authoritative scientific descriptions. The verified and now archived package is `palomar/theorem-04/`. The theorem-04 Challenge contains 249 physical lines, imports only Mathlib, and selects eight declarations. The project lead authorized consolidation without changing those selected statements, definitions, proofs, configuration or pinned dependencies.

| Evidence | Immutable revision | Result |
| --- | --- | --- |
| [Independent comparison, run 49023499118, job 150790503908](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/49023499118/job/150790503908) | [20853c9a973b3b2e5c189180992a8fe213198311](https://github.com/alexodas/TruncatedSieveFlux/commit/20853c9a973b3b2e5c189180992a8fe213198311) | All eight selected statements accepted by Lean, NanoDa and con-ron; con-ron accepted 60,042 declarations; final comparison reported success. |
| [Full build and kernel replay, run 49023738832, job 150791256087](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/49023738832/job/150791256087) | [d5dacb5c1a01f0f930ce97cdbfc376d7c56054f2](https://github.com/alexodas/TruncatedSieveFlux/commit/d5dacb5c1a01f0f930ce97cdbfc376d7c56054f2) | Repository guards, full Lean build, replay of every completed module and foundational audit passed. The conditional polynomial identification and finite-range corollary are covered. The independent package sources and configuration were unchanged from the successful comparison; comparison was intentionally skipped. |

The exact selected declarations in namespace `TruncatedSieveFluxGeneralSpectrographComparator` are:

1. `universal_covariance_inversion`
2. `finite_noisy_covariance_recovery`
3. `calibrated_exact_spectral_correspondence`
4. `diagonal_first_observable_cutoff`
5. `diagonal_sparse_exact_identifiability`
6. `diagonal_sparse_noisy_identifiability`
7. `rational_diagonal_decoder_correct`
8. `ideal_zeta_spectrometer`

The standard foundations are `propext`, `Classical.choice` and `Quot.sound`. The independent comparison used an empty definition allowlist. The Challenge and Solution use the explicit natural-number recursor for their identical rational decoder definition. Earlier failed draft runs are superseded by the successful exact revisions above; they do not represent unresolved proof obligations. The selected eighth statement includes existence of compatible exact rational observations, correctness for arbitrary compatible models, the convergent series of the actual rational decoder output, the global meromorphic continuation and entire normalization, and exact zero and pole orders in the positive half-plane.

The archived [scientific metadata](../palomar/theorem-04/formalization.yaml) reproduces the scientific description in §1.1.4 verbatim, excluding its navigation and source links. It records all eight selected statements and the separate supporting results' evidence level. The preceding active draft description and proof artifacts are preserved at the immutable pre-consolidation revision above; no earlier submitted or registered candidate is altered. The project lead's consolidation decision preceded and was separate from the subsequent Palomar registration recorded below; neither establishes independent scientific acceptance. For any future submission, consult the then-current [Palomar instructions](https://palomar-registry.org/how-to-submit) and [metadata standard](https://github.com/mathlib-initiative/formalization.yaml). Run the independent comparison with `bash scripts/check.sh palomar/theorem-04/comparator.json`. Submission paths are the repository root, `palomar/theorem-04/comparator.json` and `palomar/theorem-04/formalization.yaml`. Before proposing a merge, run applicable checks at the exact proposed head and complete the full documentation audit required by Chapter 6.

#### Palomar registration — Ideal arithmetic spectrometer

Palomar registered the [fourth principal result](../README.md#114-an-ideal-arithmetic-spectrometer-for-the-riemann-zeta-function) on December 15, 2026 as [PALOMAR-2026-12-15-000034 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000034&version=1). The associated [theorem-04 package](../palomar/theorem-04/) is preserved unchanged. The repository verification evidence above is distinct from the external registry record. Registration does not establish mathematical originality or constitute independent human specialist review.

#### Palomar registration — Correlation, quantum coherence and multipartite entanglement

Palomar registered the [fifth principal result](../README.md#115-correlation-quantum-coherence-and-multipartite-entanglement-in-truncated-möbius-systems) on December 19, 2026 as [PALOMAR-2026-12-19-000250 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000250&version=1), covering all three selected declarations in namespace `TruncatedSieveFluxAQCComparator`: `classicalQuantumCorrelationTheorem`, `arithmeticEntanglementTheorem` and `moebiusQuantumCoherenceTheorem`. The registered [theorem-05 package](../palomar/theorem-05/) is preserved unchanged; the registry pins [commit 19219f7](https://github.com/alexodas/TruncatedSieveFlux/tree/19219f7bcb8b9ada22d44b3363d4d85f57ab511a/palomar/theorem-05). The public record reports successful mechanical verification by Lean, NanoDa and con-ron, Mathlib-only statement dependencies, and an automated review with no problems identified. The [archived mechanical report](https://data.palomar-registry.org/evidence/PALOMAR-2026-12-19-000250-v1/ae0d85db3f39f2d3a92b726c667976a3b33caa31848d1e905e4711e20893dd5d/mechanical-report.json), [automated review](https://data.palomar-registry.org/evidence/PALOMAR-2026-12-19-000250-v1/ae0d85db3f39f2d3a92b726c667976a3b33caa31848d1e905e4711e20893dd5d/review.json) and [source preservation receipt](https://data.palomar-registry.org/evidence/PALOMAR-2026-12-19-000250-v1/ae0d85db3f39f2d3a92b726c667976a3b33caa31848d1e905e4711e20893dd5d/source-archive.json) identify the independent registry evidence. The disclaimer in the preserved metadata predates registration; the current registration does not establish mathematical originality or constitute independent human specialist review.


### M012 arithmetic foundations: verification record

The entries below are historical evidence from the original three-theorem research cycle. References to old Chapter 2 section numbers and to pending proof obligations describe the snapshots at that time; the exact [pre-consolidation research record](https://github.com/alexodas/TruncatedSieveFlux/blob/3a29eb28d371ddaa263fcf55c8293b006eea8e96/docs/work-in-progress.md) preserves those sections. All three selected statements are now consolidated under [§1.1.5](../README.md#115-correlation-quantum-coherence-and-multipartite-entanglement-in-truncated-möbius-systems); the supporting mathematics is indexed in [§1.2.12](main-result-details.md#1212-correlation-quantum-coherence-and-multipartite-entanglement-in-truncated-möbius-systems). The successful strict comparison is recorded [above](#arithmeticquantum-correspondence-independent-comparison-candidate).

The six initial supporting lemmas in `ArithmeticQuantumResearch.lean` at commit [b9ad9dc](https://github.com/alexodas/TruncatedSieveFlux/commit/b9ad9dc0424e22537f87c6ca42d4d0f77afd3618) passed the full Lean build, kernel replay and repository integrity checks in [GitHub Actions run 50064062401](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50064062401). Comparator was skipped; no M012 external candidate exists. This records the verified earlier revision, not the subsequent restricted-totient proof scripts, which require their own checks.

The common-density estimate `TruncatedSieveFlux.ArithmeticQuantum.restrictedTotientSum_sub_density_le` and its finite totient expansion passed the pinned Lean build, kernel replay and repository checks at [75de769](https://github.com/alexodas/TruncatedSieveFlux/commit/75de76929d0e3058cc949580de5bacc2cfe2a580) in [run 50066995675](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50066995675). Comparator was skipped. The relative density proof scripts on the subsequent revision require a separate check.

The relative density formula `TruncatedSieveFlux.ArithmeticQuantum.density_ratio_eq_prime_product`, its prime split and recurrence passed the pinned Lean build, kernel replay and repository checks at [51c3eee](https://github.com/alexodas/TruncatedSieveFlux/commit/51c3eeef0b98d028d0d8aa23c4e335f0f0e4b6f6) in [run 50074599267](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50074599267). Comparator was skipped. The new local covariance scripts on the subsequent revision require separate verification.

The local kernel expansion, resonance identities, nonresonant GCD bound, multiple-count estimate and pointwise signed-kernel bound passed the pinned Lean build, kernel replay and repository checks at [aba2ebb](https://github.com/alexodas/TruncatedSieveFlux/commit/aba2ebbb5e5dee2fac7b8c72321454a9cc317656) in [run 50079075756](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50079075756). Comparator was skipped. The subsequent aggregate estimates require separate verification.

The aggregate resonance and nonresonance bounds, including `TruncatedSieveFlux.ArithmeticQuantum.localCrossMoment_sub_count_le`, passed the pinned Lean build, kernel replay and repository checks at [d2d0602](https://github.com/alexodas/TruncatedSieveFlux/commit/d2d0602637638de5142072d8f9bdd8c126a8e5c0) in [run 50084244558](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50084244558). Comparator was skipped. The subsequent normalized covariance scripts require separate verification.

The centered cutoff difference, normalized covariance estimate and finite Pearson stability lemma passed the pinned Lean build, kernel replay and repository checks at [0bfcb29](https://github.com/alexodas/TruncatedSieveFlux/commit/0bfcb296a520f1da6957764e3961002d7f8ef8b7) in [run 50088000318](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50088000318). Comparator was skipped. The subsequent finite correlation and rate scripts require separate verification.

The finite classical correlation formula and explicit normalized covariance rate majorant passed the pinned Lean build, kernel replay and repository checks at [8e30030](https://github.com/alexodas/TruncatedSieveFlux/commit/8e30030b674e01394c72a56505e885492551d35b) in [run 50091401939](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50091401939). Comparator was skipped. The mesoscopic limit and floor-window scripts on the subsequent revision require separate verification.

The mesoscopic rate theorem, floor-window bound and `TruncatedSieveFlux.ArithmeticQuantum.optimalLocalCorrelation_tendsto` passed the pinned Lean build, kernel replay and repository checks at [cb57fbd](https://github.com/alexodas/TruncatedSieveFlux/commit/cb57fbde8ab56647345f1b6ddb098a5eee8dee57) in [run 50093986277](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50093986277). Comparator was skipped. The general ratio corollaries, period independence and absolute normalization scripts on the subsequent revision require separate verification.

The general mesoscopic limit, convergence of both variances, eventual floor-window rate, complete-period independence and absolute density/variance normalization passed the pinned Lean build, kernel replay and repository checks at [8e3d70d](https://github.com/alexodas/TruncatedSieveFlux/commit/8e3d70d4dc0618f5e7d41e1992627e8e0c177aa5) in [run 50095797354](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50095797354). Comparator was skipped. The consolidated acquired classical statements are in [§2.2.20](mobius-correlation-details.md#13-consolidated-acquired-classical-statements). §§2.2.21–2.2.24 record proposed quantum proof reductions, not new verified declarations.

The first cyclic quantum register, translation unitarity, nested congruence projectors, difference projectors and trace identities passed the pinned build, kernel replay and repository checks at [34784b0](https://github.com/alexodas/TruncatedSieveFlux/commit/34784b024216c407565c9a1548097f70e54a6f40) in [run 50101554780](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50101554780). Comparator was skipped. The new prime-power sectors and translated trace scripts require separate verification.

The prime-power sector orthogonal resolution of identity, totient traces and physical translated Möbius trace `TruncatedSieveFlux.QuantumRegister.primeSector_translation_trace` passed the pinned build, kernel replay and repository checks at [23123bf](https://github.com/alexodas/TruncatedSieveFlux/commit/23123bfaf0ce32757a587051fd6546b6a10f0647) in [run 50104497753](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50104497753). Comparator was skipped. The new fixed-space characterization and projected-ket matrix elements require separate verification.

The fixed-space characterization, spectral indicator on translation eigenvectors, projected-ket norm and translated matrix element, and normalized expectation quotient passed the pinned build, kernel replay and repository checks at [6825c5b](https://github.com/alexodas/TruncatedSieveFlux/commit/6825c5bf70e64a192660902fac8dd7c8f6145aef) in [run 50108036272](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50108036272). Comparator was skipped. The explicit unit kets, exact order indicator and binary CRT scripts require separate verification.

The exact eigenvalue order indicator, explicit normalized and orthogonal sector kets, physical translation expectation, CRT basis equivalence, rotation intertwining and binary congruence-projector factorization passed the pinned build, kernel replay and repository checks at [090a0f1](https://github.com/alexodas/TruncatedSieveFlux/commit/090a0f103994c9acb676909f6ef943e7335d6611) in [run 50111104828](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50111104828). Comparator was skipped. The new spectral spanning, physical tensor identities and local compression scripts require separate verification.

The spectral spanning of the physical cyclic shift, binary CRT tensor identities and pairing preservation, off-diagonal translated matrix elements, and local reconstruction passed the pinned build, kernel replay and repository checks at [161b0e1](https://github.com/alexodas/TruncatedSieveFlux/commit/161b0e197a8a9a85bb5bb4e76d22d51b2ea16564) in [run 50115593996](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50115593996). Comparator was skipped. The new finite-family CRT and prime-factor register scripts require separate verification.

The finite-family CRT equivalence, physical shift and congruence-projector factorization, coordinate pairing preservation, and actual prime-factor register equivalence passed the pinned build, kernel replay and repository checks at [bc279f8](https://github.com/alexodas/TruncatedSieveFlux/commit/bc279f8523ed601a186031de15f59e23e280ae26) in [run 50118218593](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50118218593). Comparator was skipped. The new global sector projections and finite tensor algebra require separate verification.

The subsequent global-sector and finite tensor algebra revision [bf2befa](https://github.com/alexodas/TruncatedSieveFlux/commit/bf2befa5c6054b30663ca91c8d3a0082e0534679) failed compilation in [run 50120617195](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50120617195). The repair keeps the mathematical statements unchanged: the divisibility proof avoids rewriting the dependent register index, and `primeRegisterDim` is a transparent abbreviation for the same prime-power dimension. The corrected global-sector and tensor declarations remain pending verification; the previous successful evidence is unchanged.

The corrective revision [5fdfa81](https://github.com/alexodas/TruncatedSieveFlux/commit/5fdfa81825f054955141596c4dac048dadc8d227) still failed compilation in [run 50126584229](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50126584229). The remaining errors were in the applications of `Fintype.prod_sum` to dependent coordinate families in `globalSector_resolution` and `globalSector_trace`. The next repair uses explicit typed instances of the finite product-of-sums identity, with separate equalities for the local matrix identities. All mathematical statements are retained; §2.2.31 still awaits full verification.

The finite tensor algebra and global physical sector projectors, including the resolution of identity, trace and projected-coordinate squared norm, passed the pinned build, kernel replay and repository checks at [83a99f9](https://github.com/alexodas/TruncatedSieveFlux/commit/83a99f95e44504f3410c167208eba79b434eaafa) in [run 50127515159](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50127515159). Comparator was skipped. The new arithmetic period-label bijection and totient weight scripts require separate verification.

The arithmetic period-label bijection, recovery of factorization exponents, totient multiplicativity and the global trace and projected-coordinate norm expressed in terms of the period passed the pinned build, kernel replay and repository checks at [37ba2b9](https://github.com/alexodas/TruncatedSieveFlux/commit/37ba2b948743f8fffcb110c95cfa5e7a7c989d28) in [run 50131140300](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50131140300). Comparator was skipped. The new global congruence tensor factorization and exact spectral-order indicator scripts require separate verification.

The physical global congruence tensor factorization and exact spectral-order identification, including the divisor-indexed eigenvector indicator, passed the pinned build, kernel replay and repository checks at [2e0dc1c](https://github.com/alexodas/TruncatedSieveFlux/commit/2e0dc1c884597479ae3477fa42e9f907cd9ab406) in [run 50132925944](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50132925944). Comparator was skipped. The new minimal cutoff dimension and selected-period label scripts require separate verification.

The minimal cutoff dimension and selected-period label revision [3321a4d](https://github.com/alexodas/TruncatedSieveFlux/commit/3321a4da37319b7042c537974f8b047d24b46b4f) failed compilation in [run 50135165352](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50135165352). The repair makes positivity consequences of interval membership explicit, specifies the subtype coercions in the selected-sector equivalence, and supplies both arguments to `Finset.sum_coe_sort`. All statements remain unchanged; §2.2.34 still awaits full verification.

The corrective revision [e57efb1](https://github.com/alexodas/TruncatedSieveFlux/commit/e57efb16190c20989c9e912a97b7fcf731cf0926) failed in [run 50136563082](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50136563082) with only one reported compilation error, in `cutoffDimension_pos`. The remaining goal contains the identity function from the finite lcm definition. The next repair explicitly reduces it to `d ≠ 0` before applying `omega` to the interval bound. The mathematical statements are unchanged and §2.2.34 remains pending full verification.

The minimal cutoff dimension, prime exponents and selected-period label equivalence and totient reindexing passed the pinned build, kernel replay and repository checks at [d3a5eed](https://github.com/alexodas/TruncatedSieveFlux/commit/d3a5eed266b7dfce59ea035230211d9fa66bb731) in [run 50137409380](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50137409380). Comparator was skipped. The new physical cutoff projector, projection probability and normalized global state scripts require separate verification.

The physical spectral cutoff, its trace and projection probability, and the actual normalized global quantum state passed the pinned build, kernel replay and repository checks at [b1a8fc5](https://github.com/alexodas/TruncatedSieveFlux/commit/b1a8fc5157cfc628dc94fb10a4eb93df4d2f6cfa) in [run 50140409020](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50140409020). Comparator was skipped. The new derived tensor expansion and its orthonormal product family require separate verification.

The derived tensor expansion revision [6c5bfb7](https://github.com/alexodas/TruncatedSieveFlux/commit/6c5bfb79e573bae14517573df06eef133b4d1918) failed compilation in [run 50143568357](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50143568357) with one reported error in `globalSector_projectedBasis_tensor`: the multiplication by a localized coordinate ket produces `Matrix.col`, so the entrywise global tensor formula could not be rewritten before exposing the column evaluation. The repair adds the explicit `Matrix.col_apply` rewrite at the global and local column evaluations, using the same column identity already used in the verified local reconstruction. All statements remain unchanged; §2.2.36 awaits full verification.

The corrective revision [02dd3d6](https://github.com/alexodas/TruncatedSieveFlux/commit/02dd3d6e5954e1d04d23cb7b1855ca6caca8d731) failed in [run 50144239407](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50144239407) with one reported error in the same tensor column proof. The explicit column rewrites now succeed; `push_cast` leaves a reflexive equality between the two identical products. The next repair closes this residual goal by reflexivity. All statements remain unchanged; §2.2.36 awaits full verification.

The derived tensor expansion, positive totient amplitudes, orthonormal physical product-ket family and divisor-indexed expansion passed the pinned build, kernel replay and repository checks at [14d4089](https://github.com/alexodas/TruncatedSieveFlux/commit/14d4089704dd25ddaefc7f3fabb3dacd5cf93942) in [run 50147444164](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50147444164). Comparator was skipped. The new physical local correlation and coherence operator compression scripts require separate verification.

The physical local correlation and coherence operators and their sector-ket compressions passed the pinned build, kernel replay and repository checks at [dc19363](https://github.com/alexodas/TruncatedSieveFlux/commit/dc19363fc7273f9d6f4ebc0625025b633c9691bb) in [run 50149718469](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50149718469). Comparator was skipped. The new full-register observable algebra, tensor compression and global observable definitions require separate verification.

The full-register observable algebra, local threshold projector and commutation properties, global observable self-adjointness and physical tensor compression passed the pinned build, kernel replay and repository checks at [3be3be8](https://github.com/alexodas/TruncatedSieveFlux/commit/3be3be8ea2c0b91e0e194a061e58ccaab18513fe) in [run 50152642164](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50152642164). Comparator was skipped. The new Euclidean local contraction bounds and explicit global product-sector matrix elements require separate verification.

The Euclidean physical norm, local contraction theorems and explicit global product-sector matrix elements passed the pinned build, kernel replay and repository checks at [07f549c](https://github.com/alexodas/TruncatedSieveFlux/commit/07f549c3402da4179c38fe63810fdb7251cc78f0) in [run 50154449565](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50154449565). Comparator was skipped. The new physical tensor contraction and global observable norm bound scripts require separate verification.

The full physical tensor contraction revision [6c3b874](https://github.com/alexodas/TruncatedSieveFlux/commit/6c3b8748b36dc21da8c080a92f3b970ff8e73b10) failed compilation in [run 50156694745](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50156694745) with one reported error in `registerContraction_adjoint`. The unrestricted rewrite of `ketPair_mulVec_left` matched the local abbreviation `w = Aᴴ *ᵥ v` on the left instead of moving A from the intended right-hand pairing. The repair explicitly exposes the second occurrence of w as the adjoint action and applies the previously verified pairing identity in the reverse direction with all arguments specified. All mathematical statements remain unchanged; §2.2.40 awaits full verification.

The positive-semidefinite defect criterion, adjoint contraction, Gram tensor positivity and full physical contraction bounds of the elected global observables passed the pinned build, kernel replay and repository checks at [6fa9db7](https://github.com/alexodas/TruncatedSieveFlux/commit/6fa9db7205d704a089662fbcd763a1653a0842f2) in [run 50159399406](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50159399406). Comparator was skipped. The new arithmetic support and physical expectation expansion scripts require separate verification.

The arithmetic period support revision [4e501cd](https://github.com/alexodas/TruncatedSieveFlux/commit/4e501cdafecd775ea20a28add81fdfd4fb385547) failed compilation in [run 50162100147](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50162100147) with one reported error in `globalCoherenceTransition_period_support`. Rewriting the arithmetic proposition inside an `ite` with `sectorTransitionCompatible_iff` also affects the dependent decidability argument, so the rewrite motive was ill-typed. The repair preserves the original arithmetic conditional and uses the two directions of the compatibility equivalence to prove its positive and negative branches explicitly. All mathematical statements remain unchanged; §2.2.41 awaits full verification.

The corrective revision [1594a6d](https://github.com/alexodas/TruncatedSieveFlux/commit/1594a6d859e3b001532155a82a0112f8dfd6d55f) failed in [run 50163161329](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50163161329) with two residual goals in `globalCoherenceTransition_period_support`. The dependent conditional rewrite is now resolved. Unrestricted simplification in the nonzero-exponent branches rewrote the exponent condition prematurely and converted the natural-number zero test into a Fin zero test. The repair uses only the established conditional identities, eliminates the outer and inner conditionals before rewriting the exponent equality in the positive branch, and directly uses the negated conjunction in the negative branch. All mathematical statements remain unchanged; §2.2.41 awaits full verification.

The arithmetic period-support equivalences, physical coherence transition support, arbitrary-operator expectation expansion and diagonal correlation sum passed the pinned build, kernel replay and repository checks at [5c293cf](https://github.com/alexodas/TruncatedSieveFlux/commit/5c293cf865c7885aa4102f8a13f30904e1c73661) in [run 50164685459](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50164685459). Comparator was skipped. The new multiplicative weight evaluation and exact finite correlation formula require separate verification.

The multiplicative weight and finite correlation revision [a9a6325](https://github.com/alexodas/TruncatedSieveFlux/commit/a9a63259636c31b5d745b04159e9eaae1473e0cb) failed compilation in [run 50166781056](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50166781056) with three reported errors: positivity of the quotient in `cutoffCorrelation_summand`, simplification of its coprimality conditional, and distribution of division through the final conditional summand in `cutoffCorrelation_expectation_exact`. The multiplicative local weight evaluation and transition-weight identity reported no errors. The repair uses `Nat.div_pos` with the positive divisible period and its divisor bound, explicitly exposes the quotient abbreviation in the summand, and eliminates the coprimality conditionals with controlled `if_pos`/`if_neg` rewrites before arithmetic simplification. All mathematical statements remain unchanged; §2.2.42 awaits full verification.

The multiplicative prime-product weight evaluation, Möbius selection rule and exact finite physical correlation expectation passed the pinned build, kernel replay and repository checks at [695fda8](https://github.com/alexodas/TruncatedSieveFlux/commit/695fda843bfd361c34ca5ab6e444ed790aeb26d2) in [run 50167780832](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50167780832). Comparator was skipped. The new exact finite coherence and correlation–coherence relation scripts require separate verification.

The finite coherence revision [f00aaf7](https://github.com/alexodas/TruncatedSieveFlux/commit/f00aaf7d491c7d6d84f21c85e1a16825977d2c7f) failed compilation in [run 50170378079](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50170378079) with two reported errors: a residual positivity obligation for the physical register dimension in `cutoffCoherenceTransition_expectation_double`, and an unresolved projection from an insufficiently typed conditional hypothesis in `cutoffCoherence_inner_sum`. The repair explicitly supplies `cutoffDimension_pos B` to the transition weight identity and proves the negated arithmetic support condition with a typed conjunction before eliminating the conditional. No change to mathematical statements, definitions, or the three elected objectives is made. §2.2.43 awaits full verification.

The exact finite coherence transition and Hermitian observable expectations, and the finite correlation–coherence identity, passed the pinned build, kernel replay and repository checks at [de195f4](https://github.com/alexodas/TruncatedSieveFlux/commit/de195f40d0792f37e643d4c7b12b283e2d1462d8) in [run 50171283377](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50171283377). Comparator was skipped. The new physical dephasing and Fourier diagonal vanishing scripts require separate verification.

The physical dephasing revision [4a66375](https://github.com/alexodas/TruncatedSieveFlux/commit/4a6637591d34dcbf3cd2f379525be6322f0f1d9b) failed compilation in [run 50175840922](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50175840922) with one reported error, `No goals to be solved`, in `coherence_diagonal_zero_of_sector`: the preceding rewrite already closes the equality, leaving a redundant associativity simplification. The repair removes only that redundant tactic. No mathematical statement or definition changes; §2.2.44 awaits full verification.

The full physical diagonal-block vanishing, exact-period dephasing identities and cyclic eigenbasis coherence vanishing passed the pinned build, kernel replay and repository checks at [7cba719](https://github.com/alexodas/TruncatedSieveFlux/commit/7cba71978b4c86277323e4b8ce3e2e67f54f4e26) in [run 50176925213](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50176925213). Comparator was skipped. The new product Fourier dephasing and squarefree nonvanishing scripts require separate verification.

The product Fourier dephasing, product-eigenvector compatibility with the physical correlation operator and squarefree nonvanishing criterion passed the pinned build, kernel replay and repository checks at [0a2d885](https://github.com/alexodas/TruncatedSieveFlux/commit/0a2d885937d5c01345426725979755eeee0cd1a3) in [run 50179394084](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50179394084). Comparator was skipped. The new physical prime bipartition and reduced density matrix scripts, including trace, positivity and the exact sector expansion, require separate verification.

The physical prime bipartition and reduced density matrix revision [7831c2a](https://github.com/alexodas/TruncatedSieveFlux/commit/7831c2abc110332d37ed1336e9be50dc216f2782) failed compilation in [run 50181977206](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50181977206) with one reported error in `partialTraceKetOuter_posSemidef`: the simplifier left the rectangular Gram product unevaluated. The repair explicitly exposes the entrywise finite sum in the Gram identity by definitional equality, then removes the double adjoint of the complex scalar. All definitions and mathematical statements remain unchanged; §2.2.46 awaits full verification.

The physical prime bipartitions, coordinate partial trace, trace-one positive semidefinite reduced matrix, complementary orthogonality rule and exact finite sector expansion passed the pinned build, kernel replay and repository checks at [ea46b59](https://github.com/alexodas/TruncatedSieveFlux/commit/ea46b593a12478789ff4dac22b56541bc52be701) in [run 50182686837](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50182686837). Comparator was skipped. The new arithmetic evaluation of the reduced-state sector entries, by reindexing the common coprime complementary period, requires separate verification.

The exact arithmetic prime reduced-state entry revision [4bce239](https://github.com/alexodas/TruncatedSieveFlux/commit/4bce23974a13ce3b4bfcac615ac7b4284fa18059) failed compilation in [run 50184989817](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50184989817) with two residual goals in `cutoffPrimeReducedEntry_exact`. They are the membership proofs for the dependent argument of `back_period` in the inverse-label and summand-identity steps of the finite bijection. The repair supplies the already established proofs `hs j hj` and `hm` explicitly to the corresponding rewrites. All definitions and mathematical statements remain unchanged; §2.2.47 awaits full verification.

The exact arithmetic evaluation of the physical prime reduced-state entries, including the coprime complementary-period bijection and maximal-exponent cutoff, passed the pinned build, kernel replay and repository checks at [2bda7f1](https://github.com/alexodas/TruncatedSieveFlux/commit/2bda7f10ed4ce9859e506b6d6cd2d25c57973412) in [run 50185706012](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50185706012). Comparator was skipped. The new physical purity, arithmetic shell reduction and finite geometric kernel evaluation scripts require separate verification.

The physical purity and arithmetic shell revision [48b2378](https://github.com/alexodas/TruncatedSieveFlux/commit/48b23780fbf3e641197aabb1ad9ed7df2d0d3d23) failed compilation in [run 50188606731](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50188606731). The reported errors concern three proof sites: a residual true conditional in the orthonormal rank-one reconstruction, the syntax of the cast-and-case-split tactic sequence in `cutoffPrimeReducedEntry_real` (with consequent residual goals), and the missing explicit range parameter of `Fin.sum_univ_eq_sum_range` in the shell reduction. The repair simplifies the true conditions, uses separate tactics for the conditional casts, and supplies the range parameter. All definitions and mathematical statements remain unchanged; §2.2.48 awaits full verification.

The corrective revision [02fbe33](https://github.com/alexodas/TruncatedSieveFlux/commit/02fbe3335fe33b4ce84c5a2c0556f78b72d14928) failed compilation in [run 50190430741](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50190430741) with a single error in `cutoffPrimeReducedEntry_real`. The simplifier made no progress on the coprimality conditional during conversion from real to complex scalars. The repair reindexes both sums over the same filtered interval before moving the cast through the sum. All definitions and mathematical statements remain unchanged. §2.2.48 awaits full verification.

The physical reduced-state purity identity, arithmetic shell formula and finite geometric kernel evaluation passed the pinned build, kernel replay and repository checks at [db92ca7](https://github.com/alexodas/TruncatedSieveFlux/commit/db92ca76cd88551f9caeb9ef03c1181caebdf110) in [run 50192281929](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50192281929). Comparator was skipped. The new logarithmic restricted-totient estimate, normalized convergence, positive quadratic denominator and uniform inverse-square ratio majorant in §2.2.49 require separate verification.

The logarithmic totient estimates and uniform ratio-majorant revision [3ae5234](https://github.com/alexodas/TruncatedSieveFlux/commit/3ae52340d3bf5faa470986fc8a0d938bbca3729f) failed compilation in [run 50194582312](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50194582312) with one reported error in `restrictedTotientSum_normalized_tendsto`: the composed real logarithmic limit was not simplified to the explicit natural-indexed function. The repair exposes function composition via `Function.comp_def`. All definitions and mathematical statements remain unchanged; §2.2.49 awaits full verification.

The logarithmic restricted-totient estimate, normalized convergence, positive quadratic denominator and uniform inverse-square ratio majorant passed the pinned build, kernel replay and repository checks at [f8ddc25](https://github.com/alexodas/TruncatedSieveFlux/commit/f8ddc25bd77c6c7b889477037c822b3181e7e6b8) in [run 50195096413](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50195096413). Comparator was skipped. The new quotient floor-error estimate and quantitative fixed-divisor ratio and limit in §2.2.50 require separate verification.

The quantitative fixed-divisor ratio revision [36774ba](https://github.com/alexodas/TruncatedSieveFlux/commit/36774ba57111eafd83446c1a68df7c01e472404d) failed compilation in [run 50222079351](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50222079351) at the ratio error proof: the Lean parser read the adjacent closing absolute-value bar and multiplication sign as the token `|*`, preventing elaboration of the remaining proof. The repair separates the closing bars from multiplication and division signs. All definitions and mathematical statements remain unchanged; §2.2.50 awaits full verification.

The integer-quotient floor correction, logarithmic fixed-divisor error bound and prime-product ratio limit passed the pinned build, kernel replay and repository checks at [276eeab](https://github.com/alexodas/TruncatedSieveFlux/commit/276eeabcb5aaab23f6e75a49d03d2a9608943e55) in [run 50223006039](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50223006039). Comparator was skipped. The new physical arithmetic bridge, scaled correlation and coherence limits and quantitative classical–quantum comparison of §2.2.51 require separate verification.

The physical arithmetic bridge revision [7911915](https://github.com/alexodas/TruncatedSieveFlux/commit/79119156d2c815922c03bb1840a7b51ecb78d62e) failed compilation in [run 50250585328](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50250585328) at two cross-module proof sites. The finite expressions of `cutoffTotientWeight` and `cutoffPrimeTotientRatio` cannot be unfolded by clients of the physical module because their bodies are not exposed. The repair exports the two exact definitional equality lemmas from within the independent physical module and uses these lemmas in the bridge. All original definitions, mathematical statements and dependency directions remain unchanged; §2.2.51 awaits full verification.

The corrective bridge revision [d4a64ab](https://github.com/alexodas/TruncatedSieveFlux/commit/d4a64ab4fa357ef1d77909737996875ff08f548a) failed compilation in [run 50251315540](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50251315540): Lean's module system rejects exporting a definitional equality lemma when the definitions involved are not exposed. The repair adds the `@[expose]` attribute to precisely the two existing arithmetic definitions, leaving their bodies, the bridge statements and the proof dependency direction unchanged. No new mathematical assumption is introduced; §2.2.51 awaits full verification.

The physical arithmetic bridge, exact complex and real correlation expectation ratios, scaled correlation and coherence limits and elected quantitative classical–quantum comparison passed the pinned build, kernel replay and repository checks at [0c1af04](https://github.com/alexodas/TruncatedSieveFlux/commit/0c1af047996ef8f7d2e8ba69cc2455c65482c395) in [run 50251999005](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50251999005). Comparator was skipped. The new zero-extended physical shell series, geometric majorant, dominated-convergence purity and entropy limits in §2.2.52 require separate verification.

The zero-extended physical shell series, uniform summable geometric majorant, Tannery dominated-convergence argument and exact limiting physical prime purity and linear entropy passed the pinned build, kernel replay and repository checks at [40f037c](https://github.com/alexodas/TruncatedSieveFlux/commit/40f037c4311be50a3eb46f2e8c7f6d6777d13c4b) in [run 50255321860](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50255321860). Comparator was skipped. The new finite physical nonseparability and entropy–classical-correlation identity in §2.2.53 require separate verification.

The finite physical nonseparability and entropy comparison revision [8f6f621](https://github.com/alexodas/TruncatedSieveFlux/commit/8f6f6217c1f6f0442657452b6c69ff4c580c0165) failed compilation in [run 50257500422](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50257500422). The repair gives the restricted-sum summand and its nonnegativity explicit types for `Finset.single_le_sum`, and derives the positivity of the coprime tail index directly from the strict quotient bound. All definitions and mathematical statements remain unchanged; §2.2.53 awaits full verification.

The finite physical prime/complement nonseparability proof via the positive reduced-state minor, its supporting strict restricted-totient inequality and the identity with the square of the limiting classical correlation passed the pinned build, kernel replay and repository checks at [50f8c20](https://github.com/alexodas/TruncatedSieveFlux/commit/50f8c205d40622c3e5eb77c57f3fe85d4ecefa31) in [run 50259014983](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50259014983). Comparator was skipped. The new explicit Fourier eigenbasis and canonical product dephasing proofs in §2.2.54 require separate verification.

The explicit local and CRT product Fourier eigenbasis revision [3fa2ad4](https://github.com/alexodas/TruncatedSieveFlux/commit/3fa2ad4ff2a955a9c8c8da7b98d2f9260a14ce7e) failed compilation in [run 50261492460](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50261492460) at a single rewriting step: unfolding the phase ratio exposes complex conjugation as `starRingEnd ℂ`. The corrective proof uses the power-preserving ring-homomorphism lemma directly in that representation. All mathematical definitions and statements remain unchanged; §2.2.54 awaits full verification.

The explicit local normalized Fourier kets, physical translation eigenvalue, orthonormal pairings, identity resolutions in the local and CRT product bases, and canonical product dephasing expectation identities passed the pinned build, kernel replay and repository checks at [ba7a498](https://github.com/alexodas/TruncatedSieveFlux/commit/ba7a498bc752e34326737cc57c4977e01cad4b47) in [run 50262459937](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50262459937). Comparator was skipped. The new convex-mixture normalization and padded reduced-state entrywise convergence proofs in §2.2.55 require separate verification.

The normalized convex product Fourier mixture and zero-padded physical reduced-state entry identities and limits passed the pinned build, kernel replay and repository checks at [11e3f62](https://github.com/alexodas/TruncatedSieveFlux/commit/11e3f6236e8c5883d83e0541b06dc88b6c5a522d) in [run 50264186626](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50264186626). Comparator was skipped. The new physical group bipartition rectangle and maximal-prime-power nonseparability proof in §2.2.56 require separate verification.

The general physical prime-bipartition revision [d0d9645](https://github.com/alexodas/TruncatedSieveFlux/commit/d0d9645566a1faf5cdc83e0c305266b0ff899be4) failed compilation in [run 50267131636](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50267131636) with two reported proof errors. The correction rewrites the subtype products into products over their finite index sets in the forward direction, and explicitly uses the inverse equivalence identity in the overlap reindexing. All definitions and mathematical statements remain unchanged; §2.2.56 awaits full verification.

The physical prime-group factorization and overlap rectangle identity, maximal prime-power bounds and nonseparability across every nontrivial bipartition of the coherent cutoff state passed the pinned build, kernel replay and repository checks at [cb638b1](https://github.com/alexodas/TruncatedSieveFlux/commit/cb638b1d90318092a8696743c800d3ef4174becb) in [run 50268057573](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50268057573). Comparator was skipped. The three elected M012 statements and their general mesoscopic comparison in §2.2.57 require separate verification.

The consolidated M012 statement revision [ff88bf1](https://github.com/alexodas/TruncatedSieveFlux/commit/ff88bf17414b6dc757f0f10c270eba17ce12a528) failed compilation in [run 50270781145](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50270781145) with one reported elaboration error: the positive-semidefinite clause of the consolidated entanglement theorem requires the scoped complex and matrix order instances used by the already verified physical density result. The correction opens those scopes locally for the declaration. All definitions, hypotheses and mathematical conclusions remain unchanged; §2.2.57 awaits full verification.

The three elected declarations `classicalQuantumCorrelationTheorem`, `arithmeticEntanglementTheorem` and `moebiusQuantumCoherenceTheorem`, together with the general mesoscopic classical–quantum error comparison, passed the pinned build, kernel replay and repository checks at [2d806f5](https://github.com/alexodas/TruncatedSieveFlux/commit/2d806f5fbabb267174dba996bf97ec94fa7c3945) in [run 50271340558](https://github.com/alexodas/TruncatedSieveFlux/actions/runs/50271340558). Comparator was skipped. This completed the elected M012 mathematical proof programme on the research branch. The subsequent strict independent comparison of all three declarations also passed, as recorded in the [Arithmetic–Quantum Correspondence independent comparison candidate](#arithmeticquantum-correspondence-independent-comparison-candidate) section. Scientific promotion, novelty assessment and external registration remain separate decisions.
