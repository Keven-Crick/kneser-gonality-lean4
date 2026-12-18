# Divisorial gonality and scramble number of two-subset Kneser graphs

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25393322.svg)](https://doi.org/10.5281/zenodo.25393322) · **Zenodo (PDF + archive):** [10.5281/zenodo.25393322](https://zenodo.org/records/25393322) (Concept DOI: [10.5281/zenodo.25393321](https://doi.org/10.5281/zenodo.25393321)) · **Writeup:** [kevencrick.com/p/kneser-gonality-lean4/](https://kevencrick.com/p/kneser-gonality-lean4/)

**Keven Crick** · [ORCID 0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205)
Lean 4.37.0 · core library only (`Init`) · Apache-2.0

## Result

Write $KG(n,2)$ for the Kneser graph on the two-element subsets of $\{0,\ldots,n-1\}$. Two vertices are adjacent exactly when they are disjoint. For every $n\ge5$,

$$
\operatorname{sn}(KG(n,2))=\operatorname{dgon}(KG(n,2))=
\begin{cases}
4,& n=5,\\
\binom{n-1}{2},& n\ge6.
\end{cases}
$$

The scramble whose eggs are the edges is optimal for every $n\ge5$. Its hitting number is $\binom{n-1}{2}$, and its minimum egg-cut has $2\binom{n-2}{2}-2$ edges. In particular, $KG(6,2)$ has value 10 and $KG(7,2)$ has value 15.

The development formalizes only $k=2$. A written, unformalized note on general $k$ exists.

## Prior work

- **Kneser graphs.** The gonality of Kneser graphs is studied by L. A. Ballinas, W. Caine, D. B. Hopkins and D. Rivera Laboy in arXiv:2609.00258v3.
  - Section 3 of that paper already shows that sn(KG(5,2)) = gon(KG(5,2)) = 4.
  - Theorem 1.1 of that paper gives the $k=2$ value from $n=8$ onward.
  - Section 5.1 already discusses the edge-scramble cut test for $k=2$. It credits the restricted-connectivity result of C. Balbuena and X. Marcote (doi:10.1016/j.amc.2018.09.072).
  - Together these give the $k=2$ cut bound behind $n=6$ and $n=7$, so those cases also follow from earlier results.
- **The inequality sn ≤ dgon.** This is due to M. Harp, E. Jackson, D. Jensen and N. Speeter (doi:10.1016/j.dam.2021.11.003). This package re-proves it in Lean for finite simple graphs.
- **What this package adds.** Every value formalized here is stated in, or follows from, arXiv:2609.00258v3 together with Balbuena and Marcote. The contribution is a machine-checked Lean proof: one statement covering all $n\ge5$, an integer incidence proof of the exact egg-cut value (this proof route is not stated in arXiv:2609.00258; priority unassessed), and an explicit Petersen divisor with checked firing vectors.
- **Prior formalizations.** No prior Lean 4 formalization of the scramble number or divisorial gonality of Kneser graphs was found in dated searches of GitHub and Palomar (December 18, 2026); absence of a hit does not establish global priority.

## Definitions

The definitions are in [Basic.lean](KneserGonality/Basic.lean) and follow the standard ones.

- **Graph.** A `Graph V` is a finite simple graph. It has a complete duplicate-free vertex list and a symmetric, loopless Boolean adjacency.
- **Divisors and firing.** A divisor is an integer function on vertices. Firing an integer vector $f$ gives $D-Lf$, where $Lf(x)=\sum_{y\sim x}(f(x)-f(y))$.
- **Rank at least one.** `RankOne G D` says that for every vertex $x$ there is an $f$ such that $D-Lf$ is effective and positive at $x$.
- **Divisorial gonality.** `dgon` is the least degree of an effective divisor of rank at least one.
- **Eggs and scrambles.** An egg is a nonempty vertex set that induces a connected subgraph. A scramble is a finite list of eggs.
- **Hitting and egg-cut numbers.** A hitting set meets every egg. An egg-cut is a vertex set $A$ such that both $A$ and its complement contain a whole egg; its size is the number of edges between $A$ and its complement.
  - On connected graphs this equals the minimum over edge sets whose deletion leaves two components that each contain an egg.
- **Order and scramble number.** The order of a scramble is the minimum of its hitting and egg-cut numbers. `sn` is the greatest order of a scramble.

Both extrema are attained, and this is proved in `gon_min` and `sn_max` before they are used.

## Lean statements

| Result | Declaration |
|---|---|
| Complete formula for every $n\ge5$, with $n=5,6,7$ and $n\ge6$ specializations | `all_k2`, `petersen`, `six`, `seven`, `from_six` in Solution |
| Hitting and egg-cut minima of the edge scramble, with witnesses | `uniform_exact` in Solution |
| Lower bound from an arbitrary rank-at-least-one divisor | `rank_lower` in Solution |
| The scramble inequality sn ≤ dgon for finite simple graphs | `sn_le_dgon` in Scramble |
| Incidence identity for cuts and the discrete Cauchy–Schwarz bound | `cut_identity`, `cut_cs` in Cuts |
| Petersen divisor $2[01]+2[23]$ of rank at least one and degree 4 | `petersen_divisor` in Winning |

## Build and check

Use the pinned toolchain (`leanprover/lean4:v4.37.0`). The package has no Lake dependencies.

```bash
sha256sum -c SHA256SUMS
lake build
lake env leanchecker --fresh KneserGonality.Solution
```

## Verification

These sources were checked on 18 December 2026 with the pinned Lean 4.37.0 release on two architectures, x86_64 and aarch64, in an independent lab run. The run used the original package, which also contains a separate statement file.

- **Build.** `lake build KneserGonality.Solution` exits 0 with no warnings. The 10 modules contain 1,285 lines and 107 theorems.
- **Axioms.** `#print axioms` was run for all 107 theorems. Each depends only on `propext`, `Classical.choice` and `Quot.sound`, or on a subset of them.
- **Kernel replay.** `lake env leanchecker --fresh KneserGonality.Solution` exits 0 on both architectures.
- **Statements.** The fully elaborated types of the 11 main theorems are identical to those of an independent statement file with the same definitions. The digest of the `pp.all` output is `b6d01b79dec47a0598adc2f48a65ca06dfa6b26e08aeadeefa9842a96a11ff01`.
- **False variants are rejected.** Each of 14 deliberately false variants of the main statements fails to check, with the error inside the altered statement. Examples include a wrong value at $n=5$, $6$ or $7$, the range $n\ge4$, and the cut or hitting number off by one.
- **Altered definitions are rejected.** Each of 14 altered definitions breaks the proof. Examples include eggs that may be empty or disconnected, rank one without effectivity, a complete-graph Laplacian, one-sided cuts and the scramble number taken as a minimum.
- **Unused default.** A control mutation of the default value used in the extremum definitions does not affect the proof, because attainment is proved before that value could be read.
- **Automated mutations.** A further automated run of 19 mutations was made on `Solution.lean` and `Scramble.lean`. All 19 fail to check.

## Licence

Apache-2.0. See [LICENSE](LICENSE).

---

## Manuscript & Fail-Closed Verification

- **Manuscript:** `latex/main.pdf` (sources in `latex/main.tex`, `latex/references.bib`, `latex/main.bbl`, Version `v1.0.0`, Apache-2.0)
- **Fail-Closed Verification:** `python3 -IB repro/verify_all.py` (add `--lake /path/to/lake` for live build and `leanchecker --fresh`)
