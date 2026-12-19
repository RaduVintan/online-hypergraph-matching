# Online Hypergraph Matching Beyond Greedy

Radu Vintan

This Lean 4.37.0 development accompanies the manuscript of the same title.
It treats unweighted online matching with adversarial edge arrivals fixed
independently of the algorithm's random choices. It is a port of the original
Lean 4.19.0 project. The project pins mathlib v4.37.0 and its dependencies
in the Lake manifest.

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-11-20-000003.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000182&version=1)

## Statements to review

Read [Challenge.lean](Challenge.lean) for the definitions and the three
statements. It imports only mathlib. The proof placeholders in this file
are intentional. [Solution.lean](Solution.lean) imports the proof development
independently. Each solution theorem has the same name and type as its
counterpart in the challenge. The solution never imports the challenge.

| Declaration in `HypergraphMatching` | Mathematical content | Proof in the development |
| --- | --- | --- |
| `explicitGain` | For every fixed rank $k\ge 3$, the explicit $\varepsilon_k$ in (32) is positive. A single causal policy achieves $1/k+\varepsilon_k$ on every prefix of every stream of rank at most $k$. | `UniformGain.sampled` |
| `boundedRank` | The optimal ratio strictly exceeds $1/k$ for each $k\ge 3$ and $k\rho_k\to 1$ for bounded-rank inputs as the rank grows. | `Online.bounded_rank` |
| `uniformRank` | The strict improvement and the limit hold for simple $k$-uniform inputs. | `Online.uniform_rank` |

The gain in the first statement takes only the rank as an argument. The
policy is chosen before the arrival sequence, its length and the comparison
matching. A feasible output is a set of arrival indices whose edges are pairwise
disjoint. A stream uses natural
numbers as vertex labels. The bounded-rank model allows repeated or empty
edges. The simple uniform model requires distinct edges of size $k$ in the
prefix being measured.

A policy returns the expectation of each real test of the accepted set.
Positivity on feasible matchings and normalization give a probability law
on the finite output space. Causality constrains the entire joint law of
each prefix. In particular, choosing a longer horizon cannot change earlier
decisions in distribution. The theorem compares with every feasible set,
which includes a maximum matching. The finite formulation
`UniformGain.finiteBound` spells out the maximum and the finite expectation.

## Proof map

* [UniformGain.lean](UniformGain.lean) makes the choices of scales and the
  resulting positive gain explicit. The sampling guarantee combines a
  structural bound for large comparison matchings with a positive-probability
  event for small ones.
* [Matching/Policy.lean](Matching/Policy.lean) states the common model for
  the constructive guarantee and upper bound.
* [Matching/Packing.lean](Matching/Packing.lean) and
  [Matching/Upper.lean](Matching/Upper.lean) establish the packing result
  and the hard distribution. [Matching/Ratio.lean](Matching/Ratio.lean)
  transfers the upper bound to the edge-arrival model and proves the limits.
* [Matching.lean](Matching.lean) collects the proofs and prints the main
  statements and their axiom dependencies. See [audit.txt](audit.txt) for
  a local verification transcript.

The compared statements omit the bit-complexity guarantee, the sharper
asymptotic rate in Appendix B, and the vertex-arrival reduction. They make
no separate claim for the partite subclass. Appendix C of the paper gives
a more detailed correspondence.

## Reproduce the checks

Install [elan](https://github.com/leanprover/elan) and Git. Open a terminal
in the directory containing `lakefile.toml` and run

```sh
lake exe cache get
lake build
lake env lean Matching.lean
lake env lean Solution.lean
```

Keep the committed `lake-manifest.json` so that the pinned dependencies
are used. Building the challenge reports three deliberate proof holes.
Building the solution alone with `lake build Solution` requires none.
The audited main results depend only on `propext`, `Classical.choice` and
`Quot.sound`.

For an independent comparison on Linux, install bubblewrap and use
`lake comparator` as an unprivileged user in a fresh checkout. The
[configuration](comparator.json) names the three claims to compare.
See [Palomar's submission guide](https://palomar-registry.org/how-to-submit)
for the verification process. The registry runs its own checks.

## Provenance and license

Radu Vintan contributed prior mathematical work, notes and iterative
guidance. OpenAI's ChatGPT was used extensively to develop the algorithms
and proofs, write the Lean formalization and draft the paper. ChatGPT
also prepared the 4.37.0 port and the Comparator interface using the
[Palomar template](https://github.com/PalomarRegistry/PalomarTemplate).
Human review covered the algorithm, Section 2 proofs and high-level
strategy. The remaining arguments have not been fully scrutinized by a
human. [formalization.yaml](formalization.yaml) records the scope and
provenance. A machine check establishes formal claims only to the extent
that the statements model the intended problem.

The code in this repository is licensed under [Apache-2.0](LICENSE).
The companion manuscript is distributed separately.
