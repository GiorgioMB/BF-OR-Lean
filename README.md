# BF-OR-Lean

[![CI](https://github.com/GiorgioMB/BF-OR-Lean/actions/workflows/ci.yml/badge.svg)](https://github.com/GiorgioMB/BF-OR-Lean/actions/workflows/ci.yml)

A Lean 4 formalization of the main results of

> Giorgio Micaletto and Tebe Nigrelli. *Local Limits and Fast Bounds for Ollivier–Ricci
> Curvature.* 2026.

Appendix C of the paper describes the formalization. It builds with the Lean version in
`lean-toolchain` and the Mathlib commit in `lake-manifest.json`, has no `sorry`, and declares no axioms. CI builds it
and checks that the theorems below depend only on `propext`, `Classical.choice`, and `Quot.sound`
(`scripts/CheckAxioms.lean`, `scripts/check_axioms.py`).

```bash
lake exe cache get
lake build
```

## Results

| Paper | Lean | File |
|---|---|---|
| Proposition 4.2 | `savings_paper` | `PaperTQ.lean` |
| Theorem 5.2 | `attainable_range_paper` | `AttainableRange.lean` |
| Theorem 5.3 (i) | `tq_lower_paper` | `PaperTQ.lean` |
| Theorem 5.3 (ii) | `tq_upper_paper` | `PaperTQ.lean` |
| Theorem 5.3 (iii) | `tq_range_paper` | `PaperTQ.lean` |
| Theorem 5.3 (iv), the bound `η'` | `tq_upper_blocks_paper` | `PaperTQ.lean` |
| Lemma 6.1 | `determined_paper` | `Determinacy.lean` |
| Proposition 6.4 (i), routing around the open pairs | `routing_paper` | `Routing.lean` |
| Proposition 6.4 (ii), the width of the attainable range | `width_paper` | `Routing.lean` |
| Theorem 6.2 (i), the condition | `threshold_dominance_paper` | `HyperbolicLimit.lean` |
| Theorem 6.2 (i), its probability given the heights | `dominance_share_paper` | `HyperbolicLimit.lean` |
| Theorem 6.2 (i), the value of `c(α)` | `c_closed_form_paper` | `HyperbolicLimit.lean` |
| Theorem 6.2 (i), the maximum of `c(α)` | `c_max_paper` | `HyperbolicLimit.lean` |
| Theorem 6.2 (iv), the region `Q` | `region_joined_paper` | `HyperbolicLimit.lean` |
| Theorem 6.3 (iii), the estimates | `soft_bound_paper` | `HyperbolicLimit.lean` |
| Theorem 6.2 (i)–(iii), under `mecke` and `thinning` | `LimitModel.hrg_zero_paper` | `HRGZero.lean` |
| Theorem 6.2 (iv), under `mecke` and `count` | `LimitModel.hrg_zero_dense_paper` | `HRGZero.lean` |
| Theorem 6.2 (iv), the counting step | `LimitModel.three_points_paper` | `HRGZero.lean` |
| Theorem 6.3, under `mecke` and `thinning` | `LimitModel.hrg_soft_paper`, `LimitModel.hrg_soft_prob` | `HRGSoft.lean` |

## How the statements relate to the paper

**Distance.** Any `GraphMetric`: `0` on the diagonal, `1` on edges, at least `1` between distinct
vertices and at least `2` between distinct non-adjacent ones, the triangle inequality, and symmetry.
Theorem 5.3 (ii) also needs `ThreeApart`: distinct non-adjacent vertices without a common neighbor
are at distance at least `3`. The shortest-path distance of a connected graph has both properties
(`graphMetric_dist`, `threeApart_dist`).

**Measures.** `OneStepAt G μ u`: `μ u` is a probability measure with support in `N[u]`. Proposition 4.2 and
Theorem 5.3 hold for every one-step measure; locality enters only in Theorem 5.2.

**`W₁`.** The infimum of the cost over couplings. That it depends only on the residuals, the finite
form of Villani's Corollary 1.16, is proved by splicing (`W1_eq_W1_resid`); no duality is used.

**Theorem 5.2.** With `L` the listed vertices and `K = L ∪ N(L)` (Definition 5.1), a consistent
graph is any connected graph `G'` with a map, injective on `K`, that preserves the lists of the
vertices of `L` and the degrees of the vertices of `K` (`Consistent`); the paper's `K ⊆ V(G')` is
the case of the inclusion. Locality is that the measures of `G'` at `i` and `j` are those of `G`,
carried by the map (`Agrees`). The ends are `kappaF ∅` and `kappaMax`, that is, `1 − W₁` with
`dist_F`, which is `d_F` on `U_i × U_j` (`crossDist`, `chargedDist`); this equals `1 − 3τ + σ*_F`.
A consistent graph has the curvature of its own pairs `F_{G'}`, which are admissible
(`range_bounds`). The listed edges, the pairs of an admissible `F`, and
pendant vertices that complete the degrees form a connected consistent graph with the curvature of
`F` (`realize_kappa`).

**Theorem 5.3.** `η` is the maximum value of a flow along single edges (`maxFlow`), and it is
attained (`isGreatest_maxFlow`). Parts (ii) and (iii) are stated for every `η' ≥ η`, which covers
`κ̄_TQ` (`η' = η`) and the `η'` of (iv): every coupling of the residuals moves at most `η` along
edges (`adjMass_le_maxFlow`), every bound on that mass is at least `η` (`maxFlow_le`), and the `η'`
of (iv) is such a bound (`adjMass_le_blocks`). `X₃` and `Y₃` are `IsFarX` and `IsFarY`, as defined in
the theorem, and any subsets of them may be used. In (iv), `B` is any upper bound of the
expression that the paper maximizes, and the blocks are any partition that no edge `p ∼ q` with
`r(p) > 0 > r(q)` outside `{i, j}` crosses; the paper's choices, the maximum and the connected
components, are instances. Part (i) holds for every partial plan, so the order of the greedy plan of
(iv) does not affect validity.

## Not formalized

Lemma 4.1 and Corollary 5.4 as stated, the running time in Theorem 5.3 (iv), Theorem 6.5 beyond
its deterministic step (Proposition 6.4 (ii), `width_paper`), the equality results of Appendix B, and
the experiments, which are in
[Curvature-Transfer-Code](https://github.com/GiorgioMB/Curvature-Transfer-Code).

## Layout

| File | Contents |
|---|---|
| `OllivierBF/Transport.lean` | couplings, cost, `W₁` |
| `OllivierBF/Graph.lean` | `GraphMetric`; `C`, `U_u`, `S` |
| `OllivierBF/Residual.lean` | `W₁` depends only on the residuals; savings of partial plans |
| `OllivierBF/OneStep.lean` | one-step measures, `κ_μ`, `r₊`, `r₋`, `τ` |
| `OllivierBF/TQ.lean` | edge mass, `ThreeApart`, distance-`3` pairs, blocks |
| `OllivierBF/AttainableRange.lean` | Theorem 5.2 |
| `OllivierBF/PaperTQ.lean` | Proposition 4.2 and Theorem 5.3 |
| `OllivierBF/Determinacy.lean` | Lemma 6.1 |
| `OllivierBF/Routing.lean` | Proposition 6.4: a single point when a coupling avoids the open pairs; the width of the range |
| `OllivierBF/HyperbolicLimit.lean` | Theorems 6.2 and 6.3: the steps of the proofs that do not involve the Poisson process |
| `OllivierBF/LimitModel.lean` | the law of the typical edge, the dominance formula, dominated convergence |
| `OllivierBF/HRGZero.lean` | Theorem 6.2 |
| `OllivierBF/HRGSoft.lean` | Theorem 6.3 |

Theorems 6.2 and 6.3 take two hypotheses about the Poisson process, which the formalization states
and does not prove, since Mathlib has no point processes, Palm distributions or Mecke equation:
`mecke`, the law of the typical edge, and `thinning`, the dominance probability given its endpoints.
Part (iv) of Theorem 6.2 takes `count` instead of `thinning`. Everything else in their proofs is proved.
