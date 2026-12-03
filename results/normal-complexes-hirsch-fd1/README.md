# Partly known: a normal complex with flag deficiency 1 that violates the Hirsch bound

**Partly known.** The witness below is Figure 4 of Brent Holmes, *Lower bounds for the diameter of the dual graph of a normal complex*, Electronic Journal of Combinatorics 25(1) P1.60 (2018), [arXiv:1611.07354](https://arxiv.org/abs/1611.07354), up to relabelling (A, B, C, D, E, F, G ↦ 0, 2, 1, 5, 3, 4, 6), already published there as a normal complex beyond the Hirsch bound. Holmes does not compute the flag deficiency; what is new here is only that this complex has fd = 1, which answers Benedetti and Menara's Question 9.3 as printed. We found Holmes's paper on December 3, 2026, after this folder was merged, while checking an extension.

**Witness:** Δ = {012, 123, 034, 025, 145, 345, 036, 136, 056, 156} on 7 vertices: normal, fd(Δ) = 1, and the facets 012 and 345 are at distance 5 > 4 = n − d in the dual graph.

**In plain words:** Glue triangles together along their edges, and count how many edge-crossings it takes to walk from one triangle to another. The diameter is the largest, over all pairs of triangles, of the fewest crossings needed to walk from one to the other. An old guess, the Hirsch bound, says the diameter is at most (number of corners) minus 3. It is false in general, but Karim Adiprasito and Bruno Benedetti proved it for well-connected shapes of a special kind called flag. A recent paper asks whether it still holds for well-connected shapes one step away from flag. We found a well-connected shape of ten triangles on seven corners, one step away from flag, where two triangles are five crossings apart: every walk between them needs at least five crossings, one more than the bound allows. So the answer to the question, as printed, is no.

## The statement

From Bruno Benedetti and Giuliamaria Menara, *Diameter bounds for complexes that are close to flag or close to normal*, [arXiv:2611.08071v1](https://arxiv.org/abs/2611.08071v1), quoted from the rendered pages.

Page 21: "**Question 9.3.** Do normal complexes with fd(∆) = 1 satisfy the Hirsch bound? By Main Theorem B and Proposition 8.3, the maximum of diam(∆) over normal 3-dimensional complexes with fd = 1 on n vertices lies between n − 7 (for n ≥ 14) and 2(n − 4)."

Definitions:

- **Diameter and the Hirsch bound** (page 1): "Let ∆ be a pure simplicial complex of dimension d − 1. We write diam(∆) for the diameter of the dual graph G(∆) of ∆". "A possible linear bound n − d, proposed by Hirsch" is the Hirsch bound. The diameter of a graph is the maximum, over pairs of vertices (here facets), of the shortest-path distance between them.
- **Dual graph** (page 7): its "edges join facets that are adjacent, i.e. that share exactly d − 1 vertices".
- **Normal** (page 1): "complexes ∆ where for every face σ, including the empty one, the facets containing σ induce a connected subgraph of G(∆)".
- **Flag** (page 2): "if every minimal nonface has two elements".
- **Link** (page 7): "lk_∆(σ) = {τ : τ ∩ σ = ∅, τ ∪ σ ∈ ∆}".
- **Flag deficiency** (page 3): "fd(∆) := min{k : ∆ is k-locally flag} = 1 + max{|σ| : σ ∈ ∆, lk_∆(σ) is not flag}, where by convention max ∅ := −1. Hence fd(∆) = 0 if and only if ∆ is flag, and fd(∆) ≤ 1 if and only if ∆ is locally flag."

## The witness and certificate

∆ is the pure 2-dimensional complex (d = 3) on n = 7 vertices with the ten facets

012, 123, 034, 025, 145, 345, 036, 136, 056, 156.

- **Normal.** For every face, including the empty one, the facets containing it induce a connected subgraph of the dual graph.
- **fd(∆) = 1.** The only face with a non-flag link is the empty face, whose link is ∆ itself. ∆ has twelve minimal nonfaces with three elements, for example 013. Every vertex link is a triangle-free graph and so is flag, and every edge link is a set of points.
- **diam(∆) = 5 > 4 = n − d.** The facets 012 and 345 are at distance 5 in the dual graph.

This is consistent with the paper's Main Theorem B, which gives diam(∆) ≤ 2(n − d) = 8 for normal locally flag complexes.

The witness is a triangulated surface with boundary. Every vertex link is a path, except that of vertex 6, which is a 4-cycle. Every edge lies in one or two triangles. There are 18 edges and the Euler characteristic is 7 − 18 + 10 = −1. The six boundary edges form two boundary 3-cycles, 014 and 235; neither is a facet. An odd Euler characteristic with two boundary circles means the surface is non-orientable: a projective plane with two holes.

## How it was checked

`src/final_check.py` uses only the Python standard library.

- **Diameter.** By breadth-first search, and again by Floyd–Warshall.
- **Normality.** By breadth-first search restricted to the facets containing each face, and again by union-find over every vertex subset of size at most 3.
- **Flagness of every link.** By listing minimal nonfaces, and again by comparing each link with the clique complex of its 1-skeleton.
- **Planted defects.** Two triangles sharing one vertex are rejected as not normal. The boundary of a triangle is recognised as not flag, and a strip of triangles has diameter exactly n − d. Adding a facet changes the diameter.

Gate output on GitHub Actions (December 2, 2026): 16 of 16 checks passed.

## Lean

`lean/` is a Lake project on the repository's pin (Lean v4.36.0, Mathlib fc4f59e577fe). `NormalHirsch/Question93.lean` builds the paper's definitions from scratch, since Mathlib has no abstract simplicial complexes. A complex is a nonempty family of subsets of `Fin N` closed under subsets, and n is the size of its vertex set, the union of its faces. Facets are the maximal faces, and the dual graph is a Mathlib `SimpleGraph` on the facets, with two facets adjacent when they share exactly d − 1 vertices. diam is Mathlib's `SimpleGraph.diam` of that graph. Normal means that for every face σ, including the empty one, the subgraph induced on the facets containing σ is `Connected`. The link is {τ : τ ∩ σ = ∅, τ ∪ σ ∈ Δ}. A minimal nonface is taken inside the complex's own vertex set, as on page 7, and flag means every minimal nonface has two elements. fd is 1 + max{|σ| : σ ∈ Δ, lk(σ) not flag} with max ∅ = −1. `Question93` says that every such complex with 2 ≤ d, pure with facets of size d, normal and with fd = 1 has diam ≤ n − d. The hypothesis 2 ≤ d is not in the question; it only weakens the claim.

The theorem is `NormalHirsch.not_question93 : ¬ Question93`. Purity, the vertex count, fd = 1 and the facet list are checked by `decide +kernel`. Normality is certified by a breadth-first search inside the facets containing each face, which is proved to give reachability in the induced subgraph. The diameter bound uses a level function on the facets, with 012 at level 0 and 345 at level 5, that changes by at most 1 along every edge. So every walk from 012 to 345 has length at least 5, and diam ≥ 5 > 4 = n − d.

As checks of the definitions in the same file (not in the package), fd = 1 for the paper's own non-normal complex of Remark 4.3, which agrees with the paper, ∆ itself is not flag, a full triangle has fd = 0 and its boundary has fd = 1. Two planted false claims, fd(∆) = 0 and a level function that never increases along an edge, are rejected.

`NormalHirsch/Audit.lean` fails the build if the theorem depends on `sorryAx` or on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. Output of the audit in the repository's Lean build on main (`lean.yml`, GitHub Actions run 46967257348, December 2, 2026):

```
NormalHirsch.not_question93 depends on: [propext, Classical.choice, Quot.sound]
```

## Beyond 1.05n

**Witness:** five copies of ∆ in a chain, boundary edge 35 of each copy glued to boundary edge 01 of the next. It is a pure normal 2-complex on n = 27 vertices with fd = 1, and diam ≥ 29 > 28.35 = 1.05n.

Page 2 of the same paper: "However, all known counterexamples to such a linear bound exceed it only by a small constant factor: to our knowledge, no pure normal complex is known whose dual graph has diameter larger than 1.05n, and whether such complexes exist is still open [San13, §5]." The sentence restricts neither the dimension nor the class (polytopes, manifolds). [San13] is the survey by Francisco Santos, [arXiv:1307.5900](https://arxiv.org/abs/1307.5900). Its §5 (page 32) sets a harder target: "Even the construction of polytopes (or pure, normal simplicial complexes, for that matter) with diameter exceeding 2n seems an extremely ambitious goal at this point." The 1.05 matches its introduction (page 2), where the known counterexamples violate the Hirsch bound "by a constant and small factor (25% in the case of unbounded polyhedra, 5% for bounded polytopes)", a factor over n − d rather than over n.

**The chain.** Copy 0 is ∆ on the vertices 0 to 6. For i = 1 to 4, vertex 0 of copy i is vertex 3 of copy i − 1, vertex 1 of copy i is vertex 5 of copy i − 1, and vertices 2 to 6 of copy i are new, numbered 5i + 2 to 5i + 6. Consecutive copies share only the glued edge, so n = 5 · 5 + 2 = 27, with 50 facets. The glued edge lies in exactly two facets, 345 of copy i − 1 and 012 of copy i, and these are the only adjacent facets from different copies. A walk from 012 of copy 0 to 345 of copy 4 crosses each copy in at least 5 steps and each gluing in 1 step, so it has length at least 5 · 5 + 4 = 29. Each vertex link is a path or a 4-cycle, so every link of a nonempty face is flag. The minimal nonface 013 of copy 0 makes the chain not flag, so fd = 1.

**Already known, before the paper.** Brent Holmes, *On the diameter of dual graphs of Stanley-Reisner rings and Hirsch type bounds on abstractions of polytopes*, [Electronic Journal of Combinatorics 25(1), P1.60](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v25i1p60), [arXiv:1611.07354](https://arxiv.org/abs/1611.07354), answers the existence question. Its complexes satisfy Serre's condition (S₂). Its Theorem 2.16 shows that, for a pure complex, this is the same as "locally connected" (Definition 2.11: any two facets are joined by a path of facets each containing their intersection), which is normality. Its Theorem 5.3, µ(3, 8k + 2) ≥ 10k − 1, glues copies of its Figure 7 along a facet and exceeds 1.05n from k = 2 (n = 18, diameter 19); the ratio tends to 5/4. Its Theorem 5.1, µ(4, 4k + 4) ≥ 6k, gives 3-dimensional complexes with ratio tending to 3/2 (not rebuilt here). We rebuilt the Theorem 5.3 complexes for k = 2, 3, 4 from Figure 7 (gluing A, B, C of each copy to I, J, K of the previous one) and recomputed them on the runner (December 3, 2026), together with the chain for t = 1 to 10: pure, normal, n = 18, 26 and 34, diameter exactly 19, 29 and 39, and fd = 2. So the chain is a weaker instance of Holmes's gluing idea. What it adds is fd = 1, which the Theorem 5.3 complexes we rebuilt do not have, and a Lean proof.

With t copies the chain has n = 5t + 2 and diameter exactly 6t − 1 (computed on the runner for t = 1 to 10, proved in Lean only for t = 5), so diam/n tends to 6/5. Nothing here approaches Santos's 2n, and in dimension 2 nothing can: page 2 of the paper improves the Larman–Barnette bound for normal complexes to 2^(d−2)(n − d), which is 2(n − 3) for d = 3. Nothing here concerns polytopes.

**Lean.** `NormalHirsch/Beyond105.lean` uses the definitions of `NormalHirsch/Question93.lean`. `Beyond105` says that there are N, d and a complex Δ on `Fin N` that is pure of dimension d − 1 and normal, with (105/100) · n < diam(Δ) in ℚ, where n is the size of its vertex set. The theorem is `NormalHirsch.beyond105 : Beyond105`, through `NormalHirsch.exists_two_complex_beyond_105`, which also fixes d = 3 and fd = 1. `NormalHirsch.chain5_spec` collects the properties of the chain Δ₅: a complex, pure with d = 3, normal, fd = 1, 27 vertices and diam ≥ 29. The 50 facets are listed with their levels, and `chainFacets_eq` checks by `decide +kernel` that they are exactly the images of the ten facets of ∆ under the five vertex maps; `copyMap_glue` checks that consecutive copies share exactly the glued edge and that other copies share nothing. Three general lemmas keep each kernel check small. The link of a nonempty face is flag when no vertex link contains a triangle (`link_flag_gen`), so fd = 1 needs only the minimal nonface 013 and a triangle check on the facets. Normality is certified by breadth-first search inside each star (`normal_of_bfs`). The diameter bound uses a level function on the facets, 0 at 012 of copy 0 and 29 at 345 of copy 4, that rises by at most 1 along each edge of the dual graph (`level_le_diam`).

In a separate file (not in the package), the same checks reject four planted defects: an added facet 015, which puts the triangle 125 into the link of vertex 0; two triangles meeting only at a vertex, whose star fails the breadth-first search; level 30 on the last facet, whose neighbour has level 28; and the chain with facet 345 of copy 0 removed, where 012 of copy 1 is not reached from 012 of copy 0 in 30 steps.

`NormalHirsch/Audit.lean` checks the new theorems as it checks `not_question93`. Output of a single-file build with the same content as the modules, compiled on the repository's Lean sandbox on GitHub Actions (Lean v4.33.1, December 3, 2026):

```text
NormalHirsch.not_question93 depends on: [propext, Classical.choice, Quot.sound]
NormalHirsch.chain5_spec depends on: [propext, Classical.choice, Quot.sound]
NormalHirsch.exists_two_complex_beyond_105 depends on: [propext, Classical.choice, Quot.sound]
NormalHirsch.beyond105 depends on: [propext, Classical.choice, Quot.sound]
```

## What is not claimed

This answers Question 9.3 as printed, which does not restrict the dimension, with a 2-dimensional example. The sentence after the question discusses 3-dimensional complexes, and the authors may have intended d ≥ 4. For normal 3-dimensional complexes with fd = 1 the question remains open: the paper's bounds there are n − 7 (for n ≥ 14) and 2(n − 4), and nothing here improves them.

The paper also has 2-dimensional (d = 3) examples. Remark 4.3 (page 10) gives a 2-dimensional complex on 7 vertices with fd = 1 and diameter 9, and the authors note that it is not normal. In §8.2 the normal complexes M_{n,d} with fd = 1 are defined for every d ≥ 3, and for d = 3 their diameter is 3 (n = 8) or 4 (n ≥ 9), within the Hirsch bound. The witness itself was on record before the paper. Under A, B, C, D, E, F, G ↦ 0, 2, 1, 5, 3, 4, 6 it is the complex of Figure 4 in Holmes ([arXiv:1611.07354](https://arxiv.org/abs/1611.07354), Proposition A.5), a normal 2-complex on 7 vertices with diameter 5, which Holmes uses to show that 5 is the largest such diameter for 7 vertices. Holmes does not compute flag deficiency. That ∆ has fd = 1, and so answers Question 9.3 as printed, is what this folder adds. An earlier version of this section said we had found no normal 2-dimensional complex beyond the Hirsch bound on record: we had not searched the literature on Stanley–Reisner rings with Serre's condition (S₂), where normal complexes appear as "locally connected" dual graphs.

## Prior work checked (December 2, 2026)

- arXiv lists only v1 of 2611.08071 (November 5, 2026).
- lefttosolve.com's page arxiv-2611.08071 states the paper's Conjecture 7.1 on flag layered families, not Question 9.3.
- The three pull requests for the id on lefttosolve2/open-math-agents, [#47925](https://github.com/lefttosolve2/open-math-agents/pull/47925) (merged), [#112799](https://github.com/lefttosolve2/open-math-agents/pull/112799) (closed) and [#183648](https://github.com/lefttosolve2/open-math-agents/pull/183648) (opened December 2, 2026), concern Conjecture 7.1.
- A web search for the question with "counterexample" found nothing on it. The survey by Francisco Santos ([arXiv:1307.5900](https://arxiv.org/abs/1307.5900)) does not treat this case.
- A search for Hirsch-type diameter bounds on triangulated surfaces with boundary found the pseudomanifold constructions of Francisco Criado and Francisco Santos ([arXiv:1603.06238](https://arxiv.org/abs/1603.06238)). We did not check whether those are normal. It found no normal surface example.

- Found December 3, 2026, while checking the section "Beyond 1.05n": Brent Holmes, *On the diameter of dual graphs of Stanley-Reisner rings and Hirsch type bounds on abstractions of polytopes*, [Electronic Journal of Combinatorics 25(1), P1.60](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v25i1p60), [arXiv:1611.07354](https://arxiv.org/abs/1611.07354). Its Theorem 2.16 makes its "locally connected" dual graphs exactly those of normal complexes. Its Figure 4 is ∆ up to relabeling, and its Theorem 5.3 gives normal 2-complexes with diameter above 1.05n.

## Credit

Question 9.3 and the flag deficiency are due to Bruno Benedetti and Giuliamaria Menara. The witness was found by an automated search. The chain of the section "Beyond 1.05n" was proposed by GPT-6.2 Astra (OpenAI) and checked by recomputation; its Lean proof was written by Claude Opus 5.5 (Anthropic), with the general lemmas drafted with GPT-6.2 Astra.

Found by the arXiv sweep (../arxiv-sweeps/) and checked by hand; not refereed.
