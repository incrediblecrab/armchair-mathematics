# The Hirsch bound for normal complexes with flag deficiency 1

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

## What is not claimed

This answers Question 9.3 as printed, which does not restrict the dimension, with a 2-dimensional example. The sentence after the question discusses 3-dimensional complexes, and the authors may have intended d ≥ 4. For normal 3-dimensional complexes with fd = 1 the question remains open: the paper's bounds there are n − 7 (for n ≥ 14) and 2(n − 4), and nothing here improves them.

The paper also has 2-dimensional (d = 3) examples. Remark 4.3 (page 10) gives a 2-dimensional complex on 7 vertices with fd = 1 and diameter 9, and the authors note that it is not normal. In §8.2 the normal complexes M_{n,d} with fd = 1 are defined for every d ≥ 3, and for d = 3 their diameter is 3 (n = 8) or 4 (n ≥ 9), within the Hirsch bound. We found no normal 2-dimensional complex beyond the Hirsch bound in the paper or in the sources below. Small triangulated surfaces with this property could still be on record somewhere we did not look.

## Prior work checked (December 2, 2026)

- arXiv lists only v1 of 2611.08071 (November 5, 2026).
- lefttosolve.com's page arxiv-2611.08071 states the paper's Conjecture 7.1 on flag layered families, not Question 9.3.
- The three pull requests for the id on lefttosolve2/open-math-agents, [#47925](https://github.com/lefttosolve2/open-math-agents/pull/47925) (merged), [#112799](https://github.com/lefttosolve2/open-math-agents/pull/112799) (closed) and [#183648](https://github.com/lefttosolve2/open-math-agents/pull/183648) (opened December 2, 2026), concern Conjecture 7.1.
- A web search for the question with "counterexample" found nothing on it. The survey by Francisco Santos ([arXiv:1307.5900](https://arxiv.org/abs/1307.5900)) does not treat this case.
- A search for Hirsch-type diameter bounds on triangulated surfaces with boundary found the pseudomanifold constructions of Francisco Criado and Francisco Santos ([arXiv:1603.06238](https://arxiv.org/abs/1603.06238)). We did not check whether those are normal. It found no normal surface example.

## Credit

Question 9.3 and the flag deficiency are due to Bruno Benedetti and Giuliamaria Menara. The witness was found by an automated search.

Found by the arXiv sweep (../arxiv-sweeps/) and checked by hand; not refereed.
