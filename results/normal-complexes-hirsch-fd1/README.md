# Partly known: a normal complex with flag deficiency 1 that violates the Hirsch bound, in dimensions 2 to 6

**Partly known.** The witness below is Figure 4 of Brent Holmes, *On the diameter of dual graphs of Stanley-Reisner rings with Serre (S₂) property and Hirsch type bounds on abstractions of polytopes*, Electronic Journal of Combinatorics 25(1) P1.60 (2018), [arXiv:1611.07354](https://arxiv.org/abs/1611.07354), up to relabelling (A, B, C, D, E, F, G ↦ 0, 2, 1, 5, 3, 4, 6), already published there as a normal complex beyond the Hirsch bound. It is also M₇ of Alper Ferudun, *A Negative Answer to a Question of Santos on the Dual Diameter of Surfaces with Boundary*, Zenodo, October 1, 2026, [doi:10.5281/zenodo.23072343](https://doi.org/10.5281/zenodo.23072343), unrefereed, who identifies it as a triangulated projective plane with two holes, notes that it is normal and not flag, and glues copies of it into the chain of the section "Beyond 1.05n": that chain and its bound are his. Neither Holmes nor Ferudun computes the flag deficiency; what is new here is only that this complex has fd = 1, which answers Benedetti and Menara's Question 9.3 as printed. Given Ferudun's observations it is a short step: every vertex link is a path or a 4-cycle, so every link of a nonempty face is flag. We found Holmes's paper on December 3, 2026, after this folder was merged, while checking an extension, and Ferudun's note later the same day. The 3-dimensional witness of the section "Dimension 3" answers the question in the dimension the paper's next sentence discusses. Normal 3-dimensional complexes beyond the Hirsch bound are old (Klee and Walkup, 1967; Holmes, with larger diameters than ours), so only fd = 1 is new there. Among the 3-dimensional complexes we examined we found no earlier example with fd = 1: by our argument, every 3-dimensional complex in Holmes's families and the Klee–Walkup complex has fd ≥ 2. The question is not posed dimension by dimension; asking it per dimension is our refinement. The section "Dimensions 4 to 6" gives explicit examples in dimensions 4, 5 and 6, built from Δ₃ by a lifting rule that we observed but have not proved to work in every dimension. We do not know the flag deficiency of the older non-Hirsch spheres, all of dimension at least 8, so we do not claim that ours are the first examples with fd = 1 in dimension 4 or more (see that section).

**Witness:** Δ = {012, 123, 034, 025, 145, 345, 036, 136, 056, 156} on 7 vertices: normal, fd(Δ) = 1, and the facets 012 and 345 are at distance at least 5 > 4 = n − d in the dual graph (Lean proves ≥ 5, which is all the refutation needs; the distance is exactly 5 by computation). In dimension 3, Δ₃ = {0127, 0257, 1237, 0258, 1367, 0568, 1368, 0368, 1568, 0348, 1569, 0349, 1459, 3459} on 10 vertices: pure of dimension 3, normal, fd(Δ₃) = 1, and the facets 0127 and 3459 are at distance 7 > 6 = n − d in the dual graph. In dimensions 4, 5 and 6 (d = 5, 6, 7), the complexes of the section "Dimensions 4 to 6" on 13, 16 and 19 vertices, with 18, 22 and 26 facets, are normal with fd = 1, and have two facets at distance 9, 11 and 13 in the dual graph, one more than n − d.

**In plain words:** Glue triangles together along their edges, and count how many edge-crossings it takes to walk from one triangle to another. The diameter is the largest, over all pairs of triangles, of the fewest crossings needed to walk from one to the other. An old guess, the Hirsch bound, says the diameter is at most (number of corners) minus 3. It is false in general, but Karim Adiprasito and Bruno Benedetti proved it for well-connected shapes of a special kind called flag. A recent paper asks whether it still holds for well-connected shapes one step away from flag. We found a well-connected shape of ten triangles on seven corners, one step away from flag, where two triangles are five crossings apart: every walk between them needs at least five crossings, one more than the bound allows. So the answer to the question, as printed, is no. The same happens one dimension up: fourteen tetrahedra on ten corners, glued along triangles, where two tetrahedra are seven crossings apart and the bound allows six. It happens again in dimensions 4, 5 and 6, each time one crossing over the bound.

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
- **diam(∆) = 5 > 4 = n − d.** The facets 012 and 345 are at distance 5 in the dual graph. Lean proves diam(∆) ≥ 5; equality is [computation].

This is consistent with the paper's Main Theorem B, which gives diam(∆) ≤ 2(n − d) = 8 for normal locally flag complexes.

The witness is a triangulated surface with boundary. Every vertex link is a path, except that of vertex 6, which is a 4-cycle. Every edge lies in one or two triangles. There are 18 edges and the Euler characteristic is 7 − 18 + 10 = −1. The six boundary edges form two boundary 3-cycles, 014 and 235; neither is a facet. An odd Euler characteristic with two boundary circles means the surface is non-orientable: a projective plane with two holes. This identification is Ferudun's Theorem 1.1(a) (pages 2 and 3 of his note), where the complex is called M₇.

## How it was checked

`src/final_check.py` uses only the Python standard library.

- **Diameter.** By breadth-first search, and again by Floyd–Warshall.
- **Normality.** By breadth-first search restricted to the facets containing each face, and again by union-find over every vertex subset of size at most 3.
- **Flagness of every link.** By listing minimal nonfaces, and again by comparing each link with the clique complex of its 1-skeleton.
- **Planted defects.** Two triangles sharing one vertex are rejected as not normal. The boundary of a triangle is recognised as not flag, and a strip of triangles has diameter exactly n − d. Adding a facet changes the diameter.

Gate output on GitHub Actions (December 2, 2026): 16 of 16 checks passed.

The gate checks ∆ only. Δ₃ of the section "Dimension 3" and the complexes of the section "Dimensions 4 to 6" are checked in Lean, and were recomputed on the runner.

## Lean

`lean/` is a Lake project on the repository's pin (Lean v4.36.0, Mathlib fc4f59e577fe). `NormalHirsch/Question93.lean` builds the paper's definitions from scratch, since Mathlib has no abstract simplicial complexes. A complex is a nonempty family of subsets of `Fin N` closed under subsets, and n is the size of its vertex set, the union of its faces. Facets are the maximal faces, and the dual graph is a Mathlib `SimpleGraph` on the facets, with two facets adjacent when they share exactly d − 1 vertices. diam is Mathlib's `SimpleGraph.diam` of that graph. Normal means that for every face σ, including the empty one, the subgraph induced on the facets containing σ is `Connected`. The link is {τ : τ ∩ σ = ∅, τ ∪ σ ∈ Δ}. A minimal nonface is taken inside the complex's own vertex set, as on page 7, and flag means every minimal nonface has two elements. fd is 1 + max{|σ| : σ ∈ Δ, lk(σ) not flag} with max ∅ = −1. `Question93` says that every such complex with 2 ≤ d, pure with facets of size d, normal and with fd = 1 has diam ≤ n − d. The hypothesis 2 ≤ d is not in the question; it only weakens the claim.

The theorem is `NormalHirsch.not_question93 : ¬ Question93`. Purity, the vertex count, fd = 1 and the facet list are checked by `decide +kernel`. Normality is certified by a breadth-first search inside the facets containing each face, which is proved to give reachability in the induced subgraph. The diameter bound uses a level function on the facets, with 012 at level 0 and 345 at level 5, that changes by at most 1 along every edge. So every walk from 012 to 345 has length at least 5, and diam ≥ 5 > 4 = n − d.

As checks of the definitions in the same file (not in the package), fd = 1 for the paper's own non-normal complex of Remark 4.3, which agrees with the paper, ∆ itself is not flag, a full triangle has fd = 0 and its boundary has fd = 1. Two planted false claims, fd(∆) = 0 and a level function that never increases along an edge, are rejected.

`NormalHirsch/Audit.lean` fails the build if the theorem depends on `sorryAx` or on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. Output of the audit in the repository's Lean build on main (`lean.yml`, GitHub Actions run 46967257348, December 2, 2026):

```
NormalHirsch.not_question93 depends on: [propext, Classical.choice, Quot.sound]
```

## Dimension 3

**Witness:** Δ₃, the pure 3-dimensional complex (d = 4) on n = 10 vertices with the 14 facets

A = 0127, B = 0257, C = 1237, D = 0258, E = 1367, F = 0568, G = 1368, H = 0368, I = 1568, J = 0348, K = 1569, L = 0349, M = 1459, N = 3459.

It is normal, has fd(Δ₃) = 1, and the facets A = 0127 and N = 3459 are at distance 7 > 6 = n − d in the dual graph.

The sentence after Question 9.3 (page 21) is about this dimension: "the maximum of diam(∆) over normal 3-dimensional complexes with fd = 1 on n vertices lies between n − 7 (for n ≥ 14) and 2(n − 4)." The 2-dimensional witness ∆ does not lift to it by the standard operations. A cone, suspension or join of ∆ with anything nonempty has a nonempty face (the apex, or a facet of the other factor) whose link is ∆ itself, which is not flag, so its fd is at least 2. The same holds for the one-point suspension (wedge) of ∆ at a vertex v, with new vertices a and b in place of v: the link of a is a copy of ∆, with b in the role of v. This is our argument, not a cited lemma. Δ₃ answers Question 9.3 negatively for 3-dimensional complexes.

Δ₃ is nonetheless built over ∆: every facet of Δ₃ is a facet of ∆ together with one of the vertices 7, 8 and 9, so Δ₃ is a subcomplex of the join ∆ ∗ {7, 8, 9}. Deleting 7, 8 and 9 from the 14 facets leaves exactly the ten facets of ∆, which is Holmes's Figure 4 up to relabelling. Vertex 7 extends 012, 025, 123 and 136; vertex 8 extends 025, 034, 036, 056, 136 and 156; vertex 9 extends 034, 145, 156 and 345. We found no such lift in Holmes's paper or in the survey by Francisco Santos.

**Certificate.**

- **Pure.** The facets are 14 distinct 4-sets, and all ten vertices occur. Its face counts by size 0 to 4 are (1, 10, 37, 40, 14) (computed on the runner, not in Lean).
- **Dual graph.** Two facets are adjacent when they share three vertices. The adjacent pairs are the 14-cycle A–B–D–F–H–J–L–N–M–K–I–G–E–C–A and the two chords F–I and G–H. The breadth-first layers from A are A | B C | D E | F G | H I | J K | L M | N, so dist(A, N) = 7. Every two facets lie on the 14-cycle, so no distance exceeds 7, and diam(Δ₃) = 7 exactly. Lean proves dist(A, N) = 7 and diam ≥ 7; the upper bound diam ≤ 7 is the cycle argument and is not in Lean.
- **Normal.** For each of the 102 faces, the empty one included, the facets containing it induce a connected subgraph of the dual graph.
- **fd(Δ₃) = 1.** The set 013 lies in no facet, while 01 ⊂ A, 03 ⊂ H and 13 ⊂ C, so 013 is a minimal nonface and Δ₃ is not flag. The link of every nonempty face is flag. In a 3-dimensional complex, a minimal nonface with at least three elements in the link of a nonempty face can only be a triangle in the link of an edge, an empty triangle in the link of a vertex, or the boundary of a tetrahedron in the link of a vertex, and Δ₃ has none of the three.

This is consistent with Main Theorem B, which gives diam ≤ 2(n − d) = 12 for normal locally flag complexes.

**Lean.** `NormalHirsch/Dim3.lean` uses the definitions of `NormalHirsch/Question93.lean` unchanged: they are stated for every N and d, so nothing had to be generalized. `Question93Dim3` is `Question93` with d fixed to 4: every complex on `Fin N` that is pure with facets of size 4, normal and with fd = 1 has diam ≤ n − 4. `NormalHirsch.question93Dim3_of_question93` checks that `Question93` contains it. The theorem is `NormalHirsch.not_question93_dim3 : ¬ Question93Dim3`, and `NormalHirsch.witness3_spec` collects the properties of Δ₃: a complex, pure with d = 4, normal, fd = 1, 10 vertices, dist(0127, 3459) = 7 and diam ≥ 7.

- **fd = 1.** `link_flag_dim3` proves that, in the complex generated by a family of facets, the link of every nonempty face is flag when three finite conditions hold: no edge link contains a triangle (`EdgeLinkTriFree`), every triangle in the 1-skeleton of a vertex link is a face of it (`VertexLinkTriFilled`), and no vertex link contains the boundary of a tetrahedron (`VertexLinkTetFree`). Each condition is checked on the 14 facets by `decide +kernel`. The minimal nonface 013 makes Δ₃ not flag.
- **Normality.** A breadth-first search inside the facets containing each of the 102 faces (`normal_of_bfs`, `w3_bfs`).
- **Distance.** The lower bound uses the layers above as a level function that rises by at most 1 along each edge of the dual graph (`level_le_dist`). The upper bound is the walk A, B, D, F, H, J, L, N.

In a separate file (not in the package), the three link conditions reject three small planted complexes, each with one of the excluded configurations, and reject Δ₃ with the facet 0135 added (the link of vertex 0 then has the empty triangle 125). A level 8 on N is rejected, and so is the claim that breadth-first search reaches every facet after J and K are removed, which cuts L, M and N off.

`NormalHirsch/Audit.lean` checks the new theorems as it checks the others. Output of a single-file build with the same content as the four modules, compiled on the repository's Lean sandbox on GitHub Actions (Lean and Mathlib v4.36.0, run 47179748478, December 3, 2026); the planted defects passed in run 47179795312:

```text
NormalHirsch.not_question93 depends on: [propext, Classical.choice, Quot.sound]
NormalHirsch.chain5_spec depends on: [propext, Classical.choice, Quot.sound]
NormalHirsch.exists_two_complex_beyond_105 depends on: [propext, Classical.choice, Quot.sound]
NormalHirsch.beyond105 depends on: [propext, Classical.choice, Quot.sound]
NormalHirsch.witness3_spec depends on: [propext, Classical.choice, Quot.sound]
NormalHirsch.question93Dim3_of_question93 depends on: [propext, Classical.choice, Quot.sound]
NormalHirsch.not_question93_dim3 depends on: [propext, Classical.choice, Quot.sound]
```

**Prior work: normal 3-dimensional complexes beyond the Hirsch bound are old.** Only fd = 1 is new in Δ₃.

- **Klee and Walkup (1967).** Their unbounded 4-polyhedron with 8 facets has diameter 5 (Theorem 4.6 of the survey by Francisco Santos, [arXiv:1307.5900](https://arxiv.org/abs/1307.5900)v1, page 20, where the theorem as printed says "5 facets"; the paragraph after it, and Ferudun's note on page 1, say 8). Santos adds there that Altshuler, Bokowski and Steinberg showed it "is unique among simple polyhedra with that dimension and number of facets: every 4-polyhedron with 8 facets not combinatorially equivalent to it satisfies the Hirsch bound." Edward Kim and Francisco Santos ([arXiv:0912.4235](https://arxiv.org/abs/0912.4235), §3.3 and Figure 9) give it as a simplicial complex: the 15 tetrahedra abcd, acde, adeh, cdeh, bceh, begh, efgh, afgh, adfg, cdfg, bcfg, bcdf, adgh, cdgh, bcgh on the 8 vertices a, …, h, a 3-ball and so normal. In our hand check from that list, abcd and efgh are at distance 5 > 4 = n − d in the dual graph, and its fd is at least 2: in the link of a, the edges df (from adfg), fh (from afgh) and dh (from adeh) are present, but adfh is not a face, so dfh is a missing triangle in a vertex link.
- **Holmes (2018).** Holmes ([arXiv:1611.07354](https://arxiv.org/abs/1611.07354)v3, published in the Electronic Journal of Combinatorics in 2018) determines the largest diameter µ(4, n) of a normal 3-dimensional complex on n vertices for small n: µ(4, 8) = 6, µ(4, 9) = 7 and µ(4, n) ≥ n − 2 for n ≥ 10 (Table 1, Propositions A.11 to A.13). At n = 10 his bound gives a normal 3-dimensional complex of diameter at least 8, more than the 7 of Δ₃. His Theorem 5.1 reaches diameter (3/2)(n − d).

**Every 3-dimensional complex in Holmes's families has fd ≥ 2 (our argument).** Holmes does not compute flag deficiency.

- **Figure 8 (page 15).** HAB, HAF and HBF are faces, lying in the facets ABGH, ACFH and BEFH. The only facet containing A, B and F is ABEF, so ABFH is not a face. Hence ABF is a missing triangle in the link of the vertex H, and fd ≥ 2.
- **Appending facets.** Proposition A.12 adds the facet EFGI, Proposition A.13 adds EFGx₁, FGx₁x₂, … for every j, and Corollary 5.2 appends up to three facets. Each appended facet brings one new vertex.
- **Gluing.** Theorem 5.1, for every k, glues copies of Figure 8 along one facet (EFGH of one copy to ABCD of the next), and all other vertices of each new copy are new.
- **Why the missing triangle survives.** In every case, each new face contains a new vertex or lies inside the shared facet. So the first copy of Figure 8 stays an induced subcomplex: HAB, HAF and HBF remain faces and ABFH is never added. Every member therefore has fd ≥ 2, for all j and k.
- **Holmes's thesis.** His thesis (*Serre's Condition and Depth of Stanley-Reisner Rings*, University of Kansas, 2018) repeats the same 3-dimensional constructions in Chapter 3. His higher-dimensional examples are cones, adding the same new vertices to every facet, which raises fd further.

Separately, we rebuilt Figure 8, Proposition A.12, Proposition A.13 for j = 1 to 4 and Theorem 5.1 for k = 2 and 3 on the runner (December 3, 2026). All are normal and have fd exactly 2. These recomputations are not Lean proofs; the argument above covers the whole families.

**Flag deficiency, and banner complexes.** Flag deficiency is Benedetti and Menara's own definition (pages 2–3). Adiprasito and Benedetti's paper ([arXiv:1303.3598](https://arxiv.org/abs/1303.3598)) has neither the term nor "locally flag", so no earlier paper can use the name, and we searched for older notions instead.

- **The banner route.** Benedetti and Menara note (page 3) that fd ≤ β − 2, where β is the banner number of Steven Klee and Isabella Novik ([arXiv:1210.1297](https://arxiv.org/abs/1210.1297)). So a normal complex with β = 3 beyond the Hirsch bound would already have fd ≤ 1.
- **What the banner literature has.** Labbé, Manneville and Santos ([arXiv:1510.07678](https://arxiv.org/abs/1510.07678), Theorem 3.9, credited to Novik) bound monotone conservative paths in normal k-banner complexes by 2^(k−2) · n, which is 2n for k = 3. They give no banner complex beyond the Hirsch bound. Klee and Novik do not discuss diameters.
- **Citers.** Among Klee and Novik's citers on Semantic Scholar and OpenAlex, the full texts we grepped (a paper on independence numbers of spheres, one on determinantal facet ideals, and Benedetti and Menara themselves) have none. A survey of higher-order networks was checked by keyword counts only.

## Dimensions 4 to 6

**Witnesses.** Vertices are 0 to 9 and a = 10, b = 11, c = 12, d = 13, e = 14, f = 15, g = 16, h = 17, i = 18. Bars separate the breadth-first layers from the first facet.

- **Dimension 4 (d = 5), n = 13, 18 facets:** 0127a | 0257a 1237a | 0258a 1367a | 0258b 1367b | 0568b 1368b | 0368b 1568b | 0348b 1569b | 0348c 1569c | 0349c 1459c | 3459c. The facets 0127a and 3459c are at distance 9 > 8 = n − d.
- **Dimension 5 (d = 6), n = 16, 22 facets:** 0127ad | 0257ad 1237ad | 0258ad 1367ad | 0258ae 1367bd | 0258be 1367be | 0568be 1368be | 0368be 1568be | 0368bf 1569be | 0348bf 1569ce | 0348cf 1459ce | 0349cf 1459cf | 3459cf. The facets 0127ad and 3459cf are at distance 11 > 10 = n − d.
- **Dimension 6 (d = 7), n = 19, 26 facets:** 0127adg | 0257adg 1237adg | 0258adg 1367adg | 0258aeg 1367bdg | 0258aeh 1367bdh | 0258beh 1367beh | 0568beh 1368beh | 0368beh 1568beh | 0368bfh 1569beh | 0348bfh 1569ceh | 0348bfi 1569cei | 0348cfi 1459cei | 0349cfi 1459cfi | 3459cfi. The facets 0127adg and 3459cfi are at distance 13 > 12 = n − d.

Each is pure, normal (the empty face included), has fd = 1, and violates the Hirsch bound by exactly 1. These are negative answers to Question 9.3 in dimensions 4, 5 and 6. Question 9.3 does not restrict the dimension, and the 2-dimensional witness already answers it as printed; answering it dimension by dimension is our refinement, not a question the paper poses. Main Theorem B gives diam ≤ 2(n − d), that is 16, 20 and 24, so there is no conflict with the paper.

**Where they come from.** The dimension-4 witness was found by GPT-6.2 Astra (OpenAI) in run f017-r1 of our sweep of cited open conjectures, as an answer to Question 9.3 in dimension 4. Hand check E14 of the sweep recomputed it, found the lifting rule below, and found the dimension-5 witness by searching over cuts. It also found nine dimension-6 witnesses on 19 vertices but listed none of their facets. We regenerated the one with cuts (3, 8)/(3, 8) and recomputed all three witnesses with fresh code.

**The lifting rule.** Each witness comes from the one a dimension lower by the same rule. Take the breadth-first layers L₀, …, L_D from a start facet of a witness. A facet is on the 1-side if it contains vertex 1 but not 0, and on the 0-side otherwise. Choose two cut layers i ≤ j for the 0-side and two, i′ ≤ j′, for the 1-side. Then replace each facet F by up to three facets, using three new vertices x, y, z:

- F ∪ {x} if F's layer is at most its side's first cut;
- F ∪ {y} if the layer lies between its side's two cuts, inclusive;
- F ∪ {z} if the layer is at least its side's second cut.

A facet in a cut layer gets two of these. The lift has one more dimension, three more vertices and four more facets, and in every case so far the diameter grew by 2. Hence the excess over n − d stays exactly 1.

- The 2-dimensional witness ∆, from 012, lifts to Δ₃ with cuts (1, 4) on the 0-side and (2, 3) on the 1-side (new vertices 7, 8, 9).
- Δ₃, from 0127, lifts to the dimension-4 witness with cuts (2, 5) on both sides (new vertices a, b, c).
- That witness, from 0127a, lifts to the dimension-5 witness with cuts (2, 5) on the 0-side and (3, 8) on the 1-side (new vertices d, e, f).
- That one, from 0127ad, lifts to the dimension-6 witness with cuts (3, 8) on both sides (new vertices g, h, i).

Most cuts fail. E14 found that from the dimension-4 witness, all 45 choices with equal cuts on both sides give a complex that is not normal or has fd ≥ 2; 16 of the 45² side-dependent choices work. For dimension 6, a search over 900 choices, cut off by its time budget, found 9 that work. The successful cuts so far satisfy i + i′ = d₀ and j + j′ = 3d₀ − 2, where d₀ is the facet size of the complex being lifted. This rule is a pattern we observed, not a theorem. We have not proved that some choice of cuts works in every dimension, so the answer is established in dimensions 2 to 6 only.

**Certificate** (recomputed on the runner, December 4, 2026, with code written independently of the run's; not in Lean where so marked).

- **Pure.** The facets are distinct and pairwise incomparable, and every vertex occurs. The face counts by size are:
  - (1, 13, 63, 101, 70, 18) for dimension 4;
  - (1, 16, 96, 204, 211, 108, 22) for dimension 5;
  - (1, 19, 136, 360, 495, 379, 154, 26) for dimension 6.

  These counts are computation only, not Lean.
- **Normal.** For every face, the empty one included, the facets containing it induce a connected subgraph of the dual graph.
- **fd = 1.** As in Δ₃, 013 is a minimal nonface: 01, 03 and 13 are edges, but 013 lies in no facet. So the complex is not flag. A brute-force search for minimal nonfaces with three or more elements finds none in the link of any nonempty face.
- **Diameter.** All-pairs breadth-first search gives diameters exactly 9, 11 and 13, attained between the first and last facets listed (computation). Lean proves the lower bounds.

**Lean.** `NormalHirsch/HighDim.lean` defines `Question93At d`, which is `Question93` with the facet size fixed to d. `Question93Dim3` is `Question93At 4` by definition, and `NormalHirsch.question93At_of_question93` checks that `Question93` contains each `Question93At d` with d ≥ 2. The definitions of `NormalHirsch/Question93.lean` are used unchanged.

`NormalHirsch.not_question93At_of_checks` refutes `Question93At d` from finite checks on a list of facets, each run by `decide +kernel`:

- **Purity, vertices, 013.** The facets form an antichain of d-sets covering `Fin N`, and 013 is a minimal nonface.
- **fd = 1 (`link_flag_of_triples`).** This is a flagness check that works in every dimension, replacing the dimension-specific `link_flag_dim3`. It runs over all triples of facets F, G, H whose common part S = F ∩ G ∩ H is nonempty. For every a ∈ (F ∩ G) \ H, b ∈ (F ∩ H) \ G and c ∈ (G ∩ H) \ F, some facet must contain S ∪ {a, b, c}.
  - *Why it suffices.* Suppose M is a minimal nonface of the link of a nonempty face σ, and take three of its elements a, b, c. Facets F, G, H contain σ together with M \ {c}, M \ {b} and M \ {a}. Then c ∉ F, b ∉ G and a ∉ H, or M would be a face of the link. The facet the check provides contains M ∪ σ, which is a contradiction.
  - *Exactness.* The check is also necessary: if it fails, {a, b, c} is a minimal nonface of the link of S. This direction is not used.
  - *Cost.* The condition is symmetric in F, G, H and holds trivially when two of them are equal, so only triples at increasing positions in the list are checked (`triples_of_sorted`): 816, 1,540 and 2,600 of them. In dimension 6 they are split over three declarations. A first version checked all 26³ ordered triples in dimension 6 and did not finish within the sandbox's 30-minute limit.
- **Normal (`normal_of_walks`).** For every ordered pair of facets F_i, F_j, a walk from F_i to F_j through facets that all contain F_i ∩ F_j. For a face σ, every facet containing σ is then joined, inside the facets containing σ, to one fixed facet containing σ.
  - The walks are data: shortest ones, found by breadth-first search on the runner and written into the file. Lean checks every step: adjacency, containment and the endpoint.
  - A first version ran a breadth-first search inside the star of every face of every facet. The kernel reported "deep recursion" in dimensions 4 and 5. In dimension 6 the run, which also used the first version of the triple check, was killed after five minutes.
- **Distance (`level_le_dist`, from `Dim3.lean`).** The breadth-first layers above serve as a level function that rises by at most 1 along each edge of the dual graph. The first and last facets are at levels 0 and 9, 11 or 13, which exceeds n − d.

The theorems are `NormalHirsch.not_question93_dim4 : ¬ Question93At 5`, `NormalHirsch.not_question93_dim5 : ¬ Question93At 6` and `NormalHirsch.not_question93_dim6 : ¬ Question93At 7`. `NormalHirsch.witness4_spec`, `witness5_spec` and `witness6_spec` collect the properties of each witness: a complex, pure, normal, fd = 1, the vertex count, and the lower bounds on the distance and the diameter.

In a separate file (not in the package), the following planted defects were each rejected:

- the triple check on the cone over ∆ (fd = 2);
- the walk check on the dimension-4 witness with the facet 0568b removed (by computation on the runner it is not normal: for 68 ordered pairs of facets no walk stays inside the facets containing their intersection, and the walks offered for those pairs were shortest walks in the whole dual graph);
- three corrupted walks: one leaving the star, one non-adjacent jump, one wrong endpoint;
- a level table with 3459c raised to 10;
- the gap claim with n = 14;
- a `sorry`, caught by the axiom audit.

`NormalHirsch/Audit.lean` checks the new theorems as it checks the others. Output of a single-file build with the same content as the eight modules, compiled on the repository's Lean sandbox on GitHub Actions (Lean and Mathlib v4.36.0, run 47299343227, December 4, 2026); the planted defects were rejected in run 47299366869:

```text
NormalHirsch.not_question93 depends on: [propext, Classical.choice, Quot.sound]
NormalHirsch.chain5_spec depends on: [propext, Classical.choice, Quot.sound]
NormalHirsch.exists_two_complex_beyond_105 depends on: [propext, Classical.choice, Quot.sound]
NormalHirsch.beyond105 depends on: [propext, Classical.choice, Quot.sound]
NormalHirsch.witness3_spec depends on: [propext, Classical.choice, Quot.sound]
NormalHirsch.question93Dim3_of_question93 depends on: [propext, Classical.choice, Quot.sound]
NormalHirsch.not_question93_dim3 depends on: [propext, Classical.choice, Quot.sound]
NormalHirsch.question93At_of_question93 depends on: [propext, Classical.choice, Quot.sound]
NormalHirsch.witness4_spec depends on: [propext, Classical.choice, Quot.sound]
NormalHirsch.not_question93_dim4 depends on: [propext, Classical.choice, Quot.sound]
NormalHirsch.witness5_spec depends on: [propext, Classical.choice, Quot.sound]
NormalHirsch.not_question93_dim5 depends on: [propext, Classical.choice, Quot.sound]
NormalHirsch.witness6_spec depends on: [propext, Classical.choice, Quot.sound]
NormalHirsch.not_question93_dim6 depends on: [propext, Classical.choice, Quot.sound]
```


**Prior work** (from hand check E14 and a review, December 4, 2026). Every earlier normal complex beyond the Hirsch bound in dimensions 4 to 6 that we found is a cone or a one-point suspension, and so has fd ≥ 2; one machine search may hold others, of unknown dimension.

- **Holmes's cones.** Holmes's higher-dimensional examples are cones over his 3-dimensional ones. Corollary 3.4 of [arXiv:1611.07354](https://arxiv.org/abs/1611.07354) (page 6) is µ(d, d + 4) = 6, and its proof of the lower bound reads: "we may take the graph in Figure 8 (see Appendix A) and add the same d − 4 variables to each vertex to show µ(d, d + 4) ≥ 6". For d = 5, 6, 7 that gives complexes of dimensions 4, 5 and 6 on d + 4 vertices with diameter 6, two more than n − d. Remark 5.6 (page 10) does the same to the complexes of Theorem 5.1: "Add the new variables x_(n+1), ..., x_(n+(d−4)) to each vertex of this graph". A cone has a nonempty face, the set of added vertices, whose link is the whole base complex, and these bases have fd ≥ 2 (section "Dimension 3"), so every such cone has fd ≥ 2. His 3-dimensional examples already have fd = 2.
- **Klee–Walkup wedges.** The d-step lemma of Klee and Walkup (Lemma 4.7 of the survey by Francisco Santos, [arXiv:1307.5900](https://arxiv.org/abs/1307.5900), page 20) wedges a polyhedron on a facet: "we obtain another polyhedron P′ of dimension d + 1, with n + 1 facets and with diameter (at least) δ". So n − d is unchanged and a non-Hirsch example stays non-Hirsch one dimension up. For simplicial complexes the wedge is the one-point suspension (Edward Kim and Francisco Santos, [arXiv:0912.4235](https://arxiv.org/abs/0912.4235), §3.1, pages 6–7), S_w(L) = (ast_L(w) ∗ w₁) ∪ (ast_L(w) ∗ w₂) ∪ (lk_L(w) ∗ w₁w₂). By our argument from that formula (as in the section "Dimension 3"), the link of w₁ is ast_L(w) ∪ (lk_L(w) ∗ w₂), a copy of L with w₂ in place of w. A normal complex beyond the Hirsch bound is not flag (Adiprasito and Benedetti), so when L is one, the vertex w₁ has a non-flag link and S_w(L) has fd ≥ 2, and by induction so does every iterated one-point suspension of L.
- **A machine search for non-Hirsch ideals.** Giorgi Butbaia, Paul Orland, Coco Huang, Davide Passaro, Lucas Fagan, Michele Tarquini, Hailong Dao, David Eisenbud, Ali Shehper and Sergei Gukov, *Hierarchical Reinforcement Learning for Sparse-Reward Search in Commutative Algebra* ([arXiv:2606.22922](https://arxiv.org/abs/2606.22922), June 22, 2026), search by reinforcement learning for "non-Hirsch ideals": linearly presented square-free monomial ideals generated in degree d whose graph G_I, with an edge between generators that differ in one variable, has diameter greater than d. Its Appendix A (page 11) starts from Kalai's graphs whose vertices are labelled by k-subsets of an n-element set, any two joined by a path of vertices whose labels contain the intersection of theirs, relabels them by complements, and cites Dao and Eisenbud (Proposition A.2) for the equivalence with linear presentation. Read back through the complements (our reading: Kalai's path condition is normality, Holmes's "locally connected"; the paper itself does not use the words normal, simplicial complex or flag), a non-Hirsch ideal of degree d in n variables is a normal complex on at most n vertices (a variable dividing every generator is not a vertex) whose facets have n − d vertices, with dual-graph diameter above d = n − (n − d), beyond the Hirsch bound. So the degree d is not our d, and its dimension is n − d − 1. The ideals it prints have degree 7 in the 10 variables a to j (Figure 9, the examples of Appendix B, and the input of Figure 15 in Appendix E), so their complexes are 2-dimensional. Appendix E (pages 20–21) multiplies every generator by a new variable and adds one generator found by brute force; in complex terms that adds one vertex and one facet (in Figure 15 the new facet is the complement of abdfghij, the triangle c, e, x₁₁) and keeps the dimension. Table 1 reports runs in degrees 4 to 7, but we did not find the number of variables used in degrees 4 to 6, so we do not know the dimensions of the complexes those runs found. The paper computes no flag deficiency.
- **Non-Hirsch spheres.** Spheres are normal complexes, and the non-Hirsch spheres on record all have dimension at least 8: Mani and Walkup's 11-sphere on 24 vertices (1980; Kim and Santos, arXiv:0912.4235, Theorem 3.18), the boundaries of the polars of Santos's non-Hirsch polytope and of Matschke, Santos and Weibel's (polytopes of dimensions 43 and 20, Santos's survey, page 21), and the 8-spheres on 18 vertices of Francisco Criado and Francisco Santos ([arXiv:1807.03030](https://arxiv.org/abs/1807.03030)), with their suspensions in every higher dimension. Their flag deficiency is not on record, and we did not determine it. So nothing here claims that ours are the first normal complexes with fd = 1 beyond the Hirsch bound in dimension 4 or more; they are explicit examples in dimensions 4, 5 and 6.
- Benedetti and Menara's own family M_{n,d} with fd = 1 stays within the Hirsch bound (§8.2).
- The survey by Francisco Santos does not treat flag deficiency.
- Searches found nothing on Question 9.3, or on lifting non-Hirsch normal complexes while keeping links flag. We searched Zenodo ("flag deficiency" has no records; the Benedetti–Menara hits concern Conjecture 7.1), arXiv, GitHub issues, and the repositories of AI-found results, which have only Conjecture 7.1 and Question 9.1 entries.

## Beyond 1.05n

**Witness:** five copies of ∆ in a chain, boundary edge 35 of each copy glued to boundary edge 01 of the next. It is a pure normal 2-complex on n = 27 vertices with fd = 1, and diam ≥ 29 > 28.35 = 1.05n.

**The chain and its bound are Alper Ferudun's.** His note *A Negative Answer to a Question of Santos on the Dual Diameter of Surfaces with Boundary* (Zenodo, October 1, 2026, [doi:10.5281/zenodo.23072343](https://doi.org/10.5281/zenodo.23072343), version 1.0, unrefereed) answers a question Francisco Santos posed at the 2012 Oberwolfach problem session: whether every triangulated surface with boundary on n vertices has dual diameter at most n − 3. Its Theorem 1.1(a) (page 2) is ∆: the vertex map 0, 1, 2, 3, 4, 5, 6 ↦ 0, 2, 1, 3, 5, 6, 4 takes his M₇ = {012, 014, 035, 036, 045, 123, 235, 245, 246, 346} onto the ten facets of ∆, his boundary circles 026 and 134 onto 014 and 235, and his pair 012, 346 at distance 5 onto our 012, 345 (checked triangle by triangle, by hand). His proof of Theorem 1.1(b) (page 4) glues k copies of M₇, the edge 34 of each copy's triangle 346 to the edge 02 of the next copy's triangle 012, which under that map is our edge 35 to edge 01. This gives two triangles at distance 6k − 1 on 5k + 2 vertices, and with up to four pendant triangles f̄(2, n) ≥ n − 3 + ⌊(n − 2)/5⌋ for every n ≥ 3, so lim inf f̄(2, n)/n ≥ 6/5 (Theorem 1.1(d)). He does not say which end of one glued edge goes to which end of the other; his Lemma 4.1 gives the same distances either way, so ours is the same construction. His programs found the chains' diameter to be exactly n − 3 + ⌊(n − 2)/5⌋ for n ≤ 60 (page 7). He notes that surfaces are normal complexes (page 2) and that M₇ is not flag. He does not mention flag deficiency, locally flag complexes, Benedetti and Menara, or their 1.05n sentence, which came later. Our Lean proof for five copies is an independent machine check of his bound at n = 27, together with fd = 1.

Page 2 of Benedetti and Menara's paper: "However, all known counterexamples to such a linear bound exceed it only by a small constant factor: to our knowledge, no pure normal complex is known whose dual graph has diameter larger than 1.05n, and whether such complexes exist is still open [San13, §5]." The sentence restricts neither the dimension nor the class (polytopes, manifolds). [San13] is the survey by Francisco Santos, [arXiv:1307.5900](https://arxiv.org/abs/1307.5900). Its §5 (page 32) sets a harder target: "Even the construction of polytopes (or pure, normal simplicial complexes, for that matter) with diameter exceeding 2n seems an extremely ambitious goal at this point." The 1.05 matches its introduction (page 2), where the known counterexamples violate the Hirsch bound "by a constant and small factor (25% in the case of unbounded polyhedra, 5% for bounded polytopes)", a factor over n − d rather than over n.

**The chain.** Copy 0 is ∆ on the vertices 0 to 6. For i = 1 to 4, vertex 0 of copy i is vertex 3 of copy i − 1, vertex 1 of copy i is vertex 5 of copy i − 1, and vertices 2 to 6 of copy i are new, numbered 5i + 2 to 5i + 6. Consecutive copies share only the glued edge, so n = 5 · 5 + 2 = 27, with 50 facets. The glued edge lies in exactly two facets, 345 of copy i − 1 and 012 of copy i, and these are the only adjacent facets from different copies. A walk from 012 of copy 0 to 345 of copy 4 crosses each copy in at least 5 steps and each gluing in 1 step, so it has length at least 5 · 5 + 4 = 29. Each vertex link is a path or a 4-cycle, so every link of a nonempty face is flag. The minimal nonface 013 of copy 0 makes the chain not flag, so fd = 1.

**Already known, before the paper.** Brent Holmes, *On the diameter of dual graphs of Stanley-Reisner rings and Hirsch type bounds on abstractions of polytopes*, [Electronic Journal of Combinatorics 25(1), P1.60](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v25i1p60), [arXiv:1611.07354](https://arxiv.org/abs/1611.07354), answers the existence question. Its complexes satisfy Serre's condition (S₂). Its Theorem 2.16 shows that, for a pure complex, this is the same as "locally connected" (Definition 2.11: any two facets are joined by a path of facets each containing their intersection), which is normality. Its Theorem 5.3, µ(3, 8k + 2) ≥ 10k − 1, glues copies of its Figure 7 along a facet and exceeds 1.05n from k = 2 (n = 18, diameter 19); the ratio tends to 5/4. Its Theorem 5.1, µ(4, 4k + 4) ≥ 6k, gives 3-dimensional complexes with ratio tending to 3/2 (rebuilt for k = 2 and 3 only, in the section "Dimension 3", where they have fd = 2). We rebuilt the Theorem 5.3 complexes for k = 2, 3, 4 from Figure 7 (gluing A, B, C of each copy to I, J, K of the previous one) and recomputed them on the runner (December 3, 2026), together with the chain for t = 1 to 10: pure, normal, n = 18, 26 and 34, diameter exactly 19, 29 and 39, and fd = 2. So the chain is a weaker instance of Holmes's gluing idea, and the chain itself is Ferudun's (above). What this folder adds is fd = 1, which the Theorem 5.3 complexes we rebuilt do not have, the comparison with the 1.05n sentence, and a Lean proof.

With t copies the chain has n = 5t + 2 and diameter exactly 6t − 1 (computed on the runner for t = 1 to 10, proved in Lean only for t = 5), so diam/n tends to 6/5, matching the lower bound lim inf f̄(2, n)/n ≥ 6/5 of Ferudun's Theorem 1.1(d). Nothing here approaches Santos's 2n, and in dimension 2 nothing can: page 2 of Benedetti and Menara's paper improves the Larman–Barnette bound for normal complexes to 2^(d−2)(n − d), which is 2(n − 3) for d = 3. Nothing here concerns polytopes.

**A later preprint on polytopes.** OpenAI, *Superpolynomial graph diameter of simple polytopes*, November 24, 2026, a preprint posted [on GitHub](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Superpolynomial-graph-diameter-of-simple-polytopes-November-24-2026/paper.pdf) after Benedetti and Menara's paper, states in its abstract: "We disprove the polynomial Hirsch conjecture. For every sufficiently large n, we construct a bounded simple rational polytope with exactly n facets whose graph diameter grows faster than every fixed power of n." On page 2 it adds: "By polarity, the examples also give rational simplicial polytopes whose facets have superpolynomial diameter under adjacency across ridges". We have not checked its proofs. If they are correct, the boundaries of those simplicial polytopes are simplicial spheres on n vertices, and "All simplicial spheres and balls and, in fact, all simplicial manifolds, with or without boundary, are normal complexes" (Santos's survey, page 10), so for large n they are pure normal complexes with diameter far beyond 1.05n and beyond Santos's 2n. They do not bear on Question 9.3 (our argument): Benedetti and Menara's Main Theorem B (page 3) gives diam(∆) ≤ 2(n − d) for normal locally flag complexes, so every member whose diameter exceeds 2(n − d) has fd ≥ 2. The preprint was not on arXiv by a title search on December 3, 2026.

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

This answers Question 9.3 as printed, which does not restrict the dimension, with a 2-dimensional example, and in dimension 3, the dimension the sentence after the question discusses, with Δ₃, and in dimensions 4, 5 and 6 with the complexes of the section "Dimensions 4 to 6". Asking the question dimension by dimension is our refinement; the paper does not pose it per dimension. Dimensions 7 and higher are not addressed: the lifting rule behind those complexes is an observed pattern, checked by computation through dimension 6 only, not a proved family. We do not claim that the complexes in dimensions 4 to 6 are the first with fd = 1 beyond the Hirsch bound in those dimensions or above: the flag deficiency of the known non-Hirsch spheres, all of dimension at least 8, is not on record and was not determined here, and the dimensions of the complexes found by the degree 4 to 6 runs of arXiv:2606.22922 are not known to us (section "Dimensions 4 to 6"). Each of them exceeds the Hirsch bound by exactly 1 (by all-pairs breadth-first search on the runner; Lean proves only the lower bound). Δ₃ exceeds the Hirsch bound by 1, at n = 10 only. It says nothing about the paper's lower bound n − 7 for n ≥ 14 or its upper bound 2(n − 4) as n grows. We have not checked whether copies of Δ₃ glued in a chain exceed the bound by more.

The paper also has 2-dimensional (d = 3) examples. Remark 4.3 (page 10) gives a 2-dimensional complex on 7 vertices with fd = 1 and diameter 9, and the authors note that it is not normal. In §8.2 the normal complexes M_{n,d} with fd = 1 are defined for every d ≥ 3, and for d = 3 their diameter is 3 (n = 8) or 4 (n ≥ 9), within the Hirsch bound. The witness itself was on record before the paper. Under A, B, C, D, E, F, G ↦ 0, 2, 1, 5, 3, 4, 6 it is the complex of Figure 4 in Holmes ([arXiv:1611.07354](https://arxiv.org/abs/1611.07354), Proposition A.5), a normal 2-complex on 7 vertices with diameter 5, which Holmes uses to show that 5 is the largest such diameter for 7 vertices. It is also M₇ of Ferudun's note (October 1, 2026), which identifies it as a surface and notes that it is normal and not flag. Neither Holmes nor Ferudun computes flag deficiency. That ∆ has fd = 1, and so answers Question 9.3 as printed, is what this folder adds. An earlier version of this section said we had found no normal 2-dimensional complex beyond the Hirsch bound on record: we had not searched the literature on Stanley–Reisner rings with Serre's condition (S₂), where normal complexes appear as "locally connected" dual graphs.

## Prior work checked (December 2, 2026)

- arXiv lists only v1 of 2611.08071 (November 5, 2026).
- lefttosolve.com's page arxiv-2611.08071 states the paper's Conjecture 7.1 on flag layered families, not Question 9.3.
- The three pull requests for the id on lefttosolve2/open-math-agents, [#47925](https://github.com/lefttosolve2/open-math-agents/pull/47925) (merged), [#112799](https://github.com/lefttosolve2/open-math-agents/pull/112799) (closed) and [#183648](https://github.com/lefttosolve2/open-math-agents/pull/183648) (opened December 2, 2026), concern Conjecture 7.1.
- A web search for the question with "counterexample" found nothing on it. The survey by Francisco Santos ([arXiv:1307.5900](https://arxiv.org/abs/1307.5900)) does not treat this case.
- A search for Hirsch-type diameter bounds on triangulated surfaces with boundary found the pseudomanifold constructions of Francisco Criado and Francisco Santos ([arXiv:1603.06238](https://arxiv.org/abs/1603.06238)). We did not check whether those are normal. It found no normal surface example.

- Found December 3, 2026, while checking the section "Beyond 1.05n": Brent Holmes, *On the diameter of dual graphs of Stanley-Reisner rings and Hirsch type bounds on abstractions of polytopes*, [Electronic Journal of Combinatorics 25(1), P1.60](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v25i1p60), [arXiv:1611.07354](https://arxiv.org/abs/1611.07354). Its Theorem 2.16 makes its "locally connected" dual graphs exactly those of normal complexes. Its Figure 4 is ∆ up to relabeling, and its Theorem 5.3 gives normal 2-complexes with diameter above 1.05n.
- Found December 3, 2026: Alper Ferudun, *A Negative Answer to a Question of Santos on the Dual Diameter of Surfaces with Boundary*, Zenodo, October 1, 2026, [doi:10.5281/zenodo.23072343](https://doi.org/10.5281/zenodo.23072343), unrefereed; we read version 1.0. It has ∆ as M₇ and the chain of the section "Beyond 1.05n" with its bound (Theorem 1.1, page 2). It also has an orientable surface of genus 2 on 10 vertices with dual diameter 8 (Theorem 1.1(c)), and computer searches with DRAT-certified unsatisfiability proofs, cross-checked by an enumeration without SAT solvers, showing that every surface on at most 7 vertices with dual diameter above n − 3 is isomorphic to M₇ and that the largest dual diameter of a surface with boundary on n vertices is n − 2 for 7 ≤ n ≤ 10 (Theorem 1.2). Those searches cover surfaces only, not all normal complexes with fd = 1, so they neither confirm nor contradict anything here beyond ∆ itself. The note has no 3-dimensional complex; it cites the Klee–Walkup 3-ball only (page 1). It cites Adiprasito and Benedetti for flag complexes but has no flag deficiency, locally flag complexes or Question 9.3. Our December 2 search for triangulated surfaces with boundary (above) missed both this note's M₇ and Holmes's Figure 4, which are the same normal surface beyond the Hirsch bound.

Checked December 3, 2026, for the section "Dimension 3":

- Holmes's 3-dimensional complexes all have fd ≥ 2, by our argument in the section "Dimension 3"; the members we rebuilt on the runner have fd = 2. At first we read only the titles of the works citing Holmes; they were read later the same day (below).
- OpenAlex lists no works citing Benedetti and Menara's paper. lefttosolve.com's page for it lists only the abstract.
- The survey by Francisco Santos says nothing about flag deficiency.
- Among repositories of AI-found results, s66lem/conjectures has a folder on the paper's Conjecture 7.1 (r = 2), and trureturing has a refutation of normality being preserved under flag completion (the paper's Question 9.1). Neither concerns Question 9.3.
- GitHub issue searches for the question and for "locally flag normal complex Hirsch" found nothing.

Checked again December 3, 2026 (citers, banner complexes, older normal complexes):

- **Works citing Holmes.** We found seven distinct works across three indexes, and read or grepped each in full. Semantic Scholar lists five for the journal version and three entries for the arXiv version, two of them the same paper. OpenAlex reports seven but lists six; the seventh is presumably Lyle and Mantero, which Semantic Scholar lists. OpenCitations lists one. The seven are:
  - Conca and Varbaro, *Square-free Gröbner degenerations* ([arXiv:1805.11923](https://arxiv.org/abs/1805.11923));
  - Di Marca and Varbaro, *On the diameter of an ideal* ([arXiv:1705.03210](https://arxiv.org/abs/1705.03210));
  - Holmes, *A generalized Serre's condition* ([arXiv:1710.02631](https://arxiv.org/abs/1710.02631));
  - Holmes's thesis;
  - Mantero and Nguyen, *The structure of symbolic powers of matroids* ([arXiv:2406.13759](https://arxiv.org/abs/2406.13759));
  - Lyle and Mantero, *Ordinary and symbolic powers of matroids via polarization* ([arXiv:2505.17398](https://arxiv.org/abs/2505.17398));
  - Problem 7 of Oberwolfach Report 58/2023, by Benedetti and Varbaro.

  None constructs complexes. They cite Holmes for the notion "locally connected", for his Corollary A.4 (codimension 3), or as evidence for Benedetti and Varbaro's conjecture that quadratic Cohen–Macaulay ideals are Hirsch.
- **Works citing Benedetti and Menara.** Semantic Scholar, OpenAlex and OpenCitations list none.
- **Works citing Adiprasito and Benedetti.** We grepped 14 full texts for "deficien", "locally flag", "flag link", "banner" and "Hirsch"; every hit was a citation of the theorem. About ten more (newsletter items, a handbook chapter, a book chapter) were screened by title only.
- **Gaps.** Four Google Scholar full-text searches on December 3, 2026 ("flag deficiency" Hirsch simplicial; "locally flag" Hirsch with "dual graph", "facet-ridge" or "normal complex"; Hirsch with "vertex links are flag", "flag links" or "links are flag", diameter, normal, simplicial and "dual graph"; and, limited to 2026, Hirsch, normal, "simplicial complex", "3-dimensional", "dual graph", diameter, flag and counterexample) each returned one result, Benedetti and Menara's paper itself. Google Scholar refused automated access to its lists of works citing Holmes and Adiprasito and Benedetti, and zbMATH was not tried.
- **Normality of the pseudomanifold constructions.** The constructions of Criado and Santos ([arXiv:1603.06238](https://arxiv.org/abs/1603.06238)), Criado and Newman ([arXiv:1905.13524](https://arxiv.org/abs/1905.13524)) and Bohman and Newman ([arXiv:2204.11932](https://arxiv.org/abs/2204.11932)) have diameters growing like n^(d−1). That exceeds the Larman–Barnette bound, which holds for all normal complexes, so these families cannot be normal once n is large (our argument). This settles what the bullet of December 2 left open.
- **Spheres.** The smallest non-Hirsch spheres on record are 8-dimensional, with 18 vertices (Criado and Santos, [arXiv:1807.03030](https://arxiv.org/abs/1807.03030)). No non-Hirsch 3-sphere is on record there. The flag deficiency of these spheres was not determined (section "Dimensions 4 to 6").
- **arXiv.** arXiv still lists only v1 of 2611.08071, and its listings show no later paper on Hirsch bounds for flag or normal complexes.
- **GitHub.** A code search for the arXiv id found two more repositories, andyst-dev/conjecture-hunting (Conjecture 7.1) and rainwangphy/aftd-platform (Lean formalizations of the paper's Sections 1 to 3). Neither concerns Question 9.3.

## Credit

Question 9.3 and the flag deficiency are due to Bruno Benedetti and Giuliamaria Menara. The witness was found by an automated search. The chain of the section "Beyond 1.05n" and its bound are due to Alper Ferudun (Zenodo, October 1, 2026). Our copy of the chain was proposed by GPT-6.2 Astra (OpenAI) and checked by recomputation, and we found Ferudun's note afterwards. The chain's Lean proof was written by Claude Opus 5.5 (Anthropic), with the general lemmas drafted with GPT-6.2 Astra. The 3-dimensional witness Δ₃ was found by an automated search (follow-up target f005 of our sweep of cited open conjectures) and checked by hand; its Lean proof was written by Claude Opus 5.5 (Anthropic). The dimension-4 witness was found by GPT-6.2 Astra (OpenAI) in run f017-r1 of the same sweep. Hand check E14 of the sweep found the lifting rule and the dimension-5 witness, and named the cuts of the dimension-6 witness, which we regenerated from the rule. The Lean proofs for dimensions 4 to 6, including the general flagness and normality certificates, were written by Claude Opus 5.5 (Anthropic).

Found by the arXiv sweep (../arxiv-sweeps/) and checked by hand; not refereed.
