# Already known: Saegusa's trace-minimal join conjecture, as printed in arXiv:2610.36127v1, fails

**Witness:** n = 72, k = 23: K₄₈,₄₈,₄₈ minus a perfect matching has 107136 triangles; every E₄₉ ∧ S with S ∈ R₄₆(95), that is S 46-regular on 95 vertices, has at least 107065 + 78 = 107143.

**Already known.** Take complements: in a d-regular graph on N vertices, the triangles of the graph and of its complement add to a constant, so minimizing triangles in R₉₅(144) is maximizing them in R₄₈(144). The complement of K₄₈,₄₈,₄₈ minus a perfect matching is Construction 5.1 of Chen, Gong, Lu, Tu and Yuan, [arXiv:2610.39461](https://arxiv.org/abs/2610.39461) (October 29, 2026), and their Lemma 5.2 and Theorem 1.3 give exactly the bound needed, refuting the conjecture as printed for every n divisible by 3 with n ≥ 27. They do not mention Saegusa, so saying that their theorem refutes it is a remark, not new mathematics. Our pipeline found this independently on December 2, 2026; this folder is kept as an independent recomputation and claims nothing new.

**In plain words:** Among all graphs with a given number of vertices and the same degree at every vertex, a "trace-minimal" graph is one whose sequence of closed-walk counts tr A, tr A², tr A³, … comes first in dictionary order. Since the first two terms are the same for every such graph, a trace-minimal graph must in particular have as few triangles as possible. A recent paper states, as Saegusa's conjecture, that for 2n vertices and degree n + k the trace-minimal graph is always of a particular form: an independent set of n − k vertices joined to every vertex of a trace-minimal graph on the remaining n + k vertices. For n = 72 and k = 23 this fails. Every graph of the predicted form has at least 107143 triangles, while the complete tripartite graph K₄₈,₄₈,₄₈ with a perfect matching removed has the same degrees and only 107136. The same construction refutes the printed statement for every n = 3p/2 ≥ 54 with p even. We could not read Saegusa's original paper, so this refutes the statement as printed in arXiv:2610.36127v1; Saegusa's own wording may differ.

## The statement

From Pablo Romero and Louis Petingi, *Trace-minimal graphs maximizing the number of spanning trees*, [arXiv:2610.36127v1](https://arxiv.org/abs/2610.36127v1) (October 26, 2026). Quoted from the rendered pages.

Page 6: "Conjecture 23 (Saegusa [16]). In each nonempty set R_{n+k}(2n) where k ∈ {2, …, n − 1}, the graph E_{n−k} ∧ S(n + k, 2k) is trace-minimal."

Reference [16] (page 15) is T. Saegusa, *The trace-minimal graph with 2v vertices and regularity v + 1*, Discrete Mathematics 308 (2008) 4298–4303.

The definitions it depends on:

- Page 2: "We say that G is d-regular if d_i = d for all i ∈ {1, 2, …, n}, and we denote by R_d(n) the class of d-regular graphs on n vertices." Also: "The join of G and H, denoted G ∧ H, is obtained from G ∪ H by adding all edges between V(G) and V(H)." And: "We denote by P_n, C_n, K_n, and E_n the path, cycle, complete graph, and edgeless graph on n vertices."
- Page 6: "Following the notation in [1, 16], let S(n, d) be any trace-minimal graph in R_d(n)."
- Page 5, Definition 13: (b_i) ⪯ (c_i) when the sequences are identical, or "there exists a positive integer j such that for each k ∈ {1, 2, …, j − 1} it holds that b_k = c_k but b_j < c_j." The adjacency sequence is a_i(G) = tr(A(G)^i).
- Page 5, Definition 14 (Ábrego et al.): "A graph G in R_d(n) is trace-minimal if for each H in R_d(n) it holds that (a_i(G)) ⪯ (a_i(H))."
- Page 6, Remark 15: "For each G in S_{n,m} it is known that a_1(G) = 0, a_2(G) = m and a_3(G) = 6τ(G). Consequently, each trace-minimal G in R_d(n) has the least number of triangles among all graphs in R_d(n)." In fact a₂ = tr A² = 2m. The slip is harmless, because a₂ is the same throughout R_d(n).
- Page 6: "Proposition 22 (Saegusa [16]). For each integer n such that n ≥ 2 it holds that the only trace-minimal graph in R_{n+1}(2n) is E_{n−1} ∧ C_{n+1}." So the conjecture extends the case k = 1.

**Saegusa's original.** We tried ScienceDirect (PII S0012365X07006760), the open-access link that Semantic Scholar and OpenAlex list, Crossref and arXiv, together with a web search. Every route either refused the request (HTTP 403) or had no copy. So we have not read Saegusa's statement, its range of k, or whether it was posed as a conjecture or a question. Everything below is about Conjecture 23 as printed in 2610.36127v1.

## The witness and certificate

The case is n = 72 and k = 23 ∈ {2, …, 71}. The class is R₉₅(144), which is nonempty. The conjectured graph is J = E₄₉ ∧ S for any S in R₄₆(95); since 95 · 46 is even, R₄₆(95) is nonempty and S(95, 46) exists.

**The competitor.** H = K₄₈,₄₈,₄₈ minus a perfect matching. The 72 removed edges join different parts and cover every vertex once, with 24 edges between each pair of parts.

- H is 95-regular on 144 vertices, so it is in R₉₅(144).
- Its traces are a₁, a₂, a₃ = 0, 13680, 642816, so τ(H) = 107136 = 48³ − 72 · 48. Each removed edge lies in 48 triangles, and no triangle contains two removed edges.

**Every J has more triangles.** For any S in R₄₆(95), J = E₄₉ ∧ S is 95-regular with a₂ = 13680.

- A triangle of J either lies in S, or consists of an edge of S together with one of the 49 independent vertices. So τ(J) = τ(S) + 49 · 2185 = τ(S) + 107065.
- So H precedes J exactly when τ(S) ≥ 72.

**Every S has at least 78 triangles** ([written]; the gate checks each arithmetic step).

1. **Not bipartite.** Any bipartition of S's 95 vertices is crossed by at most 46 · 47 = 2162 of its 2185 edges, so at least 23 edges are uncrossed. Hence S, and S with any three edges deleted, is not bipartite.
2. **A first triangle.** Andrásfai–Erdős–Sós: a non-bipartite graph on 95 vertices with minimum degree above 2 · 95/5 = 38 contains a triangle. Directly: a shortest odd cycle of length L ≥ 5 is chordless, and each outside vertex has at most two neighbours on it. With minimum degree δ ≥ 44 this gives δL ≤ 2L + 2(95 − L), which is impossible. S has minimum degree 46, so it has a triangle X₁.
3. **A second triangle.** Deleting X₁'s three edges leaves minimum degree at least 44, and the graph is still not bipartite. So there is a second triangle X₂, edge-disjoint from X₁.
4. **Triangles on each.** For each Xᵢ, the 92 other vertices send 3 · 44 = 132 edges into Xᵢ. A vertex with r neighbours in Xᵢ closes C(r, 2) ≥ r − 1 triangles on an edge of Xᵢ. So at least 1 + 132 − 92 = 41 triangles share an edge with Xᵢ, counting Xᵢ itself.
5. **Overlap.** A triangle sharing an edge with both X₁ and X₂ contains an edge of each. Those two edges meet in a vertex that X₁ and X₂ share. Edge-disjoint triangles share at most one vertex, so there are at most 2 · 2 = 4 such triangles. The gate checks this by brute force in K₇.
6. **Conclusion.** τ(S) ≥ 41 + 41 − 4 = 78. So a₃(J) ≥ 6 · (107065 + 78) = 642858 > 642816 = a₃(H).

Since a₁ and a₂ agree, H strictly precedes every E₄₉ ∧ S in the order of Definition 13. No graph of the conjectured form is trace-minimal in R₉₅(144).

**Consistency with the published lemmas.** Lemma 18 of the same paper (Ábrego et al.) proves the join form when n ≥ d³. Here the vertex count is 144, which is far below 48³. Lemma 17 allows a non-join trace-minimal graph when 144 ≤ µ(48, 46), and µ(48, 46) ≥ (46/4)(49² − 46²) = 3277.5. So no published result forces the join here.

**A family.** Take p even, H_p = K_{p,p,p} minus a perfect matching, n = 3p/2 and k = p/2 − 1. Then:

- τ(H_p) = p³ − 3p²/2.
- H_p precedes E_{p+1} ∧ S exactly when τ(S) ≥ 3p/2.
- The argument above gives τ(S) ≥ 2p − 18.
- The three conditions of the argument hold exactly when p ≥ 36: the bound 2p − 18 ≥ 3p/2 (p ≥ 36), the Andrásfai condition 5(p − 4) > 2(2p − 1) (p > 18), and the cut slack p/2 − 1 > 3.

So Conjecture 23 as printed fails for every n = 3p/2 ≥ 54 with p even, with k = n/3 − 1.

## How it was checked

`src/final_check.py` (standard library, exact integers, a few seconds on GitHub Actions) checks:

- **H, on two different perfect matchings.**
  - The removed edges form a perfect matching between different parts, and H is simple and 95-regular.
  - The traces are a₁, a₂, a₃ = 0, 13680, 642816, by explicit integer matrix powers.
  - τ(H) = 107136, by enumerating vertex triples.
- **One explicit J.**
  - S is the circulant graph on 95 vertices with jumps 1, …, 23. It is 46-regular with 2185 edges and τ(S) = 24035.
  - J = E₄₉ ∧ S is simple and 95-regular, with a₁ and a₂ equal to H's.
  - τ(J) = τ(S) + 107065 by both methods, and a₃(J) > a₃(H). This illustrates the identity for one S; the bound covers all S.
- **The bound.** Every arithmetic step above: the cut slack 23, the Andrásfai inequalities, the shortest-odd-cycle inequality for every odd L from 5 to 95, C(r, 2) ≥ r − 1, the count 41, the overlap at most 4 (brute force over all pairs of edge-disjoint triangles in K₇), 78, and 642858 > 642816.
- **The family.** For every even p from 30 to 60: the threshold 3p/2, the bound 2p − 18, and that all three conditions hold exactly for p = 36, …, 60. H_p is built explicitly for p = 30, 36 and 40, and its τ is checked against p³ − 3p²/2 by both methods.
- **Planted defects.** The gate must reject each of these:
  - K₄₈,₄₈,₄₈ with nothing removed, which is 96-regular;
  - two removed edges at one vertex;
  - a matching of only 71 edges;
  - E₄₈ ∧ S;
  - p = 34, where the bound 50 falls short of the required 51.

## What is not claimed

- Saegusa's original statement was not read. If it restricts k, for example to small k relative to n, or is worded differently, it may be untouched.
- H is not claimed to be trace-minimal. It only beats every graph of the conjectured form at a₃.
- The true minimum number of triangles τ₄₆(95) is not determined. A simulated-annealing search done for context during the hand check reached τ(S) = 561, which has no bearing on the bound.
- The citing paper uses Conjecture 23 only conditionally, for small cases (page 14, Lemma 38: S(26, 18), S(44, 36), S(38, 30) and the graphs in their reduction chains). This witness does not cover those cases, and nothing here bears on them.
- This is unrefereed, and has not been seen by the authors or by a specialist.

## Prior work checked (December 2, 2026)

- **arXiv versions.** [arXiv:2610.36127](https://arxiv.org/abs/2610.36127) has only version 1. arXiv has no preprint by Saegusa, and its only other paper on trace-minimal graphs, [arXiv:2510.02548](https://arxiv.org/abs/2510.02548) by Pablo Romero and Louis Petingi, does not mention Saegusa's conjecture.
- **lefttosolve.** [lefttosolve.com/p/arxiv-2610.36127](https://lefttosolve.com/p/arxiv-2610.36127) returns 404.
- **open-math-agents.** In [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents), `statements/arxiv-2610.36127.lean` and `proofs/arxiv-2610.36127.lean` return 404 from raw.githubusercontent.com. The positive control on a known file was rate-limited at the same moment, so these 404s are weaker evidence than they look. A pull-request search found none that mentions the id.
- **The originals.** Saegusa's paper and Bernardo M. Ábrego, Silvia Fernández-Merchant, Michael G. Neubauer and William Watkins, *Trace-minimal graphs and D-optimal weighing designs*, Linear Algebra and its Applications 412 (2006) 161–221, could not be opened: ScienceDirect returned HTTP 403 for both.
- **Web search.** Saegusa's conjecture together with trace-minimal counterexamples found only 2610.36127 itself and 2510.02548.

## Credit

Conjecture 23 as printed, and the surrounding definitions and lemmas, are from Pablo Romero and Louis Petingi, who attribute the conjecture to T. Saegusa. Trace-minimal graphs are due to Bernardo M. Ábrego, Silvia Fernández-Merchant, Michael G. Neubauer and William Watkins.

The witness and the bound τ(S) ≥ 78 were found by an automated pipeline. They were then recomputed by independent code and checked by hand. Saegusa's given name does not appear in any source we could read.

Found autonomously by the frozen version-2 pipeline ([cited-open-conjectures](https://github.com/incrediblecrab/armchair-mathematics/tree/cited-open-conjectures/results/cited-open-conjectures), run [targets/c0110-r1](https://github.com/incrediblecrab/armchair-mathematics/tree/cited-open-conjectures/results/cited-open-conjectures/targets/c0110-r1)) given only the citing paper and the statement's label, then checked by hand; not refereed.
