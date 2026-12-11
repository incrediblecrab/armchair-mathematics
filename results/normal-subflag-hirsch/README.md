# Normal subflag complexes satisfy the Hirsch bound (Benedetti–Menara Question 9.4, arXiv:2611.08071)

**A question from a combinatorics paper.** Bruno Benedetti and Giuliamaria Menara, *Diameter bounds for complexes that are close to flag or close to normal*, [arXiv:2611.08071v1](https://arxiv.org/abs/2611.08071v1) (math.CO, November 5, 2026), Question 9.4, page 21. The sibling folder [normal-complexes-hirsch-fd1](../normal-complexes-hirsch-fd1/) treats Question 9.3 of the same paper.

**Answered.** Benedetti and Menara (arXiv:2611.08071v1, Question 9.4) ask whether every normal subflag complex of dimension d − 1 on n vertices, that is, the (d − 1)-skeleton of a flag complex, satisfies diam(Δ) ≤ n − d, or at least a polynomial bound. The answer to the first alternative is yes, so the second follows: any two facets are joined by a dual path on which no removed vertex returns, and the bound is attained by non-flag examples. The proof adapts the combinatorial segments of Adiprasito and Benedetti (and the monotone conservative paths of Labbé, Manneville and Santos) by letting the intermediate objects be cliques larger than facets; their construction applied unchanged can revisit a vertex on subflag complexes that are not flag. The argument was found by GPT-6.2 Astra (OpenAI), run f006-r1, and refereed and formalized in Lean 4 by Claude Fable 5.2 (Anthropic). We found no earlier proof, but did not search older literature on skeleta of flag complexes under other names.

**Lean-validated.** The package compiles on GitHub Actions with only the three standard axioms, as one file in the repository's Lean sandbox (run 48665676323; see [Lean](#lean)). Its definitions of complex, facet, purity, dual graph, diameter and normality are imported from the sibling folder's Lean package, so Questions 9.3 and 9.4 are stated with the same definitions. The package's own Lake build in `lean.yml` passed on its branch (run 48667157742) and on main after the merge (run 48690578347), with the same audit lines.

**In plain words.** Glue triangles (or, in general, (d − 1)-dimensional simplices) along their edges, and count how many crossings it takes to walk from one triangle to another; the diameter is the largest, over all pairs of triangles, of the fewest crossings needed. Hirsch's old guess, that the diameter is at most the number of corners minus d, is false in general but true for normal complexes that are "flag", where every set of corners that are pairwise joined by edges spans a face (Adiprasito and Benedetti, 2014). A subflag complex asks this only for sets of at most d corners: it is everything of dimension at most d − 1 in a flag complex. Benedetti and Menara ask whether the bound survives this weakening for normal complexes, the well-connected kind. It does. Between any two facets there is a walk that changes one corner at a time and never brings back a corner it has dropped, so it has at most (number of corners) − d steps. The walk is found by working with larger cliques, which the subflag complex does not contain as faces, and cutting the walk back down to facets at the end.

## The statement

Read from the rendered pages of arXiv:2611.08071v1.

Page 21: "**Question 9.4.** Let ∆ be a normal subflag complex of dimension d − 1 on n vertices, that is, the (d − 1)-skeleton of a flag complex. Is diam(∆) ≤ n − d, or at least bounded by a polynomial in n?"

Definitions:

- **Diameter** (page 1): "Let ∆ be a pure simplicial complex of dimension d − 1. We write diam(∆) for the diameter of the dual graph G(∆) of ∆". The diameter of a graph is the largest, over pairs of nodes, of the shortest-path distance.
- **Dual graph and the standing convention** (page 7): "Throughout, ∆ is a (finite) pure simplicial complex of dimension d − 1 on a vertex set V with |V| = n. The dual graph G(∆) has the facets of ∆ as nodes, and its edges join facets that are adjacent, i.e. that share exactly d − 1 vertices; diam(∆) is its diameter."
- **Normal** (page 1): "complexes ∆ where for every face σ, including the empty one, the facets containing σ induce a connected subgraph of G(∆)".
- **Subflag** (page 2): "G₀ requires every clique with at most d vertices to be a face; the complexes with this property are precisely the subflag complexes recently introduced by Benedetti–Pavelka [BP26]." Page 7, Lemma 3.1 (ii), confirms that a clique is one of the 1-skeleton: "every clique of the 1-skeleton with at most s + 1 vertices is a face".
- **Flag** (page 2): "if every minimal nonface has two elements". Page 2 also notes: "All flag complexes are trivially subflag. The converse is false: all graphs are subflag, but only the triangle-free ones are flag."

Purity is not repeated in Question 9.4; it comes from the standing convention of pages 1 and 7. For a pure complex of dimension d − 1, condition G₀ says exactly that Δ is the (d − 1)-skeleton of the clique complex of its graph, which is the paper's "that is". Only the first alternative ("Is diam(∆) ≤ n − d") is a precise claim; the second names no polynomial, and a linear bound answers it.

The paper itself proves nothing for subflag complexes that are not flag. Its Main Theorem A asks the flag completion to be pure and normal of the same dimension, and page 2 says: "For k = 0 Main Theorem A boils down to the Adiprasito–Benedetti bound: in fact, the assumptions force ∆ = ∆̂, so ∆ is flag and diam(∆) ≤ n − d." A subflag complex that is not flag has a (d + 1)-clique that is not a face, so its flag completion has a larger dimension.

## The proof

Let H be the graph (1-skeleton) of Δ. Since Δ is subflag and pure, its faces are exactly the cliques of H with at most d vertices, and its facets are exactly the d-cliques. For a clique K, N(K) is the set of vertices adjacent to every vertex of K.

**Connectivity.** For every clique K with |K| ≤ d − 2, the graph H[N(K)] is connected. For u, v ∈ N(K), the cliques K ∪ {u} and K ∪ {v} are faces and lie in facets containing K; normality at the face K joins these by facets containing K, consecutive ones sharing d − 1 vertices; removing K from each leaves cliques inside N(K), consecutive ones sharing at least one vertex. This is the only use of normality, and purity is used only here and to identify the facets.

**Bags.** A bag is a clique with at least d vertices, possibly more than d, so possibly not a face. A bag path is a sequence of bags, consecutive ones sharing at least d − 1 vertices, in which every vertex occupies an interval of positions. Two bag paths concatenate to a bag path when every vertex they both touch lies in the junction bag.

**First reach, P(K).** For a clique K with |K| < d, a bag C ⊇ K and a nonempty target S ⊆ N(K), there is a bag path from C, keeping K and staying inside K ∪ N(K), to a bag C′ containing some y ∈ S, such that every touched vertex of S is in C′ and every touched neighbour of y is in C′.

- *|K| = d − 1.* If C meets S, stop. Otherwise take y ∈ S and the one-step path C → {y} ∪ (C ∩ N(y)), a clique containing K ∪ {y}. Here the bag may use edges of H that no facet records as a d-face, which is why bags are cliques of H.
- *|K| ≤ d − 2.* Let ℓ be the distance to S inside the connected graph H[N(K)], and take x ∈ C ∖ K. Phase by phase, apply P(K ∪ {x}) toward the neighbours of x one level lower, and continue from the vertex reached as the next anchor. A vertex dropped in a phase is adjacent to x and has level at least the level of the vertex reached; the invariant that every touched vertex is in K, equals the anchor, is adjacent to it, or has level at most the anchor's shows that no later phase touches it again. So the phases concatenate.

**Reaching the target facet, Q(K).** For K ⊆ B, B a facet, apply P(K) with S = B ∖ K, reaching y ∈ B, then Q(K ∪ {y}) from there; the two paths concatenate because every vertex touched later is in K ∪ {y} or adjacent to y, and those were retained. From A, Q(∅) gives a bag path from A to a bag containing B; append B itself.

**Extraction.** Walk a current facet F along the bag path. To pass from bag C to the next bag D, while F ⊄ D remove a vertex v ∈ F ∖ D and add a vertex of (C ∩ D) ∖ F if there is one, otherwise a vertex of D ∖ F. Each intermediate set is a d-clique, so a facet, and consecutive ones share d − 1 vertices. A removed vertex is not in D, so by the interval property it is in no later bag, while every added vertex is in a later bag: no removed vertex returns. The removed vertices are distinct and none of them is in B, so the walk has at most n − d steps.

The cases d = 0 and d = 1 are covered by the same argument (connectivity is used only when |K| ≤ d − 2). Lean checks every step (`SubflagHirsch/Core.lean`: `P_one`, `phase`, `PL`, `P_all`, `Q_all`, `extract`, `core`).

## Why the published argument needs a change

Adiprasito and Benedetti prove the Hirsch bound for flag normal complexes by building a "combinatorial segment" between two facets and showing that it is non-revisiting (*The Hirsch conjecture holds for normal flag complexes*, [arXiv:1303.3598](https://arxiv.org/abs/1303.3598)v3, Section 3). Their induction goes down through links to dimension 1, where flagness is used. Page 8 of v3, in the proof of Lemma 3.1: "The lemma is clear if v is in γ (i.e. if v coincides with x_i), and in particular it is clear if dim C = 1", and "Hence, since C is flag, it contains the triangle on vertices v, x_i and x_j = x_{i+1}". Labbé, Manneville and Santos restate it for monotone conservative paths (*Hirsch polytopes with exponentially long combinatorial segments*, [arXiv:1510.07678](https://arxiv.org/abs/1510.07678)v1, page 11, Lemma 3.1): "The proof goes by induction on the dimension of C and is obvious in dimension 1", and "Since flagness is preserved under taking links, we can apply the induction hypothesis in lk_C(x)." Their Remark 4.6 (page 18) adds that vertex-decomposable polytopes with exponentially long monotone conservative paths "dramatically illustrates the need of flagness for the proof of Adiprasito and Benedetti [AB14] to work". In a subflag complex that is not flag, a 1-dimensional link can contain a triangle, where the dimension-1 case fails.

**A segment that revisits.** On the 6 vertices 0 to 5, let H have the edges 01, 04, 05, 12, 13, 14, 15, 23, 34, 45, and let Δ consist of the cliques with at most 3 vertices (d = 3). Its facets are 014, 015, 045, 145, 123 and 134. It is pure, normal and subflag, and not flag: 0145 is a clique of H and not a face, so the link of vertex 0 is the triangle on 1, 4, 5. From 045 to 123, Adiprasito and Benedetti's construction can produce the segment

045, 015, 014, 134, 123,

which drops vertex 4 and brings it back, and has length 4 > 3 = n − d (the distance is 3, by 045, 145, 134, 123). The segment is from the referee's enumeration below, and we traced it through the construction by hand.

The referee enumerated every choice the construction allows ("any vertex of X₀ that minimizes the distance", "any facet consisting of an element of Y", and so on) on every graph with 2 to 7 vertices and no isolated vertex, up to isomorphism (1,043 graphs), for every d from 2 to the clique number for which the complex of cliques with at most d vertices is pure and normal (GitHub Actions run 48661695741). Its script is not in the repository. On flag complexes no segment revisits, as Adiprasito and Benedetti prove. On non-flag ones, 460 of 249,469 segments on 7 vertices revisit (18 of 16,472 on 6 vertices), and some exceed n − d by 1. For every pair of facets checked, some choice still gives a non-revisiting segment, so the construction can revisit, not must; it does not by itself give the bound for subflag complexes. On an 8-vertex example, two of the four segments between the facets 012 and 567 revisit. The proof above avoids this by letting a vertex such as 4 stay in a bag such as 0145, a clique that is not a face, instead of dropping it.

## The bound is attained

The complex with the seven facets 014, 012, 015, 025, 125, 256, 236 on n = 7 vertices (d = 3), found in run f006-r1, is pure, normal and subflag. It is not flag: 0125 is a clique of its graph and not a face. Its breadth-first layers from 014 are 014 | 012, 015 | 025, 125 | 256 | 236, so diam(Δ) = 4 = 7 − 3 = n − d. Lean proves all of this, and that the bound n − d cannot be lowered by one for normal subflag complexes.

## Computer checks of the statement

Supporting evidence, not part of the proof: the statement itself (not the proof) was tested by breadth-first search on GitHub Actions, for every graph H and every d such that the complex of cliques of H with at most d vertices is pure and normal. Their scripts are not in the repository.

| Scope | Cases | Violations | Runs |
|---|---|---|---|
| All 1,252 graphs on 1 to 7 vertices, up to isomorphism | 2,515 (graph, d) pairs, d = 1 included | 0 | 48653255271 |
| All 8-vertex graphs without isolated vertices (28,711 labelled extensions of 7-vertex graphs) | 65,696 | 0 | 48653255066, 48653259948, 48653267207, 48653273250, 48653279363, 48653286393, 48653292127, 48653297471, 48653303764, 48653310489, 48653315893, 48653321514 |
| All connected 9-vertex graphs (1,856,778 labelled two-step extensions) | 4,362,411 | 0 | 48655121994, 48655128445, 48655133613, 48655139107, 48655145323, 48655150572, 48655157684, 48655166615, 48655173313, 48655177146, 48655184816, 48655189254, 48655196260, 48655205078, 48655207134, 48655214423, 48655219986, 48655226431, 48655235562, 48655236489 |
| Random graphs on 9 to 14 vertices (clique chains, perturbed circulants, G(n, p)), 87,951 graphs | 273,154; 11,285 non-flag cases with diam = n − d | 0 | 48655096320, 48655103331, 48655108466, 48655115936 |

The largest diam(Δ) − (n − d) was 0 in every scope. The 8- and 9-vertex counts are of labelled extensions, which contain isomorphic repeats. On every graph through 8 vertices and on the random families, "pure and normal" agreed with the two properties the proof uses (every clique with fewer than d vertices extends to a d-clique, and N(K) is connected for every clique with |K| ≤ d − 2).

## Lean

`lean/` is a Lake project on the repository's pin (Lean v4.36.0, Mathlib fc4f59e577fe). **It is full**: the first alternative of Question 9.4 is stated from the paper's definitions and proved.

**The formal statement** (`SubflagHirsch/Question94.lean`):

```lean
def IsSubflag (Δ : Finset (Finset (Fin N))) (d : ℕ) : Prop :=
  ∀ σ : Finset (Fin N), σ ⊆ vertices Δ →
    (∀ u ∈ σ, ∀ v ∈ σ, u ≠ v → ({u, v} : Finset (Fin N)) ∈ Δ) → σ.card ≤ d → σ ∈ Δ

def Question94 : Prop :=
  ∀ (N d : ℕ) (Δ : Finset (Finset (Fin N))), IsComplex Δ → IsPure Δ d → IsNormal Δ d →
    IsSubflag Δ d → diam Δ d ≤ (vertices Δ).card - d

theorem question94 : Question94
```

- `IsComplex`, `vertices`, `facets`, `IsPure`, `dualGraph`, `diam` and `IsNormal` are imported from `NormalHirsch/Question93.lean` of the sibling folder ([its Lean section](../normal-complexes-hirsch-fd1/#lean) explains them), not restated. A complex is a nonempty subset-closed family of subsets of `Fin N`. n is the number of vertices that occur in some face, not N. The facets are the maximal faces, and pure means every facet has d vertices. The dual graph is a Mathlib `SimpleGraph` on the facets, with two facets adjacent when they are distinct and share d − 1 vertices. diam is Mathlib's `SimpleGraph.diam` of it. Normal means that, for every face σ, the empty one included, the subgraph induced on the facets containing σ is `Connected`.
- `IsSubflag Δ d` is condition G₀ read literally: every set of at most d vertices of Δ, any two of which form an edge of Δ, is a face. The phrase "the (d − 1)-skeleton of a flag complex" is not formalized separately; for a pure complex the two agree (page 2, and Lemma 3.1 on page 7).
- d is any natural number; d = 0 and d = 1 are included, with no side condition.
- n − d is truncated subtraction in ℕ. `hirsch_diam_add` states diam(Δ) + d ≤ n without it. Mathlib's `diam` is 0 on a disconnected graph, but that cannot hide anything: `hirsch_walk` produces the walks, of length at most n − d, between any two facets.
- `question94_iff` restates `Question94` with every definition unfolded down to Mathlib's `induce`, `Connected` and `diam`, and `dualGraph_adj` spells out the adjacency; both hold by `Iff.rfl`, so the statement can be read without opening the sibling folder.

**The theorems.**

| File | Theorem | What it proves |
|---|---|---|
| `Core.lean` | `core` | for a symmetric irreflexive relation whose common neighbourhoods of cliques with at most d − 2 vertices carry level functions, any two d-cliques are joined by single-vertex exchanges through d-cliques with no removed vertex returning |
| | `lv_of_conn` | connectivity of those common neighbourhoods gives the level functions |
| | `P_all`, `Q_all`, `extract` | first reach, reaching the target facet, and the extraction of the facet walk from a bag path |
| `Question94.lean` | `question94` | the first alternative of Question 9.4: diam(Δ) ≤ n − d |
| | `hirsch_walk` | any two facets are joined by a walk p in the dual graph with p.length + d ≤ n |
| | `hirsch_diam_add` | diam(Δ) + d ≤ n |
| | `facet_iff` | in a pure subflag complex the facets are exactly the d-cliques of the graph |
| | `conn_of_normal` | normality gives the connectivity hypothesis of `core` |
| | `fw_walk` | an exchange sequence of `core` is a walk of the same length in the dual graph |
| `Checks.lean` | `ΔT_complex`, `ΔT_pure`, `ΔT_vertices`, `ΔT_normal`, `ΔT_subflag` | the 7-vertex example is a pure normal subflag complex with d = 3 and n = 7, so the hypotheses can be met by a non-flag complex |
| | `ΔT_not_flag`, `ΔT_not_isFlag` | it is not flag: 0125 is a clique and not a face, and it fails the sibling folder's `IsFlag` |
| | `ΔT_diam`, `bound_sharp` | its diameter is 4 = n − d, so the bound cannot be lowered by one |
| | `Δ₀_not_subflag` | the sibling folder's Question 9.3 witness (Holmes's complex) is not subflag, so it does not bear on Question 9.4 |
| | `question94_iff`, `dualGraph_adj` | the statement unfolded |

**Audit.** `SubflagHirsch/Audit.lean` fails the build on `sorryAx` or on any axiom other than the standard three. No proof uses `native_decide`; `decide +kernel` is used only on the two 7-vertex complexes. Its output on GitHub Actions (December 10, 2026), compiling `NormalHirsch/Question93.lean` of the sibling folder and the four modules `Core`, `Question94`, `Checks` and `Audit`, concatenated in import order as one file, each in its own section, in the repository's Lean sandbox (Lean and Mathlib v4.36.0, run 48665676323, exit 0):

```
SubflagHirsch.extract depends on: [propext, Classical.choice, Quot.sound]
SubflagHirsch.P_all depends on: [propext, Classical.choice, Quot.sound]
SubflagHirsch.Q_all depends on: [propext, Classical.choice, Quot.sound]
SubflagHirsch.core depends on: [propext, Classical.choice, Quot.sound]
SubflagHirsch.lv_of_conn depends on: [propext, Classical.choice, Quot.sound]
SubflagHirsch.facet_iff depends on: [propext, Classical.choice, Quot.sound]
SubflagHirsch.conn_of_normal depends on: [propext, Classical.choice, Quot.sound]
SubflagHirsch.fw_walk depends on: [propext, Classical.choice, Quot.sound]
SubflagHirsch.hirsch_walk depends on: [propext, Classical.choice, Quot.sound]
SubflagHirsch.hirsch_diam_add depends on: [propext, Classical.choice, Quot.sound]
SubflagHirsch.question94 depends on: [propext, Classical.choice, Quot.sound]
SubflagHirsch.Δ₀_not_subflag depends on: [propext, Classical.choice, Quot.sound]
SubflagHirsch.ΔT_complex depends on: [propext, Classical.choice, Quot.sound]
SubflagHirsch.ΔT_pure depends on: [propext, Classical.choice, Quot.sound]
SubflagHirsch.ΔT_vertices depends on: [propext, Classical.choice, Quot.sound]
SubflagHirsch.ΔT_subflag depends on: [propext, Classical.choice, Quot.sound]
SubflagHirsch.ΔT_not_flag depends on: [propext, Classical.choice, Quot.sound]
SubflagHirsch.ΔT_not_isFlag depends on: [propext, Classical.choice, Quot.sound]
SubflagHirsch.ΔT_normal depends on: [propext, Classical.choice, Quot.sound]
SubflagHirsch.ΔT_diam depends on: [propext, Classical.choice, Quot.sound]
SubflagHirsch.bound_sharp depends on: [propext, Classical.choice, Quot.sound]
SubflagHirsch.question94_iff depends on: [propext, Classical.choice, Quot.sound]
SubflagHirsch.dualGraph_adj depends on: [propext, Classical.choice, Quot.sound]
[exit 0]
```

The package's own Lake build in `lean.yml` passed on its branch (run 48667157742) and on main after the merge (run 48690578347), with the same audit lines.

**Planted defects.** The same file with four additions was compiled in the same sandbox and failed, as it should (run 48665680585, exit 1), with exactly these four errors:

- **The bound lowered by one.** `diam Δ d ≤ n − d − 1` for every normal subflag complex, with the proof of `question94`: Lean rejects it ("omega could not prove the goal").
- **The Question 9.3 witness claimed subflag.** `IsSubflag NormalHirsch.Δ₀ 3` by `decide +kernel`: the kernel rejects it.
- **A wrong level in the tightness check.** Level 5 instead of 4 for the facet 236: "Tactic `decide` proved that the proposition levelT {2, 3, 6} = 5 is false".
- **A `sorry`.** `theorem defect_sorry : Question94 := sorry`, audited with `#assert_standard_axioms`: the audit fails the build with "SubflagHirsch.defect_sorry depends on sorryAx, which is not one of propext, Classical.choice, Quot.sound". This checks the audit mechanism itself.

The 23 audit lines of the unaltered theorems are the same in that run. A failing proof shows only that the proof depends on the change; that the first altered statement is false comes from `bound_sharp`.

## What is not claimed

- **Not the paper's other questions.** Questions 9.1 to 9.3 and 9.5 onward are not treated here (Question 9.3 is the sibling folder's).
- **Not non-pure complexes.** Purity is taken from the paper's standing convention (pages 1 and 7). If the authors meant to include non-pure skeleta, the statement proved here is narrower than intended.
- **Not a new technique.** The proof is the anchor-and-link scheme of Adiprasito and Benedetti, as restated by Labbé, Manneville and Santos, with the intermediate objects allowed to be cliques larger than facets. That this change is needed is shown by the example above, not by a theorem.
- **Not a novelty guarantee.** See [Prior work](#prior-work-checked-december-10-2026); no search proves novelty.
- **Not peer reviewed.** The proof was checked by a model referee and by Lean, not by peer review.

## Prior work checked (December 10, 2026)

No earlier proof or disproof of Question 9.4 was found, and no published theorem whose hypotheses contain the normal subflag complexes that are not flag. No search proves novelty.

- **The source.** arXiv lists only v1 of 2611.08071. OpenAlex and Semantic Scholar list no citing work. "Subflag" occurs in it only in the definition (page 2) and in Question 9.4. The authors' later preprint, arXiv:2611.39748 (Benedetti and Menara, November 29, 2026), is unrelated by title and abstract; it was not opened.
- **Adiprasito and Benedetti** ([arXiv:1303.3598](https://arxiv.org/abs/1303.3598)v3, read in full): Theorem 1.4 is for flag normal complexes, with no extension to skeleta. Version 1 (March 14, 2013) had a Theorem 1.5 bounding the diameter of normal complexes with minimal nonfaces of at most k vertices by 2^(k−2) n − (d + 1), dropped in later versions; for a non-flag subflag complex k = d + 1, so even that claim would not give the Hirsch bound. Adiprasito's thesis ([arXiv:1403.2657](https://arxiv.org/abs/1403.2657)), Chapter 1, is the same paper.
- **Labbé, Manneville and Santos** ([arXiv:1510.07678](https://arxiv.org/abs/1510.07678)v1): Lemma 3.1 and Corollary 3.2 are for flag normal complexes; their Theorem 3.9 (credited to Novik) bounds monotone conservative paths in normal k-banner complexes by 2^(k−2) n. A non-flag subflag complex has a (d + 1)-clique that is not a face, so it is only (d + 1)-banner and the bound is not Hirsch.
- **Santos's survey** ([arXiv:1307.5900](https://arxiv.org/abs/1307.5900)), Section 4.3: the Hirsch bound only for normal flag complexes (Theorem 4.12, Corollary 4.20).
- **Benedetti and Pavelka**, *Skeleton Chordalities* ([arXiv:2607.21166](https://arxiv.org/abs/2607.21166)v3), where "subflag" is introduced: no diameter or Hirsch statement. They write that the concept was studied before under other names, citing Goff, Klee and Novik (*Balanced complexes and complexes without large missing faces*) and Stanton (*Loop space decompositions of moment-angle complexes associated to flag complexes*); neither is about dual-graph diameter by title and abstract, and neither was opened.
- **The source's own bounds.** For d ≥ 3 a non-flag subflag complex has a link of a (d − 3)-face that is not flag (the four triangles of a (d + 1)-clique that is not a face), so the paper's Main Theorem B gives only 2^(d−2)(n − d), and Main Theorem A does not apply (above). For d = 2 the statement is the line-graph bound n − 2 of the paper's Lemma 3.2. (Our derivation.)
- **Citers.** The 48 distinct works that OpenAlex lists as citing Adiprasito–Benedetti, Labbé–Manneville–Santos, Klee–Novik (banner complexes), Holmes (Electronic Journal of Combinatorics 2018) or Benedetti–Pavelka were read by abstract; 18 have no abstract in OpenAlex, and of those the relevant ones were opened (below) and the rest, papers on polyhedral diameters, judged by title. Opened and searched for Hirsch, flag, skeleton and clique, with every hit read: Problem 7 of Oberwolfach Report 58/2023, the theses of Criado and of Holmes, Conca and Varbaro (arXiv:1805.11923), and about ten others that cite Adiprasito–Benedetti for flag complexes only. Di Marca and Varbaro (arXiv:1705.03210) and Benedetti and Varbaro (arXiv:1403.3241) were read. Their Hirsch statements concern quadratic ideals, flag complexes or small heights. Semantic Scholar lists the same works and three more (two by Kalai, one by Zheng), which cite Adiprasito–Benedetti in passing. Not obtained: Varbaro, *A Special Feature of Quadratic Monomial Ideals* (book chapter).
- **The statement as a graph problem.** Two d-cliques adjacent when they share d − 1 vertices is clique reconfiguration under token jumping, or the d-line graph. Ito, Ono and Otachi (arXiv:1412.3976), Lam, Phan and Hoang (arXiv:2506.07821), Hoang (arXiv:2604.03567) and the zbMATH entries on k-line graphs (Lê; Prisner; Oliveira and coauthors) were found by keyword search; as far as they were read, none states an n − d bound under a connectivity hypothesis, and the zbMATH entries were judged by title only.
- **arXiv, OpenAlex, Zenodo and DataCite.** Abstract searches on arXiv (subflag; Hirsch with flag, skeleton, clique or dual graph; non-revisiting; recent math.CO listings), OpenAlex full-text searches ("subflag complex" returns only Benedetti–Pavelka and the source), Zenodo and DataCite searches (subflag, Hirsch bound, the arXiv identifier, the authors' names): nothing on diameters of subflag complexes. Zenodo has two December 2026 notes on Hirsch bounds for 3-spheres and 4-polytopes with few facets, a different statement.
- **AI-result records.** GitHub issue, pull request and code searches for the arXiv identifier, "subflag" and "Question 9.4": lefttosolve2/open-math-agents (#47925, #112799, #177459, #183648), marcosmartinsalvador/conjecture-proofs, s66lem/conjectures, andyst-dev/conjecture-hunting and Zenodo record 10.5281/zenodo.24536098 concern Conjecture 7.1 of the source; the-omega-institute/trureturing and the lean4human organisation concern Question 9.1; rainwangphy/aftd-platform formalizes the source's definitions with no file on subflag complexes (file names only). GitHub's code search does not index everything.
- **MathOverflow.** Stack Exchange searches for subflag, Hirsch with flag or clique complex, and non-revisiting paths found nothing on this.
- **Not searched.** Google Scholar, including its "cited by" lists, was not searched. arXiv was searched by abstract only. Older literature on skeleta of flag complexes, or on clique complexes truncated at a dimension, under other names was not searched systematically. No author was contacted.

## Credit

Question 9.4 is due to Bruno Benedetti and Giuliamaria Menara, and the notion of subflag complex to Bruno Benedetti and Marta Pavelka. The method is that of Karim Adiprasito and Bruno Benedetti's combinatorial segments, in the form of Jean-Philippe Labbé, Thibault Manneville and Francisco Santos's monotone conservative paths. The argument, including the tightness example, was found by GPT-6.2 Astra (OpenAI) in run f006-r1 of our sweep of cited open conjectures. It was refereed step by step and formalized in Lean 4 by Claude Fable 5.2 (Anthropic), who also ran the computer checks of the statement. An independent referee, Claude Fable 5.2 (Anthropic), checked the formal statement against the rendered pages, wrote `question94_iff` and `dualGraph_adj`, and enumerated the segments of Adiprasito and Benedetti's construction. The prior-work search was made by Claude Fable 5.2 (Anthropic). The folder was assembled, and the Lean file split into modules on the sibling folder's definitions, with Claude Opus 5.5 (Anthropic).

Found by the sweep of cited open conjectures, refereed by a model and checked in Lean; not peer reviewed.
