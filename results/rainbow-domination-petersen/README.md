# Partly known: a lower bound 6t + 3 for singleton rainbow 3-domination of P(6t, t), t ≡ 3 (mod 6)

**A conjecture from a 2021 paper, restated in a 2026 preprint.** Rija Erveš and Janez Žerovnik, *On 3-Rainbow Domination Number of Generalized Petersen Graphs P(6k, k)*, Symmetry 13 (2021) 1860, [doi:10.3390/sym13101860](https://doi.org/10.3390/sym13101860), Conjecture 1, page 10. It is restated by Piotr Lange, *Complexity, Bounds, and Exact Algorithms for Rainbow k-Domination in Regular Graphs*, [arXiv:2610.06906v1](https://arxiv.org/abs/2610.06906v1) (cs.DM, October 1, 2026), page 20.

**Result.** For t ≡ 3 (mod 6), every singleton rainbow 3-dominating function of the generalized Petersen graph P(6t, t) has weight at least 6t + 3. This proves the lower half of Conjecture 1 of Erveš and Žerovnik (Symmetry 13 (2021) 1860), restated in Lange, arXiv:2610.06906, p. 20. It concerns only the singleton parameter γ̃_r3; the classical γ_r3 is not addressed, and the upper bound 6t + 6 is their Proposition 7 (with Lemma 6), not reproved here. The bound is not tight in any computed case (Lange's ILP values are 22 at t = 3 and 6t + 6 for 9 ≤ t ≤ 51), so Lange's Conjecture 26 remains open. The argument was found by GPT-6.2 Astra (run c0430-r2), refereed and formalized in Lean by Claude Fable 5.2, with assembly finished by Claude Opus 5.5.

**Partly known.** The first case is in the source: t = 3 is Erveš and Žerovnik's Proposition 9, 21 ≤ γ̃_r3(P(18, 3)), and 21 = 6t + 3. For larger t the bound is implied by computation, not proof: Lange's Table 2 (an ILP solver, no certificates published) gives γ̃_3(P(6t, t)) = 6t + 6 for t = 9, 15, …, 51, all above 6t + 3. We found no general proof. Žerovnik's later survey of the family, *On rainbow domination of cubic graphs*, [arXiv:2403.07538v1](https://arxiv.org/abs/2403.07538v1) (March 12, 2024), page 7, Theorem 14, restates only the bounds ck < γ_r3(P(ck, k)) ≤ γ̃_r3(P(ck, k)) ≤ c(k + 1) for k ≡ 3 (mod 6), and Lange (October 2026) recalls the bound 6t < γ̃_3 and the conjecture without a proof (page 20). So every case with t ≤ 51 was known, by proof at t = 3 and by computation above it. We found no earlier proof for all t ≡ 3 (mod 6); no search proves novelty.

**Lean-validated.** The package compiles on GitHub Actions with only the three standard axioms, as one file in the repository's Lean sandbox (run 48683782323; see [Lean](#lean)). The package's own Lake build in `lean.yml` passed on its branch (run 48684837787) and on main after the merge (run 48690578347), with the same audit lines.

**In plain words.** Place facilities of three types on the vertices of a network, at most one per vertex, so that every vertex without a facility has all three types among its neighbours. In a network where every vertex has exactly three neighbours, an empty vertex needs its three neighbours to carry three different types, so at least half of the vertices must hold a facility. The generalized Petersen graph P(6t, t) has 12t vertices, an outer cycle of 6t vertices and an inner part joined to it by 6t spokes, so the minimum is at least 6t. For t ≡ 1 or 5 (mod 6) the minimum is exactly 6t, and for even t it is 6t + 3 (Erveš and Žerovnik). For t ≡ 3 (mod 6) they proved only more than 6t and at most 6t + 6, and conjectured at least 6t + 3. This folder proves at least 6t + 3. The computed values are 22 at t = 3 and 6t + 6 for 9 ≤ t ≤ 51, and Lange conjectures 6t + 6 for every t ≥ 9 in this class; that is still open.

## The statement

Read from the rendered pages. Erveš and Žerovnik write P(6k, k) and use t for the number of colours; Lange and this folder write P(6t, t) with 3 colours.

- Erveš and Žerovnik, page 1: "Given a graph G and a positive integer t, the goal is to assign a subset of the color set {1, 2, ⋯, t} to every vertex of G such that every vertex with the empty set assigned has all t colors in its neighborhood. Such an assignment is called a t-rainbow dominating function (tRD function) of the graph G. The weight of assignment g, a tRDF of a graph G, is the value w(g) = Σ_{v∈V(G)} |g(v)|." Pages 1 and 2: "We also study a special case where vertices are colored by sets with, at most, one color. Such functions are called singleton tRD functions (StRD functions) and the minimal weight obtained when considering only StRD functions is singleton t-rainbow domination number, denoted by γ̃_rt." Page 3: "γ_rt ≤ γ̃_rt."
- Erveš and Žerovnik, page 2: "For n ≥ 3 and k, 1 ≤ k ≤ n − 1, the generalized Petersen graph P(n, k) is a graph on 2n vertices with V(P(n, k)) = {v_i, u_i | 0 ≤ i ≤ n − 1} and E(P(n, k)) = {{u_i, u_{i+1}}, {u_i, v_i}, {v_i, v_{i+k}} | 0 ≤ i ≤ n − 1}." Page 1: "All subscripts in this paper are taken as modulo n."
- Erveš and Žerovnik, page 4, Theorem 2, third case: "If k ≡ 3 (mod 6), then 6k < γ̃_r3(P(6k, k)) ≤ 6k + 6."
- Erveš and Žerovnik, page 9: "Lemma 6. If k > 3, k = 3(mod6) then γ̃_r3(P(6k, k)) ≤ 6k + 6." Then: "For case k = 3, see Proposition 9." Then: "Proposition 7. If k = 3(mod6), then 6k < γ_r3(P(6k, k)) ≤ γ̃_r3(P(6k, k)) ≤ 6k + 6." And: "Proposition 9. 21 ≤ γ̃_r3(P(18, 3)) ≤ 23."
- Erveš and Žerovnik, page 10: "The example P(18, 3) (see Proposition 9) indicates that we may have a stronger lower bound, at least for singleton 3RDF. On the other hand, our construction of a S3RDF for P(18, 3) does not seem to generalize easily. Therefore, we propose the following conjecture." Then: "Conjecture 1. If k = 3 (mod 6), then 6k + 3 ≤ γ̃_r3(P(6k, k)) ≤ 6k + 6."
- Lange, page 2: "A rainbow k-dominating function of a graph G is a function f : V(G) → {∅, {1}, {2}, . . . , {k}} such that, for every vertex v ∈ V(G) with f(v) = ∅, ⋃_{u∈N(v)} f(u) = [k]. The weight of f is w(f) = |{v ∈ V(G) : f(v) ≠ ∅}|." The minimum weight is γ̃_k(G). This is Erveš and Žerovnik's singleton function.
- Lange, page 15: P(6t, t) has vertex set {u_0, …, u_{6t−1}} ∪ {v_0, …, v_{6t−1}} and edge set {u_i u_{i+1}} ∪ {u_i v_i} ∪ {v_i v_{i+t}}, 0 ≤ i ≤ 6t − 1, "with indices taken modulo 6t".
- Lange, page 20: "Moreover, for t ≡ 3 (mod 6) they established 6t < γ̃_3(P(6t, t)) ≤ 6t + 6. For the smallest graph in the latter family they further obtained 21 ≤ γ̃_3(P(18, 3)) ≤ 23. They conjectured that the lower bound for t ≡ 3 (mod 6) can be strengthened to 6t + 3."
- Lange, page 21, Conjecture 26: for every integer t ≥ 2, γ̃_3(P(6t, t)) is 22 if t = 3, 6t if t ≡ 1, 5 (mod 6), 6t + 3 if t ≡ 0, 2, 4 (mod 6), and 6t + 6 if t ≡ 3 (mod 6) and t ≥ 9.
- Lange, page 30, Appendix C, Table 2, the values of γ̃_3(P(6t, t)) for 2 ≤ t ≤ 51 computed with an ILP solver: for t ≡ 3 (mod 6) the values are 22 (t = 3), 60 (t = 9), 96 (t = 15), 132 (t = 21), 168 (t = 27), 204 (t = 33), 240 (t = 39), 276 (t = 45) and 312 (t = 51).

So the open content of Conjecture 1 is the lower bound 6t + 3 for t ≡ 3 (mod 6), t ≥ 9; the upper bound is Proposition 7, by Lemma 6 for k > 3 and Proposition 9 (at most 23) for k = 3. Proposition 9's proof of the lower bound 21 writes out the first of eight cases and states for the other seven "We omit the details"; a SAT check recomputed the value 22 (see [Computations](#computations)).

## The proof

Write n = 6t; t is odd and divisible by 3. Call a vertex empty if f(v) = ∅ and coloured otherwise.

**0. Basic facts.** The graph is cubic. An empty vertex needs three colours from three neighbours, so its neighbours are coloured with three distinct colours, each seen exactly once. Hence the empty vertices form an independent set, and every spoke u_i v_i has at most one empty endpoint. The graph is bipartite because t is odd: X = {u_i : i even} ∪ {v_i : i odd}, Y = the rest. The X-endpoint of spoke i is u_i for i even and v_i for i odd.

**1. Reduction.** Colouring an empty vertex keeps the function valid. So if some valid function had weight at most n + 2, there would be one of weight exactly n + 2 (n + 2 < 2n). Fix such an f. It has n − 2 empty vertices on n spokes, at most one per spoke, so exactly two spokes have both endpoints coloured; let D be the set of their two indices. Every other index i (ordinary) gets the mark X or Y according to which endpoint of spoke i is empty.

**2. Support lemma.** All ordinary indices carry the same mark, except possibly one index c, and then D = {c − 1, c + 1} or D = {c − t, c + t}. In particular one of the two sides contains at most one empty vertex. (This holds for every odd t ≥ 3.)

*Arcs.* For even i the X-endpoint u_i is adjacent to u_{i±1}, the Y-endpoints of spokes i ± 1. For odd i the X-endpoint v_i is adjacent to v_{i±t}, the Y-endpoints of spokes i ± t. Draw arcs i → i ± 1 for even i and i → i ± t for odd i. Two adjacent vertices are not both empty, so there is no arc from an X-marked index to a Y-marked index.

*Squares.* For every i the square Q_i = {i, i+1, i+t, i+t+1} is a directed 4-cycle: i → i+1 → i+1+t → i+t → i for even i, and the reverse for odd i. If Q_i contains no index of D (intact), a mark X on it propagates all the way round, so all four marks are equal. Call two ordinary indices linked if a chain of intact squares, consecutive ones sharing an index, joins them; linked indices have equal marks.

*Bands.* The column of i is i mod t. The band B_j is the set of indices in columns j and j + 1. It consists of six rungs {i, i+1} (i ≡ j mod t), and of the six squares Q_i (i ≡ j mod t), where Q_i is the union of the rungs at i and i + t; cyclically consecutive squares share a rung. (a) If B_j has no index of D, its 12 indices are linked. (b) If B_j has exactly one index d of D, then d lies in one rung and in exactly the two squares of the band containing that rung; the other four squares are intact and consecutive, and their union is the other five rungs. So in a band with at most one index of D, all rungs free of D are linked; call this the class of the band. It contains at least five of the six indices of each of its two columns. (c) If B_j and B_{j+1} each have at most one index of D, their classes each contain at least five of the six indices of column j + 1, so they share an index and coincide.

*Case 1: the two indices d_1, d_2 of D are in different columns c_1 ≠ c_2.* A band contains both only if its columns are {c_1, c_2}; as t ≥ 3 there is at most one such band. The remaining bands form a cyclic sequence with at most one member removed, so by (c) they all have the same class K, and every column lies in one of them. Let i be ordinary. If its column has no index of D, the bands B_{col(i)−1} and B_{col(i)} each contain at most one index of D, and the rungs {i−1, i} and {i, i+1} lie in them; so i ∈ K unless both i − 1 and i + 1 are in D. If its column is c_1 (say), at most one of the columns c_1 ± 1 equals c_2; take a neighbouring column c_1 + ε free of D. The band on columns c_1, c_1 + ε contains exactly one index of D, namely d_1, and the rung {i, i + ε} is free of D, so i ∈ K.

*Case 2: d_1, d_2 are in the same column c.* The bands B_j with j ∉ {c − 1, c} are free of D, there are t − 2 ≥ 1 of them, consecutive ones share a column, and they cover every column except c. So all indices outside column c are linked; call their class K. An ordinary index i of column c lies in the squares Q_i and Q_{i−1}, whose other column-c index is i + t, and in Q_{i−t} and Q_{i−1−t}, whose other column-c index is i − t. If i + t ∉ D then Q_i is intact and links i to i + 1 ∈ K; if i − t ∉ D then Q_{i−t} does. So i ∈ K unless D = {i − t, i + t}.

*At most one exception.* An exceptional index c has D = {c−1, c+1} or D = {c−t, c+t}. Two different indices cannot both be exceptional for the same D: {c−1, c+1} = {c'−1, c'+1} forces c = c' (as 4 ≢ 0), {c−t, c+t} = {c'−t, c'+t} forces c = c' (as 4t ≢ 0), and {c−1, c+1} = {c'−t, c'+t} is impossible (2 ≢ ±2t mod 6t).

**3. The adjacency matrix is injective over F₂.** Claim: if z : V → F₂ has z(a) + z(b) + z(c) = 0 at every vertex, where a, b, c are its neighbours, then z = 0. (This holds whenever 3 | t.)

Put u(i) = z(u_i), w(i) = z(v_i). The equations at u_i and v_i read w(i) = u(i+1) + u(i−1) and u(i) = w(i+t) + w(i−t). With the commuting operators (Rg)(i) = g(i+1) + g(i−1) and (Qg)(i) = g(i+t) + g(i−t) this says w = Ru and u = QRu. In characteristic 2, (Q³g)(i) = g(i+3t) + g(i−3t) + g(i+t) + g(i−t) = (Qg)(i), because i + 3t = i − 3t in ℤ/6t. Hence u = (QR)³u = R³Q³u = R³Qu = R²(RQu) = R²u, that is, u(i) = u(i+2) + u(i−2) for all i. So u(i+2) = u(i) + u(i−2), and iterating, u(i+6) = u(i). As t ≡ 3 (mod 6), u(i+t) = u(i−t), so Qu = 0, u = RQu = 0, and w = Ru = 0.

Consequence: if every vertex has an even number of neighbours in a vertex set S, then S = ∅.

**4. Endgame.** By step 2 one side contains at most one empty vertex. From here on the argument uses only that the graph is bipartite and cubic, so it is symmetric in the two sides: rename them so that X is that side and Y the other. Each side has n vertices. For a colour j let X_j be the set of vertices of X with colour j, and for y ∈ Y let c_j(y) be the number of neighbours of y in X_j. Counting the edges leaving X_j gives Σ_{y ∈ Y} c_j(y) = 3|X_j|, and c_j(y) = 1 for every empty y ∈ Y.

*Case A: no empty vertex in X.* Then Y has n − 2 empty vertices and two coloured ones, y_1 and y_2, and X is fully coloured, so c_1(y_k) + c_2(y_k) + c_3(y_k) = 3. For each j, (n − 2) + c_j(y_1) + c_j(y_2) = 3|X_j|, so c_j(y_1) + c_j(y_2) ≡ 2 (mod 3) since 3 | n; the three sums add up to 6, so each equals 2. Choose j with c_j(y_1) odd (the three values add up to 3); then c_j(y_2) = 2 − c_j(y_1) is odd.

*Case B: exactly one empty vertex x in X.* Then Y has n − 3 empty vertices and three coloured ones; the three neighbours of x are coloured and lie in Y, so they are exactly the coloured vertices of Y. Each neighbour y of x has x and two other neighbours, which lie in X ∖ {x} and are coloured, so c_1(y) + c_2(y) + c_3(y) = 2. For each j, (n − 3) + Σ_{y ∈ N(x)} c_j(y) = 3|X_j|, so r_j = Σ_{y ∈ N(x)} c_j(y) is divisible by 3; r_1 + r_2 + r_3 = 6, so some r_j = 0, that is, c_j(y) = 0 for all y ∈ N(x).

*Conclusion.* In both cases let S be the set of vertices of X whose colour is not j. Every vertex has an even number of neighbours in S: a vertex of X has all its neighbours in Y; an empty vertex of Y sees the three colours once each, two of them different from j; a coloured vertex y of Y has 3 − c_j(y) such neighbours in Case A (even) and 2 − 0 in Case B. By step 3, S = ∅: every coloured vertex of X has colour j. But Y contains an empty vertex (n − 3 ≥ 1), and it needs neighbours of the two other colours in X. Contradiction. ∎

Where the hypothesis is used: bipartiteness (step 0) and the support lemma need t odd, the support lemma also t ≥ 3, step 3 needs 3 | t, and step 4 needs 3 | n. At t = 1 the bound fails: P(6, 1) has a singleton rainbow 3-dominating function of weight 6 (checked in Lean, below).

## Lean

`lean/` is a Lake project on the repository's pin (Lean v4.36.0, Mathlib fc4f59e577fe). **It is full** for the lower bound, stated from the definitions above. The upper bound 6t + 6 and the classical parameter γ_r3 are not in Lean.

**The formal statement** (`RainbowPetersen/Main.lean`, namespace `RainbowPetersen`):

```lean
abbrev Vtx (n : ℕ) := ZMod n × Bool

def Adj (n t : ℕ) (a b : Vtx n) : Prop :=
  (a.2 = false ∧ b.2 = false ∧ (b.1 = a.1 + 1 ∨ a.1 = b.1 + 1)) ∨
  (a.2 ≠ b.2 ∧ a.1 = b.1) ∨
  (a.2 = true ∧ b.2 = true ∧ (b.1 = a.1 + (t : ZMod n) ∨ a.1 = b.1 + (t : ZMod n)))

def IsRDF (n t : ℕ) (f : Vtx n → Option (Fin 3)) : Prop :=
  ∀ v, f v = none → ∀ c : Fin 3, ∃ w, Adj n t v w ∧ f w = some c

theorem singleton_rainbow3_lower_bound (t : ℕ) (ht : t % 6 = 3) (f : Vtx (6 * t) → Option (Fin 3))
    (hf : IsRDF (6 * t) t f) : 6 * t + 3 ≤ Set.ncard {v | f v ≠ none}
```

- Vertices: `Vtx n = ZMod n × Bool`, with `(i, false)` = u_i and `(i, true)` = v_i, so P(6t, t) has 12t vertices.
- Edges (`Adj`): u_i u_{i±1}, u_i v_i (same index, different flag) and v_i v_{i±t}, indices modulo 6t. This is the edge set on page 2 of Erveš and Žerovnik and page 15 of Lange, written symmetrically; the referee's SAT check (below) confirmed that `Adj` gives exactly that edge set for t = 3 and t = 9. There are no loops for t ≡ 3 (mod 6), since 1 ≠ 0 and t ≠ 0 in ℤ/6t.
- Function: `f : Vtx n → Option (Fin 3)`, with `none` = ∅ and `some c` = {c + 1}, so f takes values in {∅, {1}, {2}, {3}}: Erveš and Žerovnik's singleton functions and Lange's rainbow 3-dominating functions.
- Condition (`IsRDF`): every vertex v with f v = none has, for every colour c, a neighbour w with f w = some c. This is ⋃_{u ∈ N(v)} f(u) = [3] over the open neighbourhood.
- Weight: `Set.ncard {v | f v ≠ none}`, the number of coloured vertices. The vertex type is finite, so this is its cardinality.
- The theorem quantifies over every such f, so it says γ̃_r3(P(6t, t)) ≥ 6t + 3. It includes t = 3.
- `bound_fails_at_t1` (`RainbowPetersen/Sanity.lean`) exhibits a function on P(6, 1) of weight 6 that satisfies `IsRDF 6 1`, so the definitions admit a valid function of weight below 6t + 3 at t = 1, and the theorem does not hold for a trivial reason such as an empty or unsatisfiable `IsRDF`.

**The theorems** (namespace `RainbowPetersen`).

| File | Theorem | What it proves |
|---|---|---|
| `Main.lean` | `valid_of_isRDF` | step 0: `IsRDF` in the form of the three neighbour maps |
| | `pad` | step 1: a valid function of weight at most 6t + 2 can be padded to one of weight exactly 6t + 2 |
| | `support_core`, `support` | step 2: one side of the bipartition holds at most one empty vertex |
| | `kernel` | step 3: the adjacency matrix of P(6t, t) is injective over F₂ when t % 6 = 3 |
| | `endgame` | step 4, for any finite cubic bipartite graph given by three neighbour maps, with 2N vertices, 3 ∣ N and N ≥ 6 |
| | `singleton_rainbow3_lower_bound` | the bound 6t + 3 |
| `Sanity.lean` | `f61_rdf`, `f61_weight`, `bound_fails_at_t1` | a valid function of weight 6 on P(6, 1) |

**Audit.** `RainbowPetersen/Audit.lean` fails the build on `sorryAx` or on any axiom other than the standard three. No proof uses `native_decide` or `bv_decide`. Its output on GitHub Actions (December 10, 2026), compiling the three modules `Main`, `Sanity` and `Audit` concatenated in import order as one file, each in its own section, in the repository's Lean sandbox (Lean and Mathlib v4.36.0, run 48683782323, exit 0, with one deprecation warning for `Set.toFinset_setOf` in `Sanity`):

```
RainbowPetersen.endgame depends on: [propext, Classical.choice, Quot.sound]
RainbowPetersen.kernel depends on: [propext, Classical.choice, Quot.sound]
RainbowPetersen.support_core depends on: [propext, Classical.choice, Quot.sound]
RainbowPetersen.support depends on: [propext, Classical.choice, Quot.sound]
RainbowPetersen.valid_of_isRDF depends on: [propext, Quot.sound]
RainbowPetersen.pad depends on: [propext, Classical.choice, Quot.sound]
RainbowPetersen.singleton_rainbow3_lower_bound depends on: [propext, Classical.choice, Quot.sound]
RainbowPetersen.f61_rdf depends on: [propext, Classical.choice, Quot.sound]
RainbowPetersen.f61_weight depends on: [propext, Classical.choice, Quot.sound]
RainbowPetersen.bound_fails_at_t1 depends on: [propext, Classical.choice, Quot.sound]
[exit 0]
```

The package's own Lake build in `lean.yml` passed on its branch (run 48684837787) and on main after the merge (run 48690578347), with the same audit lines. Before the theorem was renamed and the file split into modules, the same proof text compiled as one file in run 48680996323 (exit 0, standard axioms), and again in a recompile by the referee in run 48682128387 (exit 0, standard axioms); the check at t = 1 compiled separately in run 48658133827 (exit 0, standard axioms).

**Planted defect.** The same file with the conclusion of `singleton_rainbow3_lower_bound` raised to 6t + 4, and nothing else changed, was compiled in the same sandbox and failed, as it should (run 48683829827, exit 1). Lean rejects the step of the main theorem that turns the negated conclusion into "weight at most 6t + 2", the hypothesis of `pad` ("omega could not prove the goal"), since the negation of 6t + 4 ≤ weight leaves weight 6t + 3 possible; the audit then fails on the main theorem only:

```
Submitted.lean:1698:0: error: RainbowPetersen.singleton_rainbow3_lower_bound depends on sorryAx, which is not one of propext, Classical.choice, Quot.sound
```

The other nine audited theorems keep their axioms as above.

The altered statement is not known to be false: 6t + 4 holds in every computed case (22 at t = 3 and 6t + 6 for 9 ≤ t ≤ 51). The failure shows only that this proof does not give 6t + 4. The same change to the file before the rename also failed (run 48680996578, exit 1, `omega could not prove the goal` at the same step).

## Computations

Python scripts on GitHub Actions, supporting evidence and not part of the proof; the scripts are not in the repository.

- **Support lemma** (run 48654529441). For odd t from 3 to 27 and t = 33, 39, 45, and every set D of two indices (the first in {0, 1}, by the symmetry i ↦ i + 2), the arc digraph with D removed has a strongly connected component missing at most one remaining index, and every square is a directed 4-cycle. The only exceptions, with one index missing, are D = {c ± 1} and D = {c ± t}.
- **F₂ rank** (run 48654529525). The adjacency matrix of P(6t, t) over F₂ has full rank exactly when 3 divides t, for t = 2, …, 120.
- **Small values by a SAT check** (run 48654529645). The minimum weights for t = 2, 3, 4 and 5 are 15, 22, 27 and 30, matching Lange's Table 2; at t = 9 no function has weight at most 56.
- **Referee's SAT check** (run 48681967229). On P(18, 3), with the edge set checked equal to `Adj`: no function of weight at most 21, and one of weight 22, verified. On P(54, 9): no function of weight at most 59, and one of weight 60, verified. These agree with Lange's values 22 and 60 and with Proposition 9's lower bound 21.

## What is not claimed

- **Not the upper bound.** γ̃_r3(P(6t, t)) ≤ 6t + 6 is Erveš and Žerovnik's Proposition 7 (Lemma 6 for t > 3, Proposition 9 for t = 3). It is not reproved here and not in Lean.
- **Not the exact value.** The bound 6t + 3 is not attained in any computed case, and Lange's Conjecture 26 (6t + 6 for t ≡ 3 (mod 6), t ≥ 9) remains open. Together with Proposition 7 the result gives 6t + 3 ≤ γ̃_r3(P(6t, t)) ≤ 6t + 6.
- **Not the classical parameter.** The classical γ_r3, where a vertex may receive any subset of the colours, is not addressed; for it 6t < γ_r3(P(6t, t)) ≤ 6t + 6 is the best bound we found in the literature.
- **Not a new technique.** The argument combines a colour count on the two sides of the bipartition, a connectivity argument on the spokes and the injectivity of the adjacency matrix over F₂; no new method is claimed.
- **Not refereed.** The proof was checked by one referee and by Lean, not by peer review.

## Prior work checked (December 10, 2026)

No record was found that proves 6t + 3 ≤ γ̃_r3(P(6t, t)) for all t ≡ 3 (mod 6). The case t = 3 is Erveš and Žerovnik's Proposition 9, and the cases 9 ≤ t ≤ 51 follow from Lange's computed values; both are credited above. No search proves novelty.

- **The source and the restatement.** Erveš and Žerovnik's paper was read in full. Lange's arXiv:2610.06906 has one version (v1); its general bounds (γ̃_3 ≥ n/2, and n − α(G), which is 6t for the bipartite P(6t, t)) give nothing above 6t, and only its Section 6.2 and Appendix C bear on this case, as computation and conjecture.
- **Later work by the authors.** D. Rupnik Poklukar and J. Žerovnik, *On Three-Rainbow Domination of Generalized Petersen Graphs P(ck, k)*, Symmetry 14 (2022) 2086 ([doi:10.3390/sym14102086](https://doi.org/10.3390/sym14102086)), read in full, gives ck < γ_r3 ≤ γ̃_r3 ≤ c(k + 1) for c ≡ 0 (mod 6), k ≡ 3 (mod 6), with no stronger lower bound. Žerovnik's arXiv:2403.07538v1 (Discrete Appl. Math. 2024) restates that bound as its Theorem 14 and otherwise treats 4- and 5-rainbow domination. The OpenAlex lists of works by both authors since 2022, and the ten works OpenAlex lists as citing the source (among them Žerovnik on cylindrical graphs, Mathematics 14 (2026) 2917, and Kuzman, arXiv:2410.10662), were read by title or abstract: none treats this case. arXiv searches for rainbow domination of Petersen graphs since 2021 return only arXiv:2610.06906, arXiv:2410.10662 and arXiv:2403.07538.
- **AI-result records and repositories.** GitHub issue, pull request and code searches for the arXiv identifier, the DOI, the authors' names, "rainbow domination", "3-rainbow", "P(6t,t)" and "P(6k,k)" in the-omega-institute/trureturing, lefttosolve2/open-math-agents, 1337isnot1337/solved-conjectures, beatarxiv/beatarxiv and other repositories that record AI results, and the repository names of the lean4human organization, found nothing on this statement; the many hits for "rainbow" and "Petersen" concern other problems, and only the first 15 to 30 titles of those broad searches were read. Javiops/open-lemma lists Lange's Conjecture 26 as open. lefttosolve.com and the Nullius Labs results log have nothing on it.
- **Data repositories.** DataCite, Zenodo and figshare searches for rainbow domination of Petersen graphs, the identifiers and the authors found nothing on this case.
- **Not checked.** MDPI's own list of citing works (OpenAlex lists 10 citers and Crossref 6), a 2026 Slovenian thesis found by title only, and Lange's ILP code, which is published separately and was not fetched.

## Credit

The conjecture is Rija Erveš and Janez Žerovnik's, and so is the case t = 3 (their Proposition 9) and the upper bound 6t + 6. The values for 9 ≤ t ≤ 51 and Conjecture 26 are Piotr Lange's. The argument was found by GPT-6.2 Astra (OpenAI) in run c0430-r2 of the cited-open-conjectures experiment ([run record](https://github.com/incrediblecrab/armchair-mathematics/tree/cited-open-conjectures/results/cited-open-conjectures/targets/c0430-r2)); run c0430-r1 found the same three steps with a different proof of the support lemma ([run record](https://github.com/incrediblecrab/armchair-mathematics/tree/cited-open-conjectures/results/cited-open-conjectures/targets/c0430-r1)). The proof was refereed and formalized in Lean by Claude Fable 5.2 (Anthropic), who found no error, checked which version of the parameter the conjecture uses, rewrote the support lemma without parity (squares and bands) with its exceptional configurations made explicit, gave the elementary proof of the F₂ injectivity (shift operators, no field extension) and the one parity vector that closes both final cases, and ran the earlier replays; the assembly of the Lean file was finished by Claude Opus 5.5 (Anthropic). The statement review, including the independent SAT recomputation of the exact values at t = 3 and t = 9, and the prior-work search were made by Claude Opus 5.5 (Anthropic) on December 10, 2026. The folder was assembled with Claude Opus 5.5 (Anthropic). Not refereed.
