# Partly known: a path threshold for connected graphs with many high-degree vertices fails for every k ≥ 4

**Witness:** K₄,₉ with n = 13 and d = k = 9: θ₊ = 4 ≥ 254/73, the threshold, yet its longest path has 9 vertices, so there is no P₁₀.

**Partly known.** The conjecture was refuted before we found a counterexample. [Pull request #32010 of the-omega-institute/trureturing](https://github.com/the-omega-institute/trureturing/pull/32010), merged November 20, 2026, twelve days before our first counterexample, refutes it with a 24-vertex witness at k = d = 8, proved in Lean, and gives a paper proof for the family k = d = 4t, n = 16t − 8 (t ≥ 2). The readout of [tangle-network/agent-eval](https://github.com/tangle-network/agent-eval/tree/main/benchmarks/claim-screen/2026-11-29/readout), recorded November 29, 2026, gives failures at k = d ∈ {4, 5, 6}, built from the extremal graphs of Li, Ma and Ning. What we found no earlier record of, as of December 2, 2026: failures for k = 7 and for every k ≥ 9 not divisible by 4, and a Lean proof for every k ≥ 4. The other half, that the conjecture holds for k ≤ 3, is easy, and Lean proves it too. So for positive k the conjecture holds exactly when k ≤ 3.

**In plain words:** A recent paper guesses a rule: if a connected network has enough well-connected hubs, it must contain a long chain of distinct nodes. A computer check finds a small network that has enough hubs but no long enough chain. It is four hubs, each linked to the same nine other nodes. So the rule is false as stated.

## The statement

From Zhiyong Gan, Zhiliang Tan and Yi Huang, *An extremal question of Erdős et al. on cycles*, [arXiv:2611.22824v1](https://arxiv.org/abs/2611.22824v1). The text below is quoted from the rendered pages.

Page 3: "**Conjecture 1.7.** *Let n, d, k be positive integers with k ≤ d < n and G be a connected n-vertex graph. If*

θ₊^G ≥ ⌊(k−3)/4⌋ · (n−1)/d + (1 − (1/d)⌊(k−3)/4⌋) · (n−1)⌊(k−3)/4⌋ / (⌊(k−3)/4⌋ + d(d−1)) + 2,

*then G contains a path P_{k+1}.*"

Page 4, Definition 2.1: a vertex is high-degree "if deg_G(v) ≥ d" and "θ₊^G = |D₊^G|", the number of high-degree vertices. Definition 2.2: "P_m is a path on m vertices."

## The witness and certificate

**G = K_{4,9}, with n = 13 and d = k = 9.** The four vertices on the small side have degree 9 ≥ d, and the nine on the large side have degree 4. So θ₊ = 4, and m = ⌊(9−3)/4⌋ = 1.

The threshold is 12/9 + (8/9)·(12/73) + 2 = **254/73 ≈ 3.479 ≤ 4**. The graph is connected, and 9 ≤ 9 < 13.

Every path in a bipartite graph alternates sides, so a path in K_{4,9} has at most 2·4 + 1 = **9 vertices**. There is no P_10.

The failure is not confined to k = d. For every k from 9 to 29, the graph K_{⌊(k−1)/2⌋, k+1} with d = k+1 meets the hypothesis and has no P_{k+1}, because its longest path has 2⌊(k−1)/2⌋ + 1 ≤ k vertices. The first of these is K_{4,10} at k = 9: θ₊ = 4 and the threshold is 24/7.

The statement as printed also fails in a degenerate way for k = 5 and 6. There ⌊(k−3)/4⌋ = 0 and the threshold is just 2, so K_{2,5} (n = 7, d = k = 5) already fails: it has two vertices of degree 5, and its longest path has 5 vertices, not 6. The authors probably did not intend that range, since their motivation, Question 1.6, was disproved for k ≥ 7. No complete bipartite graph works for k = 7 or 8; other graphs do (next section).

## Exactly which k: false for every k ≥ 4, true for k ≤ 3

Write m = ⌊(k−3)/4⌋. For all admissible n, d, k the threshold equals 2 + m·d·(n−1)/(d² − d + m). For k ≥ 3, m ≥ 0 and d² − d + m > 0, so θ₊ meets it exactly when (θ₊ − 2)(d² − d + m) ≥ m·d·(n−1). For k ≤ 2, m = −1 (the floor of −1/2 or −1/4). At k = d = 1 the denominator d² − d + m is −1, so clearing it would reverse the inequality; there the threshold is n + 1, above θ₊, so the hypothesis never holds. For k ≤ 2 and d ≥ 2 the denominator is d² − d − 1 ≥ 1, so only k = d = 1 makes it negative. It is never 0 for admissible n, d, k. None of this matters for k ≤ 2: the proof below never uses the threshold, and the conclusion holds for every connected graph with n > d ≥ k. Equality already refutes the conjecture, whose hypothesis is "≥".

- **k ≥ 9, every d ≥ k** [written, Lean]: K_{a,d} with a = ⌊(k−1)/2⌋ and n = a + d. Here θ₊ = a, and every path has at most 2a + 1 ≤ k vertices because the sides alternate. The inequality reduces to Δ = (a−2−m)(d²−d) − m(a(d−1)+2) > 0, checked by residue of k mod 4. For k ≡ 1, 2 (mod 4), a = 2m+2 and Δ = m(d−2m−3)d + 2m². For k ≡ 3, 0 (mod 4), a = 2m+1 with m ≥ 2, and Δ = (m−1)(d−4m−3)d + (2m+1)(m−2)d + m(2m−1). Both are positive because d ≥ k.
- **k = 7, 8** [written; Lean for t = d = 7 and t = d = 8]: K_{2,t} with d − 2 pendant leaves on each of the t vertices, t ≥ d. Then θ₊ = t + 2 and n = 2 + t(d−1). A leaf can only end a path and K_{2,t} has paths of at most 5 vertices, so every path has at most 7 vertices. With m = 1 the inequality is t ≥ d. The smallest instance is k = d = 7, t = 7, n = 44, with θ₊ = B = 9. Lean checks this instance for k = 7, and t = d = 8 (n = 58, θ₊ = B = 10) for k = 8. For k = 8 there is also a 14-vertex witness (d = 8) [written; computation, not in Lean]: a triangle joined to 6 independent vertices, one of which carries 5 pendant leaves. It has θ₊ = 4 > 218/57 and paths of at most 8 vertices.
- **k = 4, 5, 6** [written, Lean]: the double star, two adjacent centres each with d − 1 leaves (n = 2d). It has θ₊ = 2 equal to the threshold 2 and paths of at most 4 vertices. Lean checks the double star for k = 4 (d = 4, n = 8) and K_{2,k} for k = 5, 6.
- **k = 1, 2, 3: the conjecture holds** [written, Lean]. For k = 1, n > d ≥ 1 gives n ≥ 2, and a path between two distinct vertices of a connected graph has at least one edge, which is a P₂. For k = 2, n > d ≥ 2 gives n ≥ 3, so n = 2 never arises. Take paths from vertex 0 to vertices 1 and 2. If either has at least two edges, its first two are a P₃. Otherwise 0 is adjacent to both, and 1, 0, 2 is a P₃. For k = 3, m = 0 and the threshold is exactly 2, so the hypothesis gives two distinct vertices u and v of degree at least d ≥ 3. Take a path from u to v. If it has at least three edges, its first three are a P₄. If it has one or two, it can be lengthened at one end or both: an end of degree at least 3 on a path with at most two edges has a neighbour off the path.

An exact SAT search (`src/sat_search.py` and `src/sat_search_long.py`, run on sandbox.yml with python-sat; outputs in `results/`) found the largest θ₊ over all connected P_{k+1}-free graphs for small cases [computation; not rerun by the gate, which takes too long for CI]. For k = d = 7 and every n ≤ 14, no counterexample exists. Whether one exists for 15 ≤ n ≤ 43 is open. For k = d = 8 the smallest counterexample has n = 14, and for k = d = 9 it has n = 10 (K₄ joined to 6 independent vertices).

## Lean

`lean/` is a Lake project on the repository's pin (Lean v4.36.0, Mathlib fc4f59e577fe). `GanTanHuang/General.lean` states Conjecture 1.7 as a `Prop`: a `SimpleGraph` on `Fin n`, `Connected`, θ₊ as the number of vertices with `degree ≥ d`, the threshold over ℚ with the floor as printed, and a path on k+1 vertices as a `Walk` with `IsPath` and `length = k`. It proves:

- `not_conjecture17At`: the conjecture fails for every k ≥ 9.
- `counterexample_all_d`: K_{⌊(k−1)/2⌋, d} works for every d ≥ k.
- `not_conjecture17At_of`: the conjecture fails for every k ≥ 4 except 7 and 8.
- `not_conjecture17`: the conjecture is false.

`GanTanHuang/K78.lean` adds k = 7 and 8 with the same `Conjecture17At`. Its graph `KL t n` is K_{2,t} on `Fin n` with pendant leaves: hubs 0 and 1, middles 2 to t+1, and every later vertex a leaf on one middle. θ₊ is computed by `decide +kernel`. The path bound is proved for every t and n: a leaf has one neighbour, so it cannot sit inside a path, and inside a path the hubs and middles alternate, so a path on 8 vertices would need three distinct hubs. It proves:

- `not_conjecture17At_7`: KL 7 44 (d = 7, θ₊ = 9 = threshold) has no path on 8 vertices.
- `not_conjecture17At_8`: KL 8 58 (d = 8, θ₊ = 10 = threshold) has no path on 9 vertices.
- `not_conjecture17At_ge4`: the conjecture fails for every k ≥ 4.

`GanTanHuang/K123.lean` proves the other half with the same `Conjecture17At`, for all n and d, by the argument in the k = 1, 2, 3 bullet above. Two general lemmas carry it: a path with at least j edges begins with a path of exactly j edges (`exists_path_length_of_le`), and a path from u with fewer edges than the degree of u extends at u by one edge (`extend_path`). The threshold is used only for k = 3, through `bound_m0` (threshold 2). It proves:

- `conjecture17At_1`, `conjecture17At_2`, `conjecture17At_3`: the conjecture holds for k = 1, 2, 3.
- `conjecture17At_le3`: it holds for every k with 0 < k ≤ 3.
- `conjecture17At_iff`: for every k > 0, `Conjecture17At k ↔ k ≤ 3`.

`GanTanHuang/K49.lean` checks K_{4,9} on its own. `GanTanHuang/Audit.lean` fails the build if any of these theorems depends on `sorryAx` or on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. All of them use exactly those three. The 14-vertex witness for k = 8 is not formalised.

Output of the audit in the repository's Lean build on main (`lean.yml`, GitHub Actions run 46967257348, December 2, 2026):

```
GanTanHuang17.not_conjecture17At depends on: [propext, Classical.choice, Quot.sound]
GanTanHuang17.counterexample_all_d depends on: [propext, Classical.choice, Quot.sound]
GanTanHuang17.not_conjecture17At_4 depends on: [propext, Classical.choice, Quot.sound]
GanTanHuang17.not_conjecture17At_5_6 depends on: [propext, Classical.choice, Quot.sound]
GanTanHuang17.not_conjecture17At_of depends on: [propext, Classical.choice, Quot.sound]
GanTanHuang17.not_conjecture17 depends on: [propext, Classical.choice, Quot.sound]
K49Check.not_conjecture17 depends on: [propext, Classical.choice, Quot.sound]
GanTanHuang17.not_conjecture17At_7 depends on: [propext, Classical.choice, Quot.sound]
GanTanHuang17.not_conjecture17At_8 depends on: [propext, Classical.choice, Quot.sound]
GanTanHuang17.not_conjecture17At_ge4 depends on: [propext, Classical.choice, Quot.sound]
```

The k ≤ 3 theorems have not yet been built by `lean.yml` as a module. They were checked as one file holding `General.lean`, `K49.lean`, `K78.lean`, `K123.lean` and `Audit.lean`, with all fifteen audit lines, compiled on the same pin (Lean v4.33.1, Mathlib 0df444a360ea) by `lean-sandbox.yml`, GitHub Actions run 47118687925, December 3, 2026. It exited 0. The ten lines above came out unchanged, and the new lines were:

```
GanTanHuang17.conjecture17At_1 depends on: [propext, Classical.choice, Quot.sound]
GanTanHuang17.conjecture17At_2 depends on: [propext, Classical.choice, Quot.sound]
GanTanHuang17.conjecture17At_3 depends on: [propext, Classical.choice, Quot.sound]
GanTanHuang17.conjecture17At_le3 depends on: [propext, Classical.choice, Quot.sound]
GanTanHuang17.conjecture17At_iff depends on: [propext, Classical.choice, Quot.sound]
```

**How close this is to known work.** The threshold in Conjecture 1.7 is exactly the lower bound for connected graphs that Binlong Li, Jie Ma and Bo Ning prove in Proposition 5.2 of [arXiv:2102.04367](https://arxiv.org/abs/2102.04367). They built it for large n, and the conjecture proposes that it is tight for every n > d ≥ k. The witnesses here live in the small range d < n < 2d. There the graph K_{⌊(k−1)/2⌋} joined to an independent set, which is the extremal graph H_{d,k} of the same paper, and its bipartite relative K_{⌊(k−1)/2⌋, n−⌊(k−1)/2⌋} have ⌊(k−1)/2⌋ high-degree vertices and no P_{k+1}. That count is more than the conjecture allows. So the counterexample follows quickly from known constructions, and the conjecture was probably meant for large n. The k = 7, 8 witnesses below are different: there n can be as large as we like (n = 2 + t(d−1) for every t ≥ d). So for those k the failure is not confined to small n.

## How it was checked

`src/final_check.py` uses only the Python standard library.

- **Threshold.** Computed with exact fractions, and again as an integer inequality after clearing denominators. The two agree on a grid of parameters.
- **Longest path.** Found by exhaustive search over all simple paths for K_{4,9} and K_{4,10}. It is bounded for every member of the family by the bipartite alternation argument, which the gate checks applies, and a path of exactly that length is exhibited.
- **Planted defects.** An extra edge inside the large side of K_{4,9} creates a P_10, and the search finds it. θ₊ = 3 fails the threshold.

Gate output on GitHub Actions (December 2, 2026): 15 of 15 checks passed.

## What is not claimed

Nothing is claimed about the paper's main result, Theorem 1.8 on cycles, which this does not touch. We make no claim about a corrected path threshold. The constructions above do show two things any corrected threshold must satisfy. Its constant must exceed ⌊(k−1)/2⌋. Its growth in n must be at least 1/d for k = 5, 6 and at least 1/(d−1) for k = 7, 8, both faster than the paper's. So neither the constant nor the slope can be fixed alone. The Python gate checks k = 9 to 29; the written proof and the Lean proof cover every k ≥ 9.

K_{4,9} also meets the threshold of the earlier Question 1.6 of Paul Erdős, Ralph Faudree, Richard Schelp and Miklós Simonovits. The paper reports that Binlong Li, Jie Ma and Bo Ning already disproved that question for all k ≥ 7, so that part is not new.

## Prior work checked (December 2, 2026)

- arXiv lists only v1 of 2611.22824 (November 17, 2026).
- lefttosolve.com has no page for arxiv-2611.22824.
- lefttosolve2/open-math-agents has no pull request, issue or file mentioning the id.
- the-omega-institute/trureturing [pull request #32010](https://github.com/the-omega-institute/trureturing/pull/32010) (merged November 20, 2026; preregistered as issue #31996): a 24-vertex witness at k = d = 8, a clique on six vertices with three private leaves at each, with a Lean proof, and a paper proof for k = d = 4t, n = 16t − 8 for every t ≥ 2. Credited at the top.
- The readout of [tangle-network/agent-eval](https://github.com/tangle-network/agent-eval/tree/main/benchmarks/claim-screen/2026-11-29/readout) (November 29, 2026) records the failure at k = d ∈ {4, 5, 6} as a correct counterexample that failed its novelty check, because the graphs are the published extremal graphs of Li, Ma and Ning. Credited at the top.
- A web search for the conjecture with "counterexample" found nothing beyond the paper and the earlier paper of Li, Ma and Ning, [arXiv:2102.04367](https://arxiv.org/abs/2102.04367).

## Credit

Conjecture 1.7 and the definitions are those of Zhiyong Gan, Zhiliang Tan and Yi Huang.

Found by the arXiv sweep (../arxiv-sweeps/) and checked by hand; not refereed.
