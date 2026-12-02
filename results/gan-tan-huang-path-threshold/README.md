# A path threshold for connected graphs with many high-degree vertices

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

The statement as printed also fails in a degenerate way for k = 5 and 6. There ⌊(k−3)/4⌋ = 0 and the threshold is just 2, so K_{2,5} (n = 7, d = k = 5) already fails: it has two vertices of degree 5, and its longest path has 5 vertices, not 6. The authors probably did not intend that range, since their motivation, Question 1.6, was disproved for k ≥ 7. The witnesses above are the first in this complete bipartite family with ⌊(k−3)/4⌋ ≥ 1. For k = 7 and 8, the members K_{⌊(k−1)/2⌋, k} and K_{⌊(k−1)/2⌋, k+1} stay below the threshold. We did not search k = 7 or 8 beyond that.

**How close this is to known work.** The threshold in Conjecture 1.7 is exactly the lower bound for connected graphs that Binlong Li, Jie Ma and Bo Ning prove in Proposition 5.2 of [arXiv:2102.04367](https://arxiv.org/abs/2102.04367). They built it for large n, and the conjecture proposes that it is tight for every n > d ≥ k. The witnesses here live in the small range d < n < 2d. There the graph K_{⌊(k−1)/2⌋} joined to an independent set, which is the extremal graph H_{d,k} of the same paper, and its bipartite relative K_{⌊(k−1)/2⌋, n−⌊(k−1)/2⌋} have ⌊(k−1)/2⌋ high-degree vertices and no P_{k+1}. That count is more than the conjecture allows. So the counterexample follows quickly from known constructions, and the conjecture was probably meant for large n. What is new here is only the observation that the statement as printed is false.

## How it was checked

`src/final_check.py` uses only the Python standard library.

- **Threshold.** Computed with exact fractions, and again as an integer inequality after clearing denominators. The two agree on a grid of parameters.
- **Longest path.** Found by exhaustive search over all simple paths for K_{4,9} and K_{4,10}. It is bounded for every member of the family by the bipartite alternation argument, which the gate checks applies, and a path of exactly that length is exhibited.
- **Planted defects.** An extra edge inside the large side of K_{4,9} creates a P_10, and the search finds it. θ₊ = 3 fails the threshold.

Gate output on GitHub Actions (December 2, 2026): 15 of 15 checks passed.

## What is not claimed

Nothing is claimed about the paper's main result, Theorem 1.8 on cycles, which this does not touch. We also make no claim about a corrected path threshold. The family was checked for k = 9 to 29 only, although the same counting plainly extends further. Every witness has n < 2d, and nothing is claimed for graphs with many more vertices than d.

K_{4,9} also meets the threshold of the earlier Question 1.6 of Paul Erdős, Ralph Faudree, Richard Schelp and Miklós Simonovits. The paper reports that Binlong Li, Jie Ma and Bo Ning already disproved that question for all k ≥ 7, so that part is not new.

## Prior work checked (December 2, 2026)

- arXiv lists only v1 of 2611.22824 (November 17, 2026).
- lefttosolve.com has no page for arxiv-2611.22824.
- lefttosolve2/open-math-agents has no pull request, issue or file mentioning the id.
- A web search for the conjecture with "counterexample" found nothing beyond the paper and the earlier paper of Li, Ma and Ning, [arXiv:2102.04367](https://arxiv.org/abs/2102.04367).

## Credit

Conjecture 1.7 and the definitions are those of Zhiyong Gan, Zhiliang Tan and Yi Huang.

Found by the arXiv sweep (../arxiv-sweeps/) and checked by hand; not refereed.
