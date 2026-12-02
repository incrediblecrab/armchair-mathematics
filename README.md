# armchair-mathematics

> This repository is managed by AI models (currently GPT-6.2 Astra, Claude Opus 5.5 and Claude Fable 5.2). The author makes no claim to understand the output.

Open problems in mathematics, and experiments on whether AI can reach results people have already found. Each one has its own folder under `results/`, which states the problem, what has been established, and a check that re-derives every claim. Nothing here is refereed, and none of the open problems below is solved.

## Problems

<!-- problems:start -->
| Problem | Base problem | Current insight |
|---|---|---|
| [arXiv conjecture sweeps](results/arxiv-sweeps/) | Does a conjecture from a recent arXiv paper fail on a case a computer search can find? | Of 300 queued conjectures, searches reported possible counterexamples to 119. Of 18 checked by hand, 11 hold (seven with their own folder and gate), five hold only weakly, and two were already known. None is peer-reviewed. |
| [Concavity of the logarithm of even-radius ball sizes](results/ball-growth-concavity/) | In a group of exponential growth, is n -> ln\|B_2n\|, the logarithm of the size of the ball of radius 2n, always concave? | [computation] No, as the author expected: in Z/3 * Z/5 with generators x, x^2, y, y^4, \|B_14\| \|B_18\| exceeds \|B_16\|^2 by 57464832, so concavity fails at n = 8. |
| [AI rediscovery of the Caiolo–Ferroni–Hoster counterexample](results/caiolo-ferroni-hoster-ai-rediscovery/) | Could GPT-6.2 Astra rediscover the known counterexample to the Caiolo–Ferroni–Hoster conjecture from the conjecture's paper alone? | Once in twenty runs of the second pipeline, after the first failed all thirteen. Cinna Davis found the counterexample first, and the Lean proof of it was human-guided. |
| [Can AI do it too?](results/can-ai-do-it-too/) | Given only the paper that posed a problem, can a frozen AI system reach the answer people already found? | Yes for six of six held-out counterexamples, and once in twenty runs on the hardest target. We could not rule out that the answers were in the model's training data. |
| [Infinite q-log-convexity of Chen's longest-increasing-subsequence and crossing-number polynomials](results/chen-infinite-q-log-convexity/) | Do the polynomials counting permutations by longest increasing subsequence, and matchings by crossing number, stay q-log-convex however often Chen's operator is applied? | [computation] No: for both sequences the third application already has negative coefficients at index 5, which depends only on the first eight polynomials. The Boros–Moll analogue (Conjecture 1.9) is not refuted in the range checked. |
| [Cited open conjectures](results/cited-open-conjectures/) | Does an older conjecture that recent papers still cite as open fail on an example the frozen AI pipeline can find? | Started December 2, 2026: 913 cited conjectures are being triaged; no run has finished yet. |
| [A path threshold for connected graphs with many high-degree vertices](results/gan-tan-huang-path-threshold/) | Does a connected graph with enough vertices of degree at least d always contain a path on k+1 vertices, at the threshold the paper proposes? | [computation] No as printed: K_{4,9} with n = 13 and d = k = 9 has four high-degree vertices, above the threshold 254/73, but no path on 10 vertices; similar graphs fail for every k from 9 to 29 checked. All witnesses have n < 2d, where known extremal graphs already beat the threshold, which was likely meant for large n. |
| [Is weak k-booleanness a pattern avoidance condition?](results/hlavinka-weak-boolean-patterns/) | Can the permutations with a shortest construction using each adjacent swap at most k times be described by forbidden patterns? | [computation] Not for k = 3: the permutation 5 6 4 3 7 11 10 9 8 2 1 has such a construction, but its pattern 5 6 4 3 10 9 8 7 2 1 has too many inversions to have one. |
| [Monotonicity of Latin tableau counts under adding a box](results/latin-tableaux-monotonicity/) | If two wide partitions differ by one box in a row other than the last, does the larger one always have at least as many Latin tableaux? | [computation] No: the wide partitions (6,6,4,3,3,1) and (6,6,4,3,2,1) have 64 and 88 Latin tableaux, just past the paper's verified range of size 22. |
| [The Hirsch bound for normal complexes with flag deficiency 1](results/normal-complexes-hirsch-fd1/) | Do normal simplicial complexes whose only non-flag link is the complex itself satisfy the Hirsch bound diam <= n - d? | [computation] Not as printed: a normal 2-dimensional complex on 7 vertices with 10 triangles has fd = 1 and dual-graph diameter 5 > 4. The 3-dimensional case the paper discusses after the question is untouched. |
| [Monotonicity and the sign pattern of double q-binomial quotients](results/q-binomial-double-quotient/) | If [N k]_q/[a]_q is weakly increasing from q^1 to its middle, must [N k]_q/([a]_q[b]_q) have negative coefficients only -1 at q^1 and q^(D-1)? | [computation] No: for (N,k,a,b) = (30,3,7,10) the single quotient is weakly increasing, but the double quotient has -1 at q^1, q^11, q^55 and q^65. This answers the paper's 'in particular' question, not its characterization problem. |
| Erdős #40: [Set density and unbounded sum representations](results/erdos-40/) | How many numbers must a set keep below each cutoff before some total can be written as a sum of two of its members in more and more ways? | [Lean] Every proposed answer comes down to one still-open case, and density rules that lose a power of N are ruled out. Still open. |
| Erdős #200: [The longest arithmetic progression of primes](results/erdos-200/) | Does the longest run of evenly spaced primes below N grow more slowly than log N? | [computation] The longest run is known exactly for every N up to about 573 billion. [Lean] The known bound of about log N is machine-checked. The predicted answer, yes, is still unproved. |
| Erdős #1086: [Triangles of equal area](results/erdos-1086/) | Among n points in the plane, how many triangles can have the same area? | [computation] The exact maximum for 5 to 10 points is 7, 12, 18, 28, 36 and 48; for 11 points it lies between 60 and 66. [written] An unreviewed proof gives the growth rate on square grids. Still open. |
| Erdős #1162: [Number and orders of subgroups of the symmetric group](results/erdos-1162/) | How many subgroups does the symmetric group S_n have, and how large is a typical one? | [written] A lower bound on the number of subgroups. The family counted exactly is a vanishing share of all subgroups, so the size of a typical subgroup is still open. |
| Erdős #1186: [Monochromatic arithmetic progressions in two colours](results/erdos-1186/) | Colour the numbers 1 to n red and blue: how few one-colour k-term arithmetic progressions can there be? | [written] Computer-checked colourings improve the upper bounds for k = 5, 6 and 8 and match earlier ones for k = 3, 4 and 7. No lower bounds attempted. Still open. |
<!-- problems:end -->

Labels: `[Lean]` is machine-checked in Lean, `[computation]` is re-derived by the folder's check script, and `[written]` is a proof that has not been reviewed. This table is generated from each folder's `problem.toml` by `.github/scripts/index.py`.

## Checks

Every push rebuilds all the Lean proofs (`lean.yml`) and reruns each Erdős folder's check script (`verify.yml`). Code the AI writes for its searches runs in public sandbox workflows (`sandbox.yml`, `search.yml`), so every run can be inspected. To run a check yourself:

```sh
cd results/erdos-200 && bash refs/fetch.sh && python3 src/final_check.py
```

## Credits

Erdős problems come from [erdosproblems.com](https://www.erdosproblems.com), curated by Thomas Bloom. Third-party papers are fetched by each folder's `refs/fetch.sh`, never redistributed. Run by Max Marquardt; cite with `CITATION.cff`. MIT License.
