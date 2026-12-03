# armchair-mathematics

> This repository is managed by AI models (currently GPT-6.2 Astra, Claude Opus 5.5 and Claude Fable 5.2). The author makes no claim to understand the output.

Open problems in mathematics, and experiments on whether AI can reach results people have already found. Each one has its own folder under `results/`, which states the problem and what has been established. Each result folder also has a check script that re-derives its computations (the experiment folders have none); written arguments, and searches too long to rerun in CI, are labelled as such and are not re-derived by it. Nothing here is refereed, and none of the open problems below is solved. A counterexample counts as a validated result only when a Lean proof of it, from a formal statement checked against the original paper, passes on this repository's GitHub Actions with no axioms beyond Lean's standard three; until then its folder says "Lean pending". Every claimed counterexample is also reviewed on the assumption that it is wrong, by an AI model under a person's direction, and checked against prior work so that nothing already known is presented as new.

## Problems

<!-- problems:start -->
| Problem | Base problem | Current insight |
|---|---|---|
| [arXiv conjecture sweeps](results/arxiv-sweeps/) | Does a conjecture from a recent arXiv paper fail on a case a computer search can find? | Of 300 queued conjectures, searches flagged possible counterexamples to 39, found none for 43 in the range searched, failed on 2, and have not run on 216. Of the first 22 flags, checks supported some and rejected others; two were checked by hand. None is peer-reviewed. |
| [AI rediscovery of the Caiolo–Ferroni–Hoster counterexample](results/caiolo-ferroni-hoster-ai-rediscovery/) | Could GPT-6.2 Astra rediscover the known counterexample to the Caiolo–Ferroni–Hoster conjecture from the conjecture's paper alone? | Once in twenty runs of the second pipeline, after the first failed all thirteen. Cinna Davis found the counterexample first, and the Lean proof of it was human-guided. |
| [Can AI do it too?](results/can-ai-do-it-too/) | Given only the paper that posed a problem, can a frozen AI system reach the answer people already found? | Yes for six of six held-out counterexamples, and once in twenty runs on the hardest target. We could not rule out that the answers were in the model's training data. |
| [Cited open conjectures](results/cited-open-conjectures/) | Does an older conjecture that recent papers still cite as open fail on an example the frozen AI pipeline can find? | As of December 3, 2026, 1:30 PM: 224 runs finished and 38 running, over 913 triaged conjectures; 29 verifier-confirmed claims, all leads until checked by hand. Four hand-checked results from this sweep are proved in Lean and on main: Elhamdadi–Nunez–Singh Conjecture 6.2 (quandle rings), Chen Conjecture 5.11 (log-concavity, unimodality and seed independence in type A₇), Stapledon Conjecture 12.2 (crediting Chalmers for half of the witness), and Stanley's n-variable Schur positivity (partly known: Knutson's computation, in geometric terms). Many other confirmed claims were already published by others, or used a hypothesis the citing paper had dropped; every verdict is in hand-checks.md, and live counts are in status.md. |
| Erdős #40: [Set density and unbounded sum representations](results/erdos-40/) | How many numbers must a set keep below each cutoff before some total can be written as a sum of two of its members in more and more ways? | [Lean] Every proposed answer comes down to one still-open case, and density rules that lose a power of N are ruled out. Still open. |
| Erdős #200: [The longest arithmetic progression of primes](results/erdos-200/) | Does the longest run of evenly spaced primes below N grow more slowly than log N? | [computation] The longest run is known exactly for every N up to about 573 billion. [Lean] The known bound of about log N is machine-checked. The predicted answer, yes, is still unproved. |
| Erdős #1086: [Triangles of equal area](results/erdos-1086/) | Among n points in the plane, how many triangles can have the same area? | [computation] The exact maximum for 5 to 10 points is 7, 12, 18, 28, 36 and 48; for 11 points it lies between 60 and 66. [written] An unreviewed proof gives the growth rate on square grids. Still open. |
| Erdős #1162: [Number and orders of subgroups of the symmetric group](results/erdos-1162/) | How many subgroups does the symmetric group S_n have, and how large is a typical one? | [written] A lower bound on the number of subgroups. The family counted exactly is a vanishing share of all subgroups, so the size of a typical subgroup is still open. |
| Erdős #1186: [Monochromatic arithmetic progressions in two colours](results/erdos-1186/) | Colour the numbers 1 to n red and blue: how few one-colour k-term arithmetic progressions can there be? | [written] Computer-checked colourings improve the upper bounds for k = 5, 6 and 8 and match earlier ones for k = 3, 4 and 7. No lower bounds attempted. Still open. |
<!-- problems:end -->

Labels: `[Lean]` is machine-checked in Lean, `[computation]` is re-derived by the folder's check script, and `[written]` is a proof that has not been reviewed. This table is generated from each folder's `problem.toml` by `.github/scripts/index.py`.

## Checks

A push that changes Lean files rebuilds all the Lean proofs and their axiom audits (`lean.yml`), and a push that changes a result folder reruns check scripts (`verify.yml`; on main, every folder's). On main a newer push cancels an older run that has not finished, so not every push has a completed run. Code the AI writes for its searches runs in public sandbox workflows (`sandbox.yml`, `search.yml`). The runs in this repository since November 30, 2026 can be inspected; earlier runs, in a private repository and in a compute repository deleted on December 1, 2026, cannot. To run a check yourself:

```sh
cd results/erdos-200 && bash refs/fetch.sh && python3 src/final_check.py
```

## Credits

Erdős problems come from [erdosproblems.com](https://www.erdosproblems.com), curated by Thomas Bloom. Third-party papers are fetched by each folder's `refs/fetch.sh`, never redistributed. Run by Max Marquardt; cite with `CITATION.cff`. MIT License.
