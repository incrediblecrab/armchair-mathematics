# armchair-mathematics

**An AI system, given only a conjecture's paper and no human help, rediscovered the counterexample people had found to it, and the result is machine-checked in Lean.** Given only [arXiv:2605.28474](https://arxiv.org/abs/2605.28474) and the label "Conjecture 7.3", a frozen GPT-6.2 Astra pipeline rebuilt the published counterexample to the Caiolo–Ferroni–Hoster conjecture, a rank-five matroid over a finite field whose dual Chow polynomial has no real zeros; at q = 17 its construction gives exactly the published discriminant −11062769241414341239970603495681493737981374532130995. Every prompt, output and sandbox run is public. Models, token use and compute: [about 380 million input tokens across 14,786 GPT-6.2 Astra calls, and 3,660 public Actions runs](results/caiolo-ferroni-hoster-ai-rediscovery/stats.md). Caveats up front: people found this counterexample first ([Cinna Davis, solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/caiolo-ferroni-hoster)), so this is a rediscovery; it succeeded once in twenty runs of the second version of the pipeline, which was designed after the first version failed (declared before it ran); and the Lean proof is a separate, human-guided track. Everything about it is in [results/caiolo-ferroni-hoster-ai-rediscovery](results/caiolo-ferroni-hoster-ai-rediscovery/); the reusable system, its strategies and what we learned are in [results/can-ai-do-it-too](results/can-ai-do-it-too/).

Public hypotheses and tests in mathematics, each with its evidence: open problems we work on, conjectures we test, and experiments on whether AI can reach results people found, without the human work that led to them. Every folder states its hypothesis, what it establishes, the code that produced it, and a check that re-derives each claim; where there is a Lean proof, CI builds it. Every push re-checks all of it on GitHub Actions.

Authors: Max Marquardt, with Claude (Anthropic) and ChatGPT (OpenAI); see `CITATION.cff`. MIT License. Nothing here is refereed, and nothing claims to have settled an open problem unless its row below says so.

## Results

<!-- problems:start -->
| Problem | Source | Status | Lean | What this folder establishes |
|---|---|---|---|---|
| [Set density and unbounded sum representations](results/erdos-40/) | erdosproblems.com #40 (https://www.erdosproblems.com/40) | open | full | [Lean] Some $g\to\infty$ works if and only if $g=1$ works, equivalently if every set with bounded representation counts has $\liminf_{N\to\infty} A(N)/\sqrt N=0$. No $g$ works if $g(N)\ge cN^\epsilon$ eventually for some $c,\epsilon>0$. |
| [The longest arithmetic progression of primes](results/erdos-200/) | erdosproblems.com #200 (https://www.erdosproblems.com/200) | open | full | [Lean] The known upper bound $L(N)\le(1+o(1))\log N$ holds unconditionally. [computation] Exhaustive enumeration determines $L(N)$ for every $N\le572945039351$; the predicted $o(\log N)$ growth remains heuristic. |
| [Triangles of equal area](results/erdos-1086/) | erdosproblems.com #1086 (https://www.erdosproblems.com/1086) | open | none | [written] An unreviewed proof shows that the maximum count for one positive area on an $n$-point square grid is asymptotic to $(6e^\gamma/\pi^2)n^2\log\log n$, giving a lower bound for general point sets. [computation] The exact values of $g(n)$ for $n=5$ through $10$ are 7, 12, 18, 28, 36 and 48, respectively; $60\le g(11)\le66$. |
| [Number and orders of subgroups of the symmetric group](results/erdos-1162/) | erdosproblems.com #1162 (https://www.erdosproblems.com/1162) | open | none | [written] Counting Frattini-closed 2-subgroups gives $\log_2 f(n)\ge n^2/16+(7/8)n\log_2 n-O(n)$ for the total subgroup count $f(n)$. Elementary abelian 2-subgroups have a proved limiting rank law but form a vanishing fraction of all subgroups, so that law does not determine the order of a typical subgroup. |
| [Monochromatic arithmetic progressions in two colours](results/erdos-1186/) | erdosproblems.com #1186 (https://www.erdosproblems.com/1186) | open | partial | [written] The wildcard recursion with computationally checked colourings gives interval upper bounds $\delta_5\le1/384$, $\delta_6\le1/2280$ and $\delta_8\le1/23016$; separate colourings improve the finite-field upper bounds for $k=4,5$. [Lean] For the direct periodic extension of a cyclic progression-free colouring, a progression is monochromatic exactly when the modulus divides its common difference. |
<!-- problems:end -->

The table is generated from each folder's `problem.toml` by `.github/scripts/index.py`.

## Layout

```
results/<slug>/      one folder per hypothesis or problem, with its results beside it
lean/                the Lean project that builds every folder's Lean on one pinned toolchain
external-checks/     pinned third-party Lean projects whose theorems we check
.github/workflows/   lean.yml, verify.yml, sandbox.yml, search.yml, external.yml
```

Each folder holds `README.md` (the hypothesis or problem, its source, and what the folder establishes), `problem.toml` (status, Lean coverage, topics), the write-up (`notes.md` or `results.md`, every claim labelled `[Lean]`, `[written]`, `[source]` or `[computation]`), `src/` with the code and `final_check.py`, the gate, `results/` (data written only by scripts), `scripts/reproduce.sh`, `refs/` (`README.md` and `fetch.sh` for the sources; papers are fetched, never redistributed), and `lean/` where a Lean proof exists. Generated code that tests a hypothesis runs here too, in `sandbox.yml` or `search.yml`, so every run is public.

## Checks

| Workflow | Runs on every push |
|---|---|
| `lean.yml` | `lake exe cache get` and `lake build` of every folder's Lean from `lean/` (Lean v4.33.1, Mathlib 0df444a360ea, formal-conjectures e5f428182a3e); each `Audit` module fails the build on `sorryAx` or any axiom beyond `propext`, `Classical.choice` and `Quot.sound`. A second job builds `results/erdos-200/lean-pnt` on its own pin (Lean v4.32.2, PrimeNumberTheoremAnd). |
| `verify.yml` | For each folder: `refs/fetch.sh`, `scripts/build.sh` if present, then `src/final_check.py`, with the Python packages pinned in `.github/requirements.txt`; and a check that this README's table matches the `problem.toml` files. |

| Workflow | Runs on request |
|---|---|
| `sandbox.yml` | One submitted Python script (gzip + base64 through `workflow_dispatch`), networking switched off, pinned numpy, sympy, networkx, scipy and python-sat, no checkout, 300 seconds; output kept 90 days. Used by the AI experiments, whose agents run code here. |
| `search.yml` | The same with 25 minutes, for generated counterexample searches. Nothing in a run's output is a checked result until a folder's gate checks it. |
| `external.yml` | Builds third-party Lean projects at the commits pinned in `external-checks/external.json` and checks the named theorems' axioms; also runs when that manifest changes. |

To run a gate yourself: `cd results/erdos-200 && bash refs/fetch.sh && python3 src/final_check.py`. Two optional private inputs extend some Erdős checks when set: `ERDOS_TRACKER_DB` (an Erdős problem database) and `LEAN_CORPORA` (a corpus checker); without them those checks skip and say so.

## Attribution and third-party material

Erdős problem statements, status and bibliography come from [erdosproblems.com](https://www.erdosproblems.com), curated by Thomas Bloom; numbering follows that site. No third-party papers are redistributed: each `refs/` folder names its sources and fetches them. Each folder credits the earlier work it builds on.
