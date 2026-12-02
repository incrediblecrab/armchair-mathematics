# Can AI disprove a conjecture with no human in the loop?

**An AI system, given only a conjecture's paper and no human help, rediscovered the counterexample that disproves it, and the disproof is machine-checked in Lean.** Given only arXiv:2605.28474 and the label "Conjecture 7.3", a frozen GPT-6.2 Astra pipeline rebuilt the published counterexample to the Caiolo–Ferroni–Hoster conjecture, a rank-five matroid over a finite field whose dual Chow polynomial has no real zeros; at q = 17 its construction gives exactly the published discriminant −11062769241414341239970603495681493737981374532130995. Every prompt, output and sandbox run is public. Caveats up front: people found this counterexample first, so this is a rediscovery; it succeeded once in twenty runs of the second version of the pipeline, which was designed after the first version failed (declared before it ran); and the Lean proof is a separate, human-guided track.

| Target | Version 1 | Version 2 |
|---|---|---|
| Caiolo–Ferroni–Hoster conjecture | 0 of 13 | 1 of 20 so far (ten still running) |
| Six held-out disproved conjectures | all six disproved; 15 of 18 valid replicates | all six; 18 of 18 replicates |

Counts from [status.md](status.md); held-out version-1 counts exclude six replicates invalidated by a labelling error ([prereg.md](prereg.md)).

## What we learned

- **Small cases were the wrong place to look.** Every run that searched small matroids failed; the counterexample only appears for a large finite-field family, and the run that found it got there by asking where the inequality is tightest as the objects grow (the "extremes" step).
- **Ideas were not the bottleneck; combining them was.** Without the enabling paper, runs repeatedly reached one ingredient (merging hyperplanes) or the other (free points), but only one run put both together.
- **Finding the right prior paper is easy for AI.** Given only the arXiv listing before the human disproof, the model ranked the enabling paper first in 19 of 20 neutral calls; the hard part is what to do without it.
- **Automated checks are lenient; calibrate them by hand.** Checkers, audits and red teams written by the same model passed most claimed counterexamples; only hand checks against the papers separated the real ones.
- **Preregister, compartmentalize, keep everything.** Fixing the rules before each run, separating roles, and saving every prompt and output is what makes a claim like this auditable by strangers.

More, with evidence for each: [lessons.md](lessons.md).

The only human input for each target is the conjecture itself: the paper that states it and the statement’s label. The AI system is fixed in advance and runs unchanged on every target. It decides which strategy to try, how long to pursue it, and when to stop. The prompts never say whether a counterexample exists.

## Setup

Every agent is GPT-6.2 Astra. A reader extracts the statement and its definitions from the paper. An orchestrator then chooses among four steps: **team** tests three hypotheses, **swarm** gathers proposals from different mathematical perspectives, **synthesis** combines ideas from earlier attempts, and **deepen** gives one experimenter more time on a single hypothesis. All experiment code runs on this repository’s [`sandbox.yml`](../../.github/workflows/sandbox.yml) with networking off. A run ends when the independent verifier confirms a counterexample, the orchestrator decides to stop, or the fixed budget runs out.

## Targets

The main target is the **Caiolo–Ferroni–Hoster conjecture**: Giovanni Caiolo, Luis Ferroni, and Elena Hoster conjectured that the dual Chow polynomial of every matroid has only nonpositive real zeros ([arXiv:2605.28474v1](https://arxiv.org/abs/2605.28474v1), Conjecture 7.3). The [Caiolo–Ferroni–Hoster rediscovery experiment](../caiolo-ferroni-hoster-ai-rediscovery/) is in the neighboring results folder.

The six held-out targets come from [1337isnot1337/solved-conjectures at `f4dc8be`](https://github.com/1337isnot1337/solved-conjectures/tree/f4dc8be/results). The preregistered rule selects computational disproofs with a small explicit counterexample and an arXiv source, excludes the main target, sorts the eligible folders by name, and shuffles them with seed `20261201`. In draw order, a recall probe asks GPT-6.2 Astra for a counterexample without showing it any papers. A separate judge compares the response with the human answer. The draw skips targets for which the probe gives any valid explicit counterexample and keeps the first six that pass the filter:

- Barron Han, Oron Sabag, Victoria Kostina, and Babak Hassibi’s Lyapunov positivity conjecture for coded Kalman filtering ([arXiv:2406.17196](https://arxiv.org/abs/2406.17196), Conjecture 1).
- Bao-Xuan Zhu’s conjecture on coefficientwise Hankel-total positivity of the unweighted generalized Jacobi–Stirling row polynomials ([arXiv:2202.03793](https://arxiv.org/abs/2202.03793), input label “the main conjecture”).
- Hong Chen, Apoorva Khare, and Siddhartha Sahi’s conjecture that dominance of partitions puts their normalized Jack polynomial difference in the Jack semiring at a smaller parameter ([arXiv:2509.19649](https://arxiv.org/abs/2509.19649), Conjecture 4).
- Akihiro Higashitani, Mario Kummer, and Mateusz Michałek’s conjecture on the location and interlacing of roots of Ehrhart polynomials of symmetric edge polytopes of complete multipartite graphs ([arXiv:1612.07538](https://arxiv.org/abs/1612.07538), Conjecture 4.10).
- Ethan Yinhao Li’s questions on the sign of an elementary coefficient of the chromatic symmetric function and on whether a vertex of degree four must be adjacent to two leaves in a tree of maximum degree four with connected partitions of every type ([arXiv:2503.09484](https://arxiv.org/abs/2503.09484), Problem 4.9 and the first question of Problem 4.6).
- Nhung Pham’s conjecture that the reduced denominator degree of the limiting level generating function for Bulgarian solitaire equals the length of the primitive binary necklace ([arXiv:2208.14496](https://arxiv.org/abs/2208.14496), input label “the main conjecture”).

## What counts as a disproof?

An independent verifier rebuilds a proposed counterexample from its construction alone and checks it exactly against the statement. Only after the run does a judge see the human answer and decide whether the verified construction is a valid counterexample. It need not match the human one. Each target gets three independent replicates: one success counts as a disproof, and the success rate across replicates is reported as well.

## Results

The initial 21 runs started on December 1, 2026. After they started and before any result, an addendum specified ten more replicates for the Caiolo–Ferroni–Hoster conjecture alone, with its success rate to be reported over all thirteen. Results will be added here.

## Files

- [Preregistration and addenda](prereg.md)
- [Autonomous disproof pipeline](harness/auto.py)
- [Benchmark classification](benchmark/classify.py), [seeded draw](benchmark/select.py), and [recall probe](benchmark/probe.py)
- [Held-out draw and recall decisions](benchmark/kept.json)
- [Target papers, input labels, and replicate folders](targets/)

**Autonomous rediscovery (December 1, 2026).** Version 2 of the frozen autonomous pipeline (this pipeline), given only this conjecture's paper and the label "Conjecture 7.3", found the counterexample in replicate [v2-r13](targets/caiolo-ferroni-hoster-v2-r13/): at epoch 2 its "extremes" action built PG(7, q) on K ⊕ K with K = GF(q⁴), added one free point e_t for each t ∈ K, and merged hyperplanes along the graphs of the q-linearized maps u ↦ αu + βu^q + γu^{q²} + tu^{q³}, each with its free point e_t. At q = 32 its gamma coefficients are 1405486307538418223883163866497024, 371180584979238058222096046358528 and 45394531344820923244879350170624, with discriminant −117430542303548018103137705342159346505144713419746443957234565120; these equal the published family's values at q = 32, recomputed independently here from the published verifier. Its independent verifier confirmed the counterexample, and the judge (shown the human resolution only afterwards) rated it valid, for the same statement, and the same construction as the human one. No input to the run mentions the Bérczi–Coron–Eur–Li paper; the conjecture paper's only related reference is to Coron, Ferroni and Li (2025), an earlier paper. Caveats: version 2 was designed after version 1 failed on this conjecture (declared in the preregistration before it ran); this is one success among twenty version-2 replicates, the others still running; and the probes test recall, not what was in training.

## Models, compute and tooling

Measured from the model call log and the repository's Actions history, November 30 to December 1, 2026. The call log records requests and prompt sizes, not output tokens, so output figures are estimates.

| | |
|---|---|
| Model for every agent role | GPT-6.2 Astra, called as a single prompt with nothing else: an empty temporary directory, no tools, no web access, no project files. This covers readers, orchestrators, strategists, experimenters, verifiers, judges, auditors and formalizers. Exception: some early runs of the blind test (arms B0 to B2) also used GPT-6.1 Sol, labelled as such in their results. |
| Reasoning effort | xhigh for 8,279 calls, high for 7,383, max for 323 (max effort stopped returning results on December 1, 2026, so later calls used xhigh) |
| Model calls | 15,985 made, 14,786 succeeded |
| Input tokens | about 380 million (1.52 billion prompt characters at about four characters per token) |
| Output tokens | not logged; at 5,000 to 20,000 tokens per successful call (xhigh reasoning is long), about 74 to 296 million |
| Orchestration, design and review | Claude (Anthropic, through Claude Code); its usage was not measured here |
| Compute | GitHub-hosted Ubuntu runners in this public repository, which are free: at least 1,000 workflow runs and 1,044 runner wall-minutes in the period (the API lists at most 1,000 runs, so these are floors). By workflow: `sandbox.yml` 827 runs and 615 minutes; `lean-sandbox.yml` 169 runs and 422 minutes; the rest under ten minutes. |
| Sandbox | Python 3.12 with numpy 2.5.4, sympy 1.14.0, networkx 3.7, scipy 1.18.1 and python-sat 1.9.dev17; networking switched off (`unshare --net`); 300 seconds per script (`search.yml`: 25 minutes) |
| Lean | Lean v4.33.1, Mathlib 0df444a360ea, google-deepmind/formal-conjectures e5f428182a3e |
| Local tools | `gh` 2.106.0 and Python 3.15.2 for dispatch and collection only; no generated code ran locally |

The call log covers every `model-cli` call on the machine in that period, so the model figures slightly overstate this project alone.

## For readers

- [math-audit.md](math-audit.md): the claim, the construction as the run wrote it, and how a mathematician can check both the mathematics and the absence of human input.
- [novelty.md](novelty.md): what is and is not new, compared by what humans supplied in the loop.
- [lessons.md](lessons.md): what worked, what failed and why, and rules for the next project.
- [status.md](status.md): every run, from its own files.

## How to audit a run

Everything a run saw and did is in this repository or in its public Actions log, except the conjecture paper's text, which is third-party and is fetched from arXiv by the identifier in the run's `target.json`.

- **What went in:** `target.json` holds only the arXiv identifier and the statement's label. `python3 -I replay.py targets/<run>` reruns the frozen pipeline (`harness/auto.py`) on a copy of the run with every model call answered from the run's own saved answers and code execution forbidden; it stops if any answer is missing, so a complete replay shows the code here reproduces the run. It writes every prompt the model received to `targets/<run>/prompts/`, with the paper's text replaced by a marker carrying its SHA-256; fetch the paper (`pdftotext -layout` on the arXiv PDF) and compare the hash. For the autonomous rediscovery, [v2-r13's 66 prompts](targets/caiolo-ferroni-hoster-v2-r13/prompts/index.md) contain no mention of the Bérczi–Coron–Eur–Li paper, its authors, its arXiv identifier, hyperplane coalescence or Gabidulin codes.
- **What came out:** every model answer is saved beside its prompt name (`statement.md`, `e*/orchestrator.md`, experimenter `transcript.json`, verifier transcripts, `judge.md`).
- **What ran:** every script the agents wrote ran on this repository's `sandbox.yml` with networking off; the run names are `sandbox auto-<run>-<id>` in the Actions tab, with outputs kept for 90 days and copies in each experimenter's `code/` folder.
- **When the rules were fixed:** `prereg.md` and its addenda are in the git history before the runs they govern.
- **What an audit cannot show:** what the model learned in training. The recall probes (`targets/*/probe.md` and the experiment's `runs/probe*`) test only what it says it knows.
