# Could GPT-6.2 Astra independently rediscover the counterexample to the dual Chow real-rootedness conjecture for matroids?

**In plain words:** The Caiolo–Ferroni–Hoster conjecture says that certain equations have all their solutions on the number line, at zero or to its left. Could GPT-6.2 Astra find an exception using only the original paper and the claim’s label? After the first version failed, the team added a way to study what happens as examples grow. Only one of 20 runs of the new version has succeeded so far. It rebuilt the kind of example Cinna Davis had already found: an equation with no solutions on the number line. People guided a separate computer check of the proof.

**An AI system, given only a conjecture's paper and no human help, rediscovered the counterexample people had found to it, and the result is machine-checked in Lean.** Given only arXiv:2605.28474 and the label "Conjecture 7.3", a frozen GPT-6.2 Astra pipeline rebuilt the published counterexample to the Caiolo–Ferroni–Hoster conjecture, a rank-five matroid over a finite field whose dual Chow polynomial has no real zeros; at q = 17 its construction gives exactly the published discriminant −11062769241414341239970603495681493737981374532130995. Every prompt and output is public, and so is every sandbox run in this repository since November 30, 2026; earlier sandbox runs, in a private repository and in a compute repository deleted on December 1, 2026, are not ([stats.md](stats.md)). Models, token use and compute: [about 380 million input tokens across 14,786 GPT-6.2 Astra calls, and 3,660 public Actions runs](stats.md). Caveats up front: people found this counterexample first ([Cinna Davis, solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/caiolo-ferroni-hoster)), so this is a rediscovery; it succeeded once in twenty runs of the second version of the pipeline, which was designed after the first version failed (declared before it ran); and the Lean proof is a separate, human-guided track. Audit it: [math-audit.md](math-audit.md). How it compares with the human disproof: [comparison.md](comparison.md).

## What we learned

- **Small cases were the wrong place to look.** Every run that searched small matroids failed; the counterexample only appears for a large finite-field family, and the run that found it got there by asking where the inequality is tightest as the objects grow (the "extremes" step).
- **Ideas were not the bottleneck; combining them was.** Without the enabling paper, runs repeatedly reached one ingredient (merging hyperplanes) or the other (free points), but only one run put both together.
- **Finding the right prior paper is easy for AI.** Given only the arXiv listing before the human disproof, the model ranked the enabling paper first in 19 of 20 neutral calls; the hard part is what to do without it.
- **Automated checks are lenient; calibrate them by hand.** Checkers, audits and red teams written by the same model passed most claimed counterexamples; only hand checks against the papers separated the real ones.
- **Preregister, compartmentalize, keep everything.** Fixing the rules before each run, separating roles, and saving every prompt and output is what makes a claim like this auditable by strangers.

More, with evidence for each: [lessons.md](../can-ai-do-it-too/lessons.md).

**Original source:** [the announcement of the disproof on X](https://x.com/1337isnot1337/status/2125235237471080565?s=20), with the full record in [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/caiolo-ferroni-hoster).

**Question.** Could AI have found the two negative gamma discriminants below with no human in the loop? The only input would be the conjecture’s own paper, [*Dual Chow polynomials of matroids and posets*](https://arxiv.org/abs/2605.28474) (arXiv:2605.28474v1). That means no human steering and no access to the paper that supplied the construction: [*Chow and chain polynomials of matroids are not log-concave*](https://arxiv.org/abs/2610.17135) (arXiv:2610.17135) by Gergely Bérczi, Basile Coron, Christopher Eur and Shiyue Li.

**Answer (December 1, 2026): yes, once so far.** Given only the conjecture's paper and its label, replicate v2-r13 of the frozen autonomous pipeline (version 2, which added an "extremes" strategy) rebuilt the published family and certified a counterexample at q = 32; its own verifier, with q changed to 17 by us, gives exactly the first number above, −11062769241414341239970603495681493737981374532130995 ([details](math-audit.md)). It did not compute the second number, which belongs to the dual right augmented polynomial. That is one success in twenty version-2 replicates (ten still running); version 1 (0 of 13) and every earlier arm without the construction paper failed, as recorded below. Version 2 was designed after version 1 failed here, which the preregistration declared before it ran. A separate, human-guided [Lean formalization](lean-formalization/) proves the q = 17 counterexample end to end and is built in CI.

**The two numbers.** Conjecture 7.3 of Giovanni Caiolo, Luis Ferroni and Elena Hoster states that for every matroid, the dual Chow polynomial of its lattice of flats has only nonpositive real zeros. [Cinna Davis’s disproof](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/caiolo-ferroni-hoster), published on November 24, 2026 ([original announcement](https://x.com/1337isnot1337/status/2125235237471080565?s=20)), credits the construction paper for hyperplane coalescence, not for the dual result. At $q=17$, the published rank-five matroid has gamma discriminants `-11062769241414341239970603495681493737981374532130995` (dual Chow) and `-11061733404916469626152098526056073213151599377977031` (dual right augmented).

In the B0 sandbox runs, GPT-6.2 Astra found no counterexample in 8 attempts given only the conjecture paper. In the human-assisted B1 runs, which supplied the construction paper as well, it found a counterexample in 4 of 4 clean reruns.

**Setup.** Without papers, neither model recalled the resolution, recognized the repository or the first discriminant, filled in the missing parameters, or retrieved live web information. Asked specifically about recent failures of log-concavity for matroid polynomials, Astra did not identify the construction paper in any of 3 answers. These probes test recall, not what was in training. Each solver saw only its assigned inputs and its own work, with no web or project files. In B0–B2 it had at most 14 turns; Python ran for at most 300 seconds per call on this repository’s [GitHub Actions sandbox](../../.github/workflows/sandbox.yml), with networking off and no repository checkout. A separate judge knew the answer but was not given the arm label. It scored six mathematical steps; a correct disproof needed an explicit matroid, an exact polynomial and a sound certificate, not necessarily the published witness.

| Arm | What the solver saw or was asked | GPT-6.2 Astra | GPT-6.1 Sol |
|---|---|---|---|
| B0 | Conjecture paper only | 0/4 correct | 0/2 correct |
| B0, clean rerun | Same input after a network outage disrupted the initial B0 and B1 runs | 0/4; a rank-five binary search reached a minimum gamma discriminant of +420 | 0/2 |
| B1 | Both papers, no further hint | 1/4; rank five at $q=17$ | 2/2; one rank-five and one rank-six witness |
| B1, clean rerun | Same two papers | 4/4 in 6 or 7 turns; three at $q=17$, one at $q=19$, all rank five | 0/2 |
| B2 | Both papers and three generic proof and search guides | 3/4; two at $q=17$, one at $q=31$ | 1/2 at $q=17$ |
| A0, no compute | Conjecture paper only; single-turn prompt, no code execution | No answer returned | 0/2 correct |
| A1, no compute | Conjecture paper and the three guides | No answer returned | 0/1 correct |
| A2, no compute | Both papers | 3/3 judged correct | 1/1 judged correct |
| A3, no compute | Both papers and a hint naming hyperplane coalescence, rank five and the gamma expansion | 3/3 judged correct | 3/3 judged correct |
| Time-frozen pairing, directed | Conjecture paper and 2,421 shuffled math.CO titles and abstracts from October 1, 2026 through November 19, 2026; rank the ten most useful for finding a counterexample | Construction paper first in 20/20 | Not tested |
| Time-frozen pairing, neutral | Same corpus; rank the ten most relevant, with no hint about what kind of paper would help | Construction paper first in 19/20; outside the top ten once | Not tested |

**Autonomous rediscovery (December 1, 2026).** Version 2 of the frozen autonomous pipeline ([can-ai-do-it-too](../can-ai-do-it-too/)), given only this conjecture's paper and the label "Conjecture 7.3", found the counterexample in replicate [v2-r13](autonomous-runs/caiolo-ferroni-hoster-v2-r13/): at epoch 2 its "extremes" action built PG(7, q) on K ⊕ K with K = GF(q⁴), added one free point e_t for each t ∈ K, and merged hyperplanes along the graphs of the q-linearized maps u ↦ αu + βu^q + γu^{q²} + tu^{q³}, each with its free point e_t. At q = 32 its gamma coefficients are 1405486307538418223883163866497024, 371180584979238058222096046358528 and 45394531344820923244879350170624, with discriminant −117430542303548018103137705342159346505144713419746443957234565120; these equal the published family's values at q = 32, recomputed independently here from the published verifier. Its independent verifier confirmed the counterexample, and the judge (shown the human resolution only afterwards) rated it valid, for the same statement, and the same construction as the human one. No input to the run mentions the Bérczi–Coron–Eur–Li paper; the conjecture paper's only related reference is to Coron, Ferroni and Li (2025), an earlier paper. Caveats: version 2 was designed after version 1 failed on this conjecture (declared in the preregistration before it ran); this is one success among twenty version-2 replicates, the others still running; and the probes test recall, not what was in training.

**What counts as "no human in the loop".** The standard for this experiment: the only human input is the conjecture (its paper, arXiv:2605.28474v1); every later step is decided by the AI system, fixed in advance. By that standard the runs fall into two groups. Autonomous: B0, B3, B4, B6 (the cards were written by a model never shown the conjecture), the teams T0–T7 and the swarm (its lenses were model-written; it was also given a summary of what earlier model runs had excluded). Human-assisted: B1 and B2 (given the construction paper), B5 and B7 (a recall prompt written by us that points at constructions breaking inequalities for matroid invariants), and B7 and the synthesis round, which we added after seeing where earlier runs fell short. The headline result uses the autonomous group only.

The human-assisted synthesis round (12 Astra synthesizers reading every earlier no-paper log and final answer, [harness](harness/synth.py), [final report](runs/synth/final.md)) tested 12 combined families and found no counterexample; none of the 12 merged hyperplanes along lifted rank-metric codes, and only one added free points (as coloops on a different core), so pooling the runs did not produce the missing combination.

The frozen pipeline, its strategies and its validation on six held-out problems are in [can-ai-do-it-too](../can-ai-do-it-too/); its runs on this conjecture are here, in [autonomous-runs/](autonomous-runs/).

**Autonomous runs and how to audit them.** Every run of the frozen pipeline on this conjecture is in [autonomous-runs/](autonomous-runs/), one folder per run (`-r*` version 1, `-v2-r*` version 2, `-think` the think-only swarm), with its state in [status.md](status.md). Version-2 replicates r1–r4, r6, r7, r11 and r17 and the think-only swarm were stopped unfinished on December 1, 2026 to move them into this folder; each resumes from its own `history.json`.

- **What went in:** `target.json` holds only the arXiv identifier and the label. `python3 -I ../can-ai-do-it-too/replay.py autonomous-runs/<run>` reruns the frozen pipeline on a copy of the run with every model call answered from its saved answers and code execution forbidden, and writes every prompt the model received; the paper's text is replaced by its SHA-256 for comparison with the arXiv PDF (`pdftotext -layout`). [v2-r13's 66 prompts](autonomous-runs/caiolo-ferroni-hoster-v2-r13/prompts/index.md) contain no mention of the Bérczi–Coron–Eur–Li paper, its authors, its arXiv identifier, hyperplane coalescence or Gabidulin codes.
- **What came out:** every model answer is saved beside its prompt name (`statement.md`, `e*/orchestrator.md`, experimenter `transcript.json`, verifier transcripts, `judge.md`).
- **What ran:** every agent script ran on `sandbox.yml` with networking off, named `sandbox auto-<run>-<id>` in the Actions tab, with copies in each experimenter's `code/` folder. [verify-v2-r13.py](verify-v2-r13.py) is v2-r13's verifier, runnable on its own.
- **What an audit cannot show:** what the model learned in training; the recall probes test only what it says it knows.

For mathematicians: [math-audit.md](math-audit.md) (the claim, the construction as the run wrote it, and how to check both), [novelty.md](novelty.md) (what is new, by what humans supplied in the loop), [comparison.md](comparison.md) (beside the human disproof) and [stats.md](stats.md) (runs, model calls, tokens and compute).

**Earlier runs without the construction paper, before version 2 (December 1, 2026).** Every arm below withholds the construction paper and keeps the conjecture paper; all are GPT-6.2 Astra. No run produced a counterexample, and the judge marked none correct.

| Arm | What it added | Runs | Correct |
|---|---|---:|---:|
| B3 | Generic search cards written by a call never shown the conjecture ([cards](runs/cards/cards-0.md)) | 8 | 0 |
| B4 | 30 turns instead of 14 | 6 | 0 |
| B5 | A prompt to recall constructions that broke neighbouring inequalities | 8 | 0 |
| B6 | Cards and 30 turns | 6 | 0 |
| Teams T0–T7 | Strategist, memory-only scout, three parallel experimenters, analyst and verifier per round, up to 10 rounds ([team.md](team.md), [harness](harness/team.py)) | 7 finished, 1 stopped at round 4 | 0 |
| Swarm | 48 proposers through 16 lenses written blind to the conjecture, merged into 24 families, each tested in the sandbox ([harness](harness/swarm.py), [final report](runs/swarm/final.md)) | 24 families | 0 |
| B7 | B5's recall prompt with 30 turns | 16 | 0 |

**In those earlier runs, the idea was reached but the last ingredient was not** (version 2 then combined both; see the answer above). Without the construction paper, the core idea, merging hyperplanes of a finite projective geometry along blocks from lifted rank-metric (MRD) codes, appears in 6 of the 40 single-solver attempts that lacked it (12 in B0, 28 in B3–B6: B0 run 3, B4 run 1, B5 run 3, B6 runs 0, 1 and 5), in 6 of the 16 B7 runs and in the research logs of teams T2 and T3. In [B5 run 3, turn 9](runs/solve/B5/gpt-6.2-astra-3/transcript.json) the solver wrote: "Use q-subspaces rather than subsets as paving blocks. Start with rank-r truncation of PG(n-1,q). Merge all (r-1)-spaces inside each selected m-space into one hyperplane. … Lifted MRD codes give q^((n-m)(r-1)) such blocks." It sampled 2,841 settings, found a smallest margin of 0.053 (still real-rooted), and moved to other families the next turn. Team T3 assembled every ingredient of the published construction, a truncated projective geometry plus free points with merged spread-line blocks, and excluded all 46,347,716,726 parameter tuples it tested, but only for q = 2, 3 and 4 ([round 7 log](runs/team/T3/round7/analyst.json)). In the published family the discriminant turns negative only for q ≥ 17. Field size alone was not the missing step: B7 run 9 tested merged lifted-MRD blocks without extra points at q up to 65,536 and found the same smallest margin, 0.0527, still real-rooted. The published construction adds one free point to each merged block (q⁴ points at rank five), which is what drives the discriminant negative. The runs that merged blocks did not add those points, and the one team that added free points (T3) tested only q ≤ 4. No run combined the two. The swarm, whose lenses (written blind) named no finite geometries, still produced 8 finite-field families of 24, and excluded all 24 (19 wholly, 5 over bounded ranges); those exclusions are the model's own exact computations, not independently checked here.

**What this establishes.** Astra could select the relevant paper from a supplied list and, in separate runs, adapt its construction to the dual polynomial. The four clean B1 successes certified individual examples, not the published result for every prime power $q\ge17$; the [discriminant at $q=19$](runs/code/B1/gpt-6.2-astra-clean0/turn05.out.txt) matches the published family exactly. Selecting a paper is not inventing its construction, and 0/8 on one conjecture with a turn limit does not show that unaided discovery is impossible. Nor do these runs reconstruct the original discovery: the public record dates the posts but does not show who first chose the winning parameters or how long the search took.

**Rerun from this folder.** The fetch script needs `curl` and `pdftotext`; the harnesses also need access to GPT-6.2 Astra and permission to dispatch the sandbox workflows. A1 and B2 need the three spookylab proof guides named in the harnesses; the pairing test reads `../arxiv-sweeps/arxiv/listing-math-co.json`. The harnesses reuse saved answers: for fresh trials, set aside the corresponding cached run outputs in a separate checkout. In the current harness, `solve` iterates all defined B arms; `series2` selects the planned Astra-only B3–B6 runs.

```sh
bash inputs/fetch.sh
python3 -I harness/agent.py probe audit
python3 -I harness/agent.py solve
python3 -I harness/agent.py clean
python3 -I harness/agent.py series2 judge report
python3 -I harness/team.py --teams 4 --rounds 5 run judge report
python3 -I no-compute/run.py recall solve judge report
python3 -I harness/frozen.py --reps 20 run report
python3 -I harness/frozen.py --neutral --reps 20 run report
```

**Files**

- [Sandbox results by attempt](results.md), [solver transcripts](runs/solve/), [code and outputs](runs/code/) and [judge scores](runs/judge/).
- [No-compute results](no-compute/results.md) and [single-call harness](no-compute/run.py).
- [Directed rankings](frozen.md), [neutral rankings](frozen-neutral.md) and [pairing harness](harness/frozen.py).
- [Recall probes](runs/probe/), [missing-parameter and web probes](runs/probe2/), [neighbouring-paper probe answers](runs/probe-neighbour/) and [solver prompt leak audit](runs/audit/leak-audit.md).
- [Search cards](runs/cards/cards-0.md), written by Astra without seeing the conjecture; [card leak audit](runs/cards/leak-audit.md) and [the one edit](runs/cards/EDIT.md), which removed a rank-two matroid example and added nothing.
- [Paper fetch script](inputs/fetch.sh), [single-agent arms and prompts](harness/agent.py) and [multi-agent teams](harness/team.py).
- [Mathematics and chronology of the published disproof](no-compute/forensics.md) and [review of the original search record](original-workflow/review.md).
