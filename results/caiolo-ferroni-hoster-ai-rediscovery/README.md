# Could GPT-6.2 Astra rediscover the dual Chow counterexample?

**Original source:** [the announcement of the disproof on X](https://x.com/1337isnot1337/status/2125235237471080565?s=20), with the full record in [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/caiolo-ferroni-hoster). The question here: could AI have found the two numbers below without the earlier papers that led to them?

**December 1, 2026.** Given only [*Dual Chow polynomials of matroids and posets*](https://arxiv.org/abs/2605.28474), GPT-6.2 Astra found no counterexample in 8 sandbox attempts. Given the construction paper as well, it found one in 4 of 4 clean reruns. The target was **Conjecture 7.3 of Giovanni Caiolo, Luis Ferroni and Elena Hoster**: for every matroid, the dual Chow polynomial of its lattice of flats has only nonpositive real zeros. [Cinna Davis’s disproof](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/caiolo-ferroni-hoster), published on November 24, 2026 ([original announcement](https://x.com/1337isnot1337/status/2125235237471080565?s=20)), credits [*Chow and chain polynomials of matroids are not log-concave*](https://arxiv.org/abs/2610.17135) by Gergely Bérczi, Basile Coron, Christopher Eur and Shiyue Li for the hyperplane-coalescence construction, not the dual result. At $q=17$, the published rank-five matroid has gamma discriminants `-11062769241414341239970603495681493737981374532130995` (dual Chow) and `-11061733404916469626152098526056073213151599377977031` (dual right augmented).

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

**Running:** The no-paper series withholds the construction paper, not the conjecture paper. B3 adds generic search cards (8 attempts); B4 allows 30 turns (6); B5 prompts recall of earlier constructions (8); B6 combines the cards and 30 turns (6). Four GPT-6.2 Astra teams also search without the construction paper, each with a strategist, a memory-only scout, three parallel experimenters, an analyst and an independent verifier for candidates. Results will be added here.

**What this establishes.** Astra could select the relevant paper from a supplied list and, in separate runs, adapt its construction to the dual polynomial. The four clean B1 successes certified individual examples, not the published result for every prime power $q\ge17$; the [discriminant at $q=19$](runs/code/B1/gpt-6.2-astra-clean0/turn05.out.txt) matches the published family exactly. Selecting a paper is not inventing its construction, and 0/8 on one conjecture with a turn limit does not show that unaided discovery is impossible. Nor do these runs reconstruct the original discovery: the public record dates the posts but does not show who first chose the winning parameters or how long the search took.

**Rerun from this folder.** The fetch script needs `curl` and `pdftotext`; model calls use `model-cli`, and sandbox dispatch needs authenticated `gh` with workflow access. A1 and B2 need the three spookylab proof guides named in the harnesses; the pairing test reads `../arxiv-sweeps/arxiv/listing-math.CO.json`. The harnesses reuse saved answers: for fresh trials, set aside the corresponding cached run outputs in a separate checkout. In the current harness, `solve` iterates all defined B arms; `series2` selects the planned Astra-only B3–B6 runs.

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

- [Sandbox results by attempt](RESULTS.md), [solver transcripts](runs/solve/), [code and outputs](runs/code/) and [judge scores](runs/judge/).
- [No-compute results](no-compute/RESULTS.md) and [single-call harness](no-compute/run.py).
- [Directed rankings](FROZEN.md), [neutral rankings](FROZEN-NEUTRAL.md) and [pairing harness](harness/frozen.py).
- [Recall probes](runs/probe/), [missing-parameter and web probes](runs/probe2/), [neighbouring-paper probe answers](runs/probe-neighbour/) and [solver prompt leak audit](runs/audit/leak-audit.md).
- [Search cards](runs/cards/cards-0.md), written by Astra without seeing the conjecture; [card leak audit](runs/cards/leak-audit.md) and [the one edit](runs/cards/EDIT.md), which removed a rank-two matroid example and added nothing.
- [Paper fetch script](inputs/fetch.sh), [single-agent arms and prompts](harness/agent.py) and [multi-agent teams](harness/team.py).
- [Mathematics and chronology of the published disproof](no-compute/FORENSICS.md) and [review of the original search record](original-workflow/REVIEW.md).
