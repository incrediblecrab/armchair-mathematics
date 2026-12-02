# arXiv conjecture sweeps

**In plain words:** Do any rules proposed in recent math papers fail in even one case? An AI wrote search programs that flagged possible exceptions to 39 of the 300 claims on the list. For 43 other claims, the programs found no exception among the cases they tried. Two tests failed, and 216 claims had no recorded result. Checks supported some of the first 22 reports, but others repeated known examples or tested the wrong rule. Two examples were checked by hand, but neither has been formally reviewed by other experts.

These sweeps search for counterexamples to conjectures in recent arXiv papers. `harvest.py` selects papers whose titles or abstracts mention a conjecture or open question. It fetches paper texts into `papers/`; the texts are never committed. GPT-6.2 Astra extracts statements and scores them for exact search. `run.py` ranks the candidates and asks Astra to write a kill-test script for each queued statement.

## Status on December 1, 2026

The [pilot report](report.md) records 915 candidate papers and the first 50 conjectures. The [queue](queue.json) now has 300 entries. The counts below come from `kill/*/verdict.json` only: `counterexample` means the search reported a witness, and `none_found` applies only to the range searched.

| Sweep | Queue indices | Queued | `counterexample` | `none_found` | `error` | No verdict |
|---|---|---:|---:|---:|---:|---:|
| 1 | 0–49 | 50 | 22 | 27 | 1 | 0 |
| 2 | 50–149 | 100 | 17 | 16 | 1 | 66 |
| 3 | 150–299 | 150 | 0 | 0 | 0 | 150 |
| Total | 0–299 | 300 | 39 | 43 | 2 | 216 |

The [paper-level audit](audit.md) covers the 22 claims from sweep 1. Thirteen received three `genuine` judgments; one more received two, with no third judgment recorded. Five were unanimously marked `known`, one `misformalized`, and one `unclear`; the remaining claim split between `misformalized` and `unclear`.

## Two unrefereed leads

[leads.md](leads.md) records two witnesses checked by hand against the rendered papers. Neither is a refereed result.

- **Entry 17: Zhiyong Gan, Zhiliang Tan, and Yi Huang's Conjecture 1.7 on a degree threshold forcing a long path** ([arXiv:2611.22824v1](https://arxiv.org/abs/2611.22824v1)). With $k=d=9$, the complete bipartite graph $K_{4,9}$ has four vertices of degree at least nine, exceeding the threshold $254/73$. A path alternates between the parts, so the longest has nine vertices rather than the required ten.
- **Entry 34: Josephine Hlavinka's Conjecture 5.5 that weak $k$-booleanness is a pattern avoidance condition** ([arXiv:2611.12751v1](https://arxiv.org/abs/2611.12751v1)). The permutation $(5,6,4,3,7,11,10,9,8,2,1)$ has a reduced word using each of its ten generators exactly three times. Deleting the entry 7 leaves a pattern with 28 inversions, but nine generators used at most three times allow only 27 swaps. Thus the permutation is weakly 3-boolean and its pattern is not.

## Pipeline

From this folder, the commands for the pilot are:

1. `python3 -I harvest.py --cat math.CO --from 20261001 --to 20261130` selects the papers and fetches their texts.
2. `python3 -I run.py --top 50 extract rank scripts` extracts, ranks, and writes exact kill tests. `--top` sets the cumulative queue size; later sweeps extend the queue without renumbering entries.
3. `python3 -I dispatch.py` runs pending scripts on this repository's `search.yml` workflow with networking off and saves each verdict beside its script.
4. `python3 -I run.py verify` writes independent checkers in separate Astra calls using only the extracted statement and witness. Run `python3 -I dispatch.py` again to execute them.
5. `python3 -I run.py report` writes the search report. `python3 -I audit.py --reps 3 run report` requests three independent readings of each claim against the full paper: a search and its checker can agree on a misread statement.

This folder will be split into one folder per sweep.
