# arXiv conjecture sweeps

**In plain words:** Do any rules proposed in recent math papers fail in even one case? An AI wrote search programs for 300 claims; they reported possible exceptions to 119. Most reports did not survive checking, but 18 were checked by hand against the papers: 11 hold, five hold only in a weak or degenerate sense, and two were already known. None has been reviewed by the papers' authors or by other experts.

These sweeps search for counterexamples to conjectures in recent arXiv papers. `harvest.py` selects papers whose titles or abstracts mention a conjecture or open question. It fetches paper texts into `papers/`; the texts are never committed. GPT-6.2 Astra extracts statements and scores them for exact search. `run.py` ranks the candidates and asks Astra to write a kill-test script for each queued statement.

## Status on December 2, 2026

The [pilot report](report.md) records 915 candidate papers and the first 50 conjectures. The [queue](queue.json) has 300 entries. The counts below come from `kill/*/verdict.json` only: `counterexample` means the search reported a witness, and `none_found` applies only to the range searched.

| Sweep | Queue indices | Queued | `counterexample` | `none_found` | `error` | No verdict |
|---|---|---:|---:|---:|---:|---:|
| 1 | 0–49 | 50 | 22 | 27 | 1 | 0 |
| 2 | 50–149 | 100 | 44 | 51 | 1 | 4 |
| 3 | 150–299 | 150 | 53 | 94 | 1 | 2 |
| Total | 0–299 | 300 | 119 | 172 | 3 | 6 |

Of the 119 reported witnesses, 62 passed the independent checker and three paper audits ([audit.md](audit.md), [red-team.md](red-team.md), [paper-check.md](paper-check.md)), and [triage](triage.md) shortlisted 18 for checking by hand. Those 18 were read against the rendered papers and recomputed with independent code ([leads.md](leads.md), [hand-checks.md](hand-checks.md)):

- **Hold (11):** #10, #17, #34, #55, #60, #68, #116, #128, #167, #196, #265. Eleven have their own folder with an exact gate: [Chen's infinite q-log-convexity conjectures](https://github.com/incrediblecrab/armchair-mathematics/tree/chen-infinite-q-log-convexity/results/chen-infinite-q-log-convexity) (#116, since found to be already known from a Zenodo note by Dylan Z. Liu, deposited October 18, 2026; which also refutes Chen's Conjecture 1.8), [Gan–Tan–Huang](https://github.com/incrediblecrab/armchair-mathematics/tree/gan-tan-huang-path-threshold/results/gan-tan-huang-path-threshold) (#17), [Hlavinka](https://github.com/incrediblecrab/armchair-mathematics/tree/hlavinka-weak-boolean-patterns/results/hlavinka-weak-boolean-patterns) (#34), [Latin tableaux](https://github.com/incrediblecrab/armchair-mathematics/tree/latin-tableaux-monotonicity/results/latin-tableaux-monotonicity) (since found to be already known: kolinhuang0427/open-math-results, November 27, 2026) (#55), [double q-binomial quotients](https://github.com/incrediblecrab/armchair-mathematics/tree/q-binomial-double-quotient/results/q-binomial-double-quotient) (#60), [normal complexes and the Hirsch bound](https://github.com/incrediblecrab/armchair-mathematics/tree/normal-complexes-hirsch-fd1/results/normal-complexes-hirsch-fd1) (#128), [ball growth](https://github.com/incrediblecrab/armchair-mathematics/tree/ball-growth-concavity/results/ball-growth-concavity) (#167), [pattern-count cutoff](https://github.com/incrediblecrab/armchair-mathematics/tree/pattern-count-cutoff/results/pattern-count-cutoff) (#10, since found to be already known: 1337isnot1337/solved-conjectures, November 26, 2026), [one-coloured sublattices, f(11) ≥ 7](https://github.com/incrediblecrab/armchair-mathematics/tree/monochromatic-sublattice-f11/results/monochromatic-sublattice-f11) (#68, since found to be already known: trureturing, October 9, 2026, with Lean), [learner mistake means](https://github.com/incrediblecrab/armchair-mathematics/tree/learner-mistake-mean/results/learner-mistake-mean) (#196) and [Garsia–Haiman modules and distributivity](https://github.com/incrediblecrab/armchair-mathematics/tree/garsia-haiman-distributive-lattice/results/garsia-haiman-distributive-lattice) (#265, since found to be already known: disproved with Lean on November 30, 2026 in Javiops/conjeturas-resultados).
- **Hold only weakly (5):** #41, #148, #155, #171 and #281 refute a remark, a literal wording the authors' own code does not use, a trivial zero, or a single misprinted example.
- **Already known (2):** #115 is Example 5.1 of the paper's own reference [18]; #120 was refuted in August 2026 by Knor, Sedlar and Škrekovski ([arXiv:2608.17851](https://arxiv.org/abs/2608.17851)).

## Pipeline

From this folder, the commands for the pilot are:

1. `python3 -I harvest.py --cat math.CO --from 20261001 --to 20261130` selects the papers and fetches their texts.
2. `python3 -I run.py --top 50 extract rank scripts` extracts, ranks, and writes exact kill tests. `--top` sets the cumulative queue size; later sweeps extend the queue without renumbering entries.
3. `python3 -I dispatch.py` runs pending scripts on this repository's `search.yml` workflow with networking off and saves each verdict beside its script.
4. `python3 -I run.py verify` writes independent checkers in separate Astra calls using only the extracted statement and witness. Run `python3 -I dispatch.py` again to execute them.
5. `python3 -I run.py report` writes the search report. `python3 -I audit.py --reps 3 run report` requests three independent readings of each claim against the full paper: a search and its checker can agree on a misread statement.

This folder will be split into one folder per sweep.
