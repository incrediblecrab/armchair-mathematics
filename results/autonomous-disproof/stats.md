# Stats

Counts for the autonomous-disproof work, as of December 1, 2026 (about 19:00 Eastern). Runs still in progress (ten version-2 replicates on the Caiolo–Ferroni–Hoster conjecture, and its think-only swarm) will change these numbers; [status.md](status.md) is regenerated from the runs' own files by `status.py`.

## Autonomous runs

Counted from each run's folder in [targets/](targets/): a success is a run whose independent verifier confirmed a counterexample (`SUCCESS.md`); epochs are orchestrator decisions (`history.json`); sandbox runs are scripts the agents ran (`code/turn*.out.txt`).

| Group | Runs | Successes | Finished | Epochs | Sandbox runs |
|---|---:|---:|---:|---:|---:|
| Caiolo–Ferroni–Hoster conjecture, version 1 | 13 | 0 | 13 | 182 | 824 |
| Caiolo–Ferroni–Hoster conjecture, version 2 | 20 | 1 (v2-r13) | 10 | 208 | 1,094 |
| Six held-out conjectures, version 1 (valid replicates) | 18 | 15 | 18 | 18 | 59 |
| Six held-out conjectures, version 1 (invalid: placeholder label) | 6 | 0 | 6 | 6 | 0 |
| Six held-out conjectures, version 2 | 18 | 18 | 18 | 18 | 70 |

Think-only swarm (one exact program per model call): 25 calls on each held-out conjecture, all six confirmed; 47 of 100 calls so far on the Caiolo–Ferroni–Hoster conjecture, none confirmed.

## Models, tokens and compute

Measured from our model-call log (which records requests and prompt sizes but not output tokens) and the repository's Actions history, November 30 to December 1, 2026.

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

The call log covers every `model-cli` call on the machine in that period, so the model figures slightly overstate this project alone. The earlier blind-rediscovery experiment and the arXiv sweeps ran in the same period and are included in these totals.
