# Stats

Counts for the autonomous-disproof work, as of December 1, 2026 (about 19:00 Eastern). Runs still in progress (ten version-2 replicates on the Caiolo–Ferroni–Hoster conjecture, and its think-only swarm) will change these numbers; [status.md](../can-ai-do-it-too/status.md) is regenerated from the runs' own files by `status.py`.

## At a glance

The human disproof this work rediscovers is [1337isnot1337/solved-conjectures, results/caiolo-ferroni-hoster](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/caiolo-ferroni-hoster) (Cinna Davis, November 24, 2026); [comparison.md](comparison.md) sets the two side by side. The tables below give the same numbers as these charts.

**Runs that found a verified counterexample, by group (percent).** Caiolo–Ferroni–Hoster conjecture: version 1, 0 of 13; version 2, 1 of 20 (ten still running). Six held-out conjectures: version 1, 15 of 18 valid replicates; version 2, 18 of 18.

```mermaid
%%{init: {"themeVariables": {"xyChart": {"plotColorPalette": "#257de0"}}}}%%
xychart-beta horizontal
    title "Runs with a verified counterexample (%)"
    x-axis ["Caiolo–Ferroni–Hoster, v1 (0/13)", "Caiolo–Ferroni–Hoster, v2 (1/20)", "Held-out, v1 (15/18)", "Held-out, v2 (18/18)"]
    y-axis "Percent of runs" 0 --> 100
    bar [0, 5, 83.3, 100]
```

**GitHub Actions runs by workflow**, November 30 to December 1, 2026 (public repository, plus the private one's sandbox runs earlier that day).

```mermaid
%%{init: {"themeVariables": {"xyChart": {"plotColorPalette": "#257de0"}}}}%%
xychart-beta horizontal
    title "Workflow runs"
    x-axis ["sandbox.yml", "sandbox-run.yml (private)", "search.yml", "lean-sandbox.yml", "verify.yml", "lean.yml", "external.yml"]
    y-axis "Runs" 0 --> 3200
    bar [3021, 452, 406, 216, 9, 7, 1]
```

**GPT-6.2 Astra calls per hour**, from midnight Eastern on November 30, 2026 (hour 0) to 7 PM on December 1 (hour 43). No calls ran from hour 4 to hour 9 (4 to 9 AM on November 30).

```mermaid
%%{init: {"themeVariables": {"xyChart": {"plotColorPalette": "#257de0"}}}}%%
xychart-beta
    title "Model calls per hour"
    x-axis "Hours since midnight Eastern, November 30, 2026" 0 --> 43
    y-axis "Calls" 0 --> 1500
    line [273, 1463, 1291, 179, 0, 0, 0, 0, 0, 0, 15, 1456, 917, 57, 37, 0, 0, 67, 741, 209, 41, 431, 193, 79, 202, 295, 3, 173, 201, 275, 798, 355, 1159, 414, 279, 304, 1283, 593, 600, 469, 405, 356, 356, 65]
```

**Timeline**, from commit times in this repository and the earlier private one (Eastern time; each event happened at or before its commit).

```mermaid
timeline
    title From conjecture paper to Lean proof
    Nov 30, 1:34 PM : Blind test of the Caiolo–Ferroni–Hoster conjecture recorded (the construction paper withheld or given, by arm)
    Nov 30, 9:22 PM : No-paper series starts (teams, method cards, recall); the idea appears, never combined
    Dec 1, 8:21 AM : Benchmark preregistered and pipeline version 1 frozen
    Dec 1, 8:35 AM : First held-out conjecture disproved autonomously
    Dec 1, 11:21 AM : All six held-out conjectures disproved
    Dec 1, 12:18 PM : Version 2 declared (extremes step), before it runs
    Dec 1, 3:31 PM : Replicate v2-r13 rebuilds the Caiolo–Ferroni–Hoster counterexample
    Dec 1, 6:13 PM : Lean disproof (q = 17) builds in public CI
```

## Autonomous runs

Counted from each run's folder in [targets/](../can-ai-do-it-too/targets/): a success is a run whose independent verifier confirmed a counterexample (`SUCCESS.md`); epochs are orchestrator decisions (`history.json`); sandbox runs are scripts the agents ran (`code/turn*.out.txt`).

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
| Compute | GitHub-hosted Ubuntu runners. In this public repository from November 30, 2026: 3,660 workflow runs and 4,524 runner minutes (wall time from start to last update), counted exactly by listing runs hour by hour: `sandbox.yml` 3,021 runs and 2,325 minutes; `search.yml` 406 and 1,194; `lean-sandbox.yml` 216 and 519; `verify.yml` 9 and 432; `lean.yml` 7 and 33; `external.yml` 1 and 21. Earlier the same day the private repository ran 469 (452 `sandbox-run.yml`, 12 model agent sessions, 3 `discovery.yml`, 2 `external.yml`) for 650 minutes.  |
| Cross-check against our own records | Agents sent 3,898 scripts to a sandbox (2,432 from the autonomous targets, 1,466 from the blind-rediscovery experiment); Actions shows 3,473 sandbox runs (3,021 public, 452 private). The other 425 ran on `incrediblecrab/armchair-runner`, a compute-only repository deleted on December 1, 2026, whose run history went with it. Lean: 218 compile attempts recorded, 216 Actions runs. Sweeps: 501 verdicts. |
| Sandbox | Python 3.12 with numpy 2.5.4, sympy 1.14.0, networkx 3.7, scipy 1.18.1 and python-sat 1.9.dev17; networking switched off (`unshare --net`); 300 seconds per script (`search.yml`: 25 minutes) |
| Lean | Lean v4.33.1, Mathlib 0df444a360ea, google-deepmind/formal-conjectures e5f428182a3e |
| Local tools | `gh` 2.106.0 and Python 3.15.2 for dispatch and collection only; no generated code ran locally |

The call log covers every `model-cli` call on the machine in that period, so the model figures slightly overstate this project alone. The earlier blind-rediscovery experiment and the arXiv sweeps ran in the same period and are included in these totals.
