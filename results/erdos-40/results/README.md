# `results/` — the committed outputs

**Objective.** The outputs [`../notes.md`](../notes.md) reports, so `../src/final_check.py` can check the documentation without rerunning anything.

**Inputs.** The stages of `../scripts/reproduce.sh`, each of which overwrites its files; `lean.yml` runs the `lean` and `plants` stages.

| file | stage | contents |
|---|---|---|
| `greedy_b2g.json` | `greedy` | the checkpoints of §6, posted and computed numbers, the checks run, and the hashes of program, checker and list |
| `greedy_b2g_g2.txt` | `greedy` | the greedy $B_2[2]$ set as far as it was computed, one term per line |
| `theorem_b_check.json` | `thmb` | the tables of §4 |
| `lean_verify.log` | `lean` | `lean/verify.sh` on GitHub Actions: date, Lean release, platform and run, its output, time, memory, and the hashes of the files checked |
| `lean_plants.json`, `lean_plants.log` | `plants` | each planted-defect case of §8, its verdict and output, from the same job |
| `lean_verify-2026-11-01.log`, `lean_plants-2026-11-01.json`, `lean_plants-2026-11-01.log` | | the superseded local run, kept |
| `final_check.log` | `final` | the gate's report; its last line counts checks and plants |

`fetch.log`, from the `fetch` stage, lists the hashes of the downloads and is not committed.
