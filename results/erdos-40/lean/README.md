# `lean/` — Lean proofs for Erdős #40

**Objective.** Machine-check Theorem A, the $B_2[g]$ reductions and Theorem B of [`../notes.md`](../notes.md) §2 to §4 against formal-conjectures' own definitions, using no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. Neither `erdos_40` nor its weaker variant is proved or disproved here; Theorem B excludes only the powers $N^{\epsilon}$ and what dominates them from the answer set.

**Inputs.** formal-conjectures at the pinned commit, vendored in the repository's `lean/vendor/formal-conjectures`; its `40.lean` states the problem, and its `upstream.sha256` names the commit and hashes the files. Mathlib is in `lake-manifest.json`, Lean in `lean-toolchain`.

**Run.** `./verify.sh`; exit 0 = pass. `./plants.py` plants defects to test it. `lean.yml` runs both; `../notes.md` §8 says what each step checks and records their last run.

| file | contents |
|---|---|
| `Erdos40.lean` | the library root |
| `Erdos40/` | the Lean sources; its README describes each file |
| `Probe.lean` | the axiom and statement probe, run in a separate process |
| `verify.sh` | the checks |
| `plants.py` | the planted-defect harness; writes `../results/lean_plants.json` and `.log` |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | the path to the vendored formal-conjectures, every package revision, and the Lean release |
