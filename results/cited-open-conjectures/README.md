# Cited open conjectures

**In plain words:** Recent math papers often mention older conjectures that are still unsolved. This folder takes those older conjectures, keeps the ones that a single computed example could disprove, and runs the same AI system that rediscovered a hard published counterexample on them. Nothing here is a result until a person has checked it against the paper and the literature.

## Why this band

As of December 2, 2026, the two ends of the range are crowded. Famous conjectures that one example could break are attacked by well-resourced AI groups: the real-rootedness of matroid Kazhdan–Lusztig polynomials fell in July 2026 to an example first found by an AI agent ([arXiv:2607.24186](https://arxiv.org/abs/2607.24186)), and Erdős problem #993 has a claimed full proof ([arXiv:2610.07943](https://arxiv.org/abs/2610.07943)). Conjectures posed in papers from the last few weeks are listed and attacked at scale by [lefttosolve](https://lefttosolve.com). In between are conjectures a few years old, still cited as open, that fewer people search. The first sweep's strongest lead was of this kind: W. Y. C. Chen's 2008 conjecture that the longest-increasing-subsequence polynomials are infinitely q-log-convex fails at the third iterate ([../chen-infinite-q-log-convexity/](../chen-infinite-q-log-convexity/)).

## Pipeline

1. `pick.py`: from the 5,821 statements GPT-6.2 Astra extracted from 910 papers posted October 1 to November 30, 2026 ([../arxiv-sweeps/](../arxiv-sweeps/)), keep the 913 that a paper cites from earlier work, that one object would refute, and whose small cases can be checked exactly; mark the 59 the first sweep already searched.
2. `triage.py`: one GPT-6.2 Astra call per candidate, from memory only: origin, status, how famous, whether one object refutes it, how cheap the check is, near misses, and a promise score. Kept: open or unknown, refutable by one object, not famous. Output `triage.json` and `shortlist.md`. The model's statements about status are leads, not facts.
3. Selection by hand ([selection.md](selection.md)): from the shortlist, the 51 conjectures with promise at least 6 and a cheap exact check, excluding famous problems, statements that need non-finite objects, and the first sweep's existing counterexamples. Each target is the citing paper with the label it gives the statement (`targets/<slug>/target.json`, arXiv identifier and label only); resolving origins by exact title through the arXiv API matched none of the first 22 and was dropped. Where the citing paper only mentions a conjecture without stating it, the target is the original paper if it is on arXiv, otherwise it is dropped.
4. `drive.py prep`: the pipeline's own reader extracts the statement and definitions (`statement.md`), and a recall probe asks the model, without the paper, whether the statement is known to be false (`probe.md`). A person reads both before any run. A target whose probe gives a counterexample is checked against the literature first.
5. `drive.py schedule`: the frozen version-2 pipeline of [../can-ai-do-it-too/](../can-ai-do-it-too/) runs on each target, every script on this repository's `sandbox.yml` with networking off. `status.py` writes `status.md` from the run folders.

## Rules, fixed before the first run

- The pipeline is `../can-ai-do-it-too/harness/auto.py`, version 2, with its prompts, roles, actions and budgets unchanged (14 epochs, 500 sandbox runs). `drive.py` changes only infrastructure: a limit of 16 sandbox jobs in flight across all processes, one shared cached poll of the run list, a sandbox-run count that survives restarts, and replicates that share the statement a person has checked.
- Breadth first: one replicate per target. Further replicates (up to three more) go to targets whose research log records a near miss, chosen from the logs, not from the outcome.
- A verifier-confirmed counterexample (`SUCCESS.md`) is a lead. It becomes a result only after a person reads the statement on the rendered paper, recomputes the witness with independent code on the sandbox, and checks arXiv versions, citing papers, lefttosolve and a web search for prior work. Results get their own folder with an exact gate.
- Reported by replicate: verified counterexamples, completed runs without one, invalid inputs, infrastructure failures and unfinished runs are counted separately. A run that finds nothing says nothing about the conjecture beyond what it searched.

## Amendment, December 2, 2026, before any phase-2 run

Written after round 1 had started (14 of 44 replicates begun, four verifier-confirmed counterexamples, hand checks below) and before any run below. It adds runs; it changes no round-1 run and no rule above. Phase 2 is reported apart from round 1.

- **Why.** In the Caiolo–Ferroni–Hoster test the frozen pipeline found the counterexample in 1 of 20 replicates given only the conjecture's paper, while single solvers given the paper that supplied the construction as well succeeded in 4 of 4, and the model, given a list of papers, picked that paper first in 19 of 20 neutral rankings ([../caiolo-ferroni-hoster-ai-rediscovery/](../caiolo-ferroni-hoster-ai-rediscovery/)). Round 1 gives one replicate per target, and the right second paper was worth more than any number of extra replicates there.
- **Phase 2, applied to every target whose replicate r1 finishes without a verifier-confirmed counterexample, whatever its log says:** one more plain replicate (`-r2`, same inputs as r1) and one paired replicate (`-p1`). The near-miss rule above still applies on top.
- **The paired replicate's second paper is chosen by the model, never by a person** (`retrieve.py`). Astra, given only `statement.md`, writes six keyword queries; the OpenAlex search API returns up to 40 works for each (the arXiv API refused this machine's requests with HTTP 403 on December 2, 2026, so this replaces the arXiv search written in the first version of this amendment, before any paired run); the citing paper itself is removed; Astra, given the statement and the shuffled titles and abstracts, ranks the ten most useful for finding a counterexample and lists any that appear already to settle the statement. Works without an arXiv copy stay in the list, for the ranking and the novelty flag, but only an arXiv paper can be the second paper: the top-ranked one's text is appended after the citing paper's under a heading saying it was retrieved automatically and is not the source of the statement (citing paper cut at 250,000 characters, second paper at 150,000, inside the pipeline's 400,000-character limit). Queries, candidates and ranking are saved in the replicate's `retrieval/` folder. The pipeline, its prompts and budgets are unchanged; only the paper text differs.
- **A paper flagged as already settling the statement** goes to a person as a novelty check; the paired run still runs.
- Statement fidelity (`fidelity.py`, `fidelity.md`): one Astra call per target compares the extracted statement with what the citing paper says about the original, so that a person reads the riskiest originals first. It changes no run. The first hand checks are why: c0061 refuted only the citing paper's paraphrase of Stanley's conjecture, and c0110 only the citing paper's printed form of Saegusa's.

## Second amendment, December 2, 2026, before the runs it adds

By 8:45 AM three of the six verifier-confirmed counterexamples had failed the hand check for the same reason: the extracted statement, faithful to the citing paper, had dropped a hypothesis of the original (a fixed number of variables for c0061, generic labelings for c0399, connectedness for c0522), and the witness used exactly that gap. The verifier's own reason named the gap in two of them. Such a run stops at its first epoch, and under the first amendment its target would get no phase 2, so the conjecture would be left untested.

- For such a target a person writes `targets/<cid>/statement-corrected.md`: the extracted statement unchanged, followed by a paragraph marked as added by a person that quotes the missing hypothesis from the original source and cites the hand check. The run folders `-r2` and `-p1` use it as their statement, and `retrieve.py` searches with it. The pipeline is unchanged.
- This is human input beyond the paper and the label, and is reported as such: phase-2 runs on corrected statements are counted apart from the other phase-2 runs.
- It is applied to c0061, c0399 and c0522 now, and to any later run whose hand check finds the same failure.

## Third amendment, December 2, 2026, before the runs it adds

- **Second tranche.** The 44 shortlisted candidates with promise 5 and a cheap exact check (`decidable_check` at least 2), with the same exclusions by hand as the first selection ([selection.md](selection.md)), are prepared the same way (reader, recall probe, a reading of both before any run) and listed in [selection-2.md](selection-2.md). Each gets one round-1 replicate, queued after the first tranche's, and then phase 2 under the same rules. Reported apart from the first tranche.
- **Automatic audit of every verifier-confirmed counterexample** (`audit.py`), before the hand check and in addition to it. Two separate Astra calls, neither shown the run's transcripts: one, given the statement and the construction only, writes an independent check program that runs on `sandbox.yml`; the other, given the citing paper and the construction, lists every hypothesis or convention of the original conjecture that the witness might violate (connectedness, genericity, a fixed number of variables, normalizations). Output in `audit/<run>.md`. It is calibrated on the first eight claims, whose hand-check verdicts are known: it must flag c0061, c0399 and c0522. It decides nothing; the hand check does.

## Hand checks

[hand-checks.md](hand-checks.md) records each verifier-confirmed counterexample checked by hand against the rendered source, recomputed with independent code on the sandbox, and searched for prior work. Three survived and have their own folder with an exact gate: [De Loera–McAllister, types C₃ and C₄](../de-loera-mcallister-lr-quasipolynomial/) (c0035), [alternating words and deletion-channel entropy](../alternating-word-entropy/) (c0105) and [Saegusa's Conjecture 23 as printed in arXiv:2610.36127v1](../saegusa-trace-minimal/) (c0110; the original paper was unreachable). c0061 refuted only the citing paper's paraphrase of Stanley's conjecture and counts as an invalid input.

## Files

- [status.md](status.md): progress, regenerated by `status.py`.
- `candidates.json`, `triage/`, `triage.json`, [shortlist.md](shortlist.md), [selection.md](selection.md): stages 1 to 3; `dropped/` holds the targets removed after reading their statements.
- `targets/<slug>/`: one folder per target and `targets/<slug>-r<k>/` per replicate, with every model answer, script and output. Paper texts are fetched, never committed.
