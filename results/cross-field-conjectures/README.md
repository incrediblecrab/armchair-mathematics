# Cross-field conjectures

**In plain words:** Our counterexample pipeline has so far read only mathematics papers. Physics, chemistry, economics and biology papers also state conjectures and open questions, some of them purely mathematical: a claim about every quantum state of a certain kind, every finite game, every reaction network. This folder measures how many such statements, from papers outside mathematics, meet the same standards as our mathematical work: one explicit finite object would refute it, the check is exact arithmetic, a Lean kernel could confirm it, a person can check it by hand, and nobody has settled it already. Phase A, recorded here, only harvests and triages. Phase B, a pilot of eleven counterexample runs, is preregistered in [prereg.md](prereg.md) and has not started.

## Why

Mathematics papers posted in the last months are crowded with AI groups searching for counterexamples ([../cited-open-conjectures/](../cited-open-conjectures/)). Papers in other fields state mathematical claims that fewer people test with exact search, but they also state many claims that no finite exact computation can refute: empirical laws, numerical observations, asymptotic or "generic" behaviour, and statements whose definitions the paper never writes down. Before spending search compute on these fields, we want to know how many statements survive each standard, field by field, and where the refutable ones live.

## Scope

Papers submitted to arXiv from October 1 to November 30, 2026 (the window of the earlier sweeps) in eight categories: quant-ph, cond-mat.stat-mech and cond-mat.str-el (physics); physics.chem-ph (chemistry); econ.TH and cs.GT (economics and game theory); q-bio.PE and q-bio.MN (biology). Each paper is counted once: under the field of its primary category when that is one of the eight; in its own row when its primary category is mathematical (math.*, math-ph, cs.DM), so that it does not stand in for the other fields; and otherwise (a hep-th or cs.LG paper cross-listed into one of the eight, say) under the field of the first of the eight it is listed in. Papers already listed by [../arxiv-sweeps/](../arxiv-sweeps/) or among the candidates of [../cited-open-conjectures/](../cited-open-conjectures/) are excluded.

## Pipeline

1. `harvest.py list cands`: one arXiv API listing per category, its length checked against the API's total, then candidate papers in two tiers. Tier 1 is the earlier sweeps' title-and-abstract cue (conjecture, open question or problem, "we ask whether", "remains open"), widened to the word "question". Tier 2 is a stricter cue in the body text before the reference list (no bare "question"), for papers tier 1 missed. Each paper records which cue matched.
2. `harvest.py fetch`: paper texts, one request every 3 seconds, as arXiv asks of automated clients, into a git-ignored folder. At that rate every text takes about 20 hours, so the order is: every tier-1 candidate, then a seeded random sample of 100 other papers per field (seed 20261204, `arxiv/tier2-pool.json`), then the rest. Tier 2 is reported on that sample.
3. `extract.py run report`: one GPT-6.2 Astra call per candidate paper, with the extraction prompt of [../arxiv-sweeps/run.py](../arxiv-sweeps/run.py) unchanged, including its paper header and its 600,000-character cut, so the statements are comparable with the 5,821 extracted there. Two differences: this harvest uses the effort `xhigh` where the first sweep used `high`, and the prompt's opening words, "You read one mathematics paper", are kept even though these papers are not mathematics papers, which may lead the model to skip empirical claims.
4. `triage.py run report`: one GPT-6.2 Astra call per paper, with the paper attached, for all its statements. It keeps the fields of [../cited-open-conjectures/triage.py](../cited-open-conjectures/triage.py) (origin, status, fame, whether one object refutes it, the cost of the check, near misses, promise) and adds six: (a) mathematical or empirical claim; (b) universal or existential; (c) the exact domain a witness would live in (ℤ, ℚ, a finite field, ℚ(i) or another number field, or "needs floating point"); (d) whether every definition is given in the paper, with verbatim quotes; (e) the witness size and whether a Lean kernel check looks feasible; (f) numerical, asymptotic, generic, large-N or approximate hedges. The statement and every definition are quoted verbatim, and a script locates each quote in the paper's text and gives its PDF page; a quote it cannot locate fails the statement. Kept, in this order: mathematical; universal and refutable by one object; exact domain, no hedge, definitions given and located; Lean kernel check feasible or plausible.
5. `prior.py queries search judge report`: for the survivors, before any compute. GPT-6.2 Astra names the object and writes search phrases for the object and the claim, not only the paper. The searches cover issues, pull requests and files of the public repositories where AI groups post solved conjectures (Javiops/conjeturas-resultados, mxym/math, 1337isnot1337/solved-conjectures, the-omega-institute/trureturing, lefttosolve2/open-math-agents, kolinhuang0427/open-math-results), DataCite (Zenodo included), OpenAlex and Semantic Scholar citers of the paper, and arXiv. A separate GPT-6.2 Astra call flags hits that may settle the statement; a person reads every flag and records the verdict in `prior-verdicts.tsv`. A search that failed is recorded as failed, not as no hits. A statement counts as open only after these searches, never because the model's triage said so.
6. `funnel.py`: the per-field tables and the token count in [funnel.md](funnel.md); the survivors and the notes on source coverage there are written by hand.

Every model call is logged in `calls.jsonl`: the stage, the paper or statement, the prompt's sha256 and length, the answer's length, the elapsed time and the input, output and reasoning tokens the model tool reports. Model answers are kept beside their stage (`extract/`, `triage/`, `prior/`). Paper texts are fetched, never committed.

## How to run

From this folder, with the model command-line tool named in `ARMCHAIR_MODEL_CLI`:

```sh
python3 -I harvest.py list cands
python3 -I harvest.py fetch          # resumable; about 20 hours for every text
python3 -I harvest.py cands          # again, once texts are on disk, for tier 2
python3 -I extract.py --pool run report
python3 -I triage.py run report
python3 -I prior.py queries search judge report
python3 -I prior.py --sids location-gate.txt queries search judge   # statements dropped only by the located-quote gate
python3 -I funnel.py
```

Every stage caches its answers, so a rerun only does what is missing. No generated code runs in phase A. Any later computation runs on this repository's Actions workflows, never locally.

## Phase B: counterexample pilot

Preregistered on December 4, 2026; no run has started. [selection.md](selection.md) chooses 11 of the 20 survivors as targets `x001` to `x011`: six statements from physics papers and five from economics and game theory papers, chosen for small exact witnesses and Lean checks that look feasible, with one heavier check (x005) kept for the economics spread. It gives the reasons for each target and for each statement not chosen, and the check of each statement against the rendered page. [prereg.md](prereg.md) fixes the targets, one replicate each, the frozen pipeline, the verifier and audit, the steps a claim must pass before it counts as a result, what is reported, and a load cap of six replicates at once.

- `targets/x0NN/`: `target.json` (arXiv version and label), the pipeline reader's `statement.md`, the recall probe `probe.md` and, for eight targets, `statement-corrected.md`, our reading added below the extracted statement. `targets/x0NN-r1/` is the replicate a run uses. Paper texts are fetched, never committed.
- `drive.py`: the cited sweep's driver, copied so that its targets, queue and state are this folder's. It imports `../can-ai-do-it-too/harness/auto.py` read-only and unchanged, and logs every model call's tokens to `run-calls.jsonl`.
- `audit.py`: the cited sweep's automatic audit of a verifier-confirmed claim, copied before any run.
- `statement-review/`: one GPT-6.2 Astra comparison per corrected statement with its paper, made before the corrections it led to.
- `queue.txt`: the eleven replicates, in order.

To run, after the preregistration is published, from this folder with the model command-line tool named in `ARMCHAIR_MODEL_CLI`:

```sh
python3 -I drive.py schedule queue.txt 6     # at most six replicates at once; resumable
python3 -I audit.py all                      # after a verifier-confirmed claim
```

## Status

Phase A finished on December 4, 2026; the funnel, the survivors and the notes on each field are in [funnel.md](funnel.md). Phase B is preregistered and has not started. Nothing here is a result, and no counterexample search has run.

- **Harvest:** 7,537 papers listed in the eight categories, of which 7,454 were not in the earlier sweeps. 670 papers had a title-or-abstract cue and were all extracted. A seeded pool of 499 other papers added 127 more with a cue only in the body.
- **Triage:** GPT-6.2 Astra extracted 3,506 statements. Its triage judged 2,495 mathematical, 314 universal, 78 exact, defined and unhedged, and 63 Lean-feasible.
- **After prior work and reading:** the prior-work searches found 15 of the 63 already settled or claimed settled, mostly in Zenodo deposits and AI-group repositories from the same weeks. Reading the rest on the rendered page kept 20 statements in 17 entries. As printed, 14 are universal claims and 6 are questions or expectations whose universal reading is ours. By field:
  - 11 from physics: 8 in quant-ph papers, 2 in cond-mat.stat-mech and 1 in hep-th;
  - 7 from economics and game theory, all in cs.GT;
  - none from biology: the one candidate, about cellular automata, was dropped on reading and kept as a lead;
  - 2 from mathematics papers cross-listed into these categories.
- **Chemistry:** none survived. Of 544 physics.chem-ph papers, no statement got past the universal column.

Three fixes were made during the run, each recorded in the scripts:
- `export.arxiv.org` refused some PDFs with HTTP 406, so the fetch falls back to the main site.
- DataCite's default query requires every word, which left most searches empty, so queries now ask for any word ranked by relevance; the `--redo-datacite` option reran them.
- pdftotext interleaves two-column pages, so quotes may also match in order rather than contiguously.
