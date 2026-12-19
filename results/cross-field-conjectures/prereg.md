# Preregistration: phase-B counterexample pilot

Written on December 4, 2026, before any phase-B run. It is published before the first run, and nothing in it is changed afterwards. Later changes are dated amendments, appended below this text and written before the runs they affect.

## Question

Phase A ([funnel.md](funnel.md)) found 20 statements in physics, economics and game theory papers that one finite object would refute, with an exact check. The pilot asks whether the counterexample pipeline that has worked on mathematics papers finds verified counterexamples to such statements. It also asks how often each step after the verifier (hand check, Lean, prior work, statement review) removes a claim. It is a pilot: eleven targets, one attempt each. It gives counts, not rates that generalise.

## Fixed before any run

- **Targets:** the eleven statements `x001` to `x011` in [selection.md](selection.md). Each has an arXiv version and a label in `targets/x0NN/target.json`, and the statement its run reads in `targets/x0NN-r1/statement.md`, whose SHA-256 is listed in selection.md. Eight of the eleven read a corrected statement (`statement-corrected.md`): the pipeline's own extraction, unchanged, followed by a paragraph marked as added by a person, giving our reading where it differs from the print or a definition the extraction lacks. This is human input beyond the paper and the label. The other three read the pipeline's extraction as it is.
- **Replicates:** one per target, `x001-r1` to `x011-r1`, in the order of [queue.txt](queue.txt).
- **Pipeline:** version 2 of `../can-ai-do-it-too/harness/auto.py`, imported read-only and unchanged. It is pinned at git blob `d17d074d413a8a4b7038db19ef15d471fd39bd57` (SHA-256 `0352cdb5891024a7ed5a36d86287c533fd0b4a9bdf2afd5e911bae5fe391d01e`), last changed in commit `620054dd5` on December 2, 2026. Everything in it is as frozen: GPT-6.2 Astra for every role, its prompts, roles and actions, and a budget of 14 epochs and 500 sandbox runs per replicate. The orchestrator decides everything after the start. The pipeline has no web access, and the prompts never say whether a counterexample exists.
- **Infrastructure:** this folder's `drive.py`, a copy of the cited sweep's. It changes only how jobs are dispatched and logged, as its docstring lists: a limit on sandbox jobs in flight, one shared poll of the run list and a pause when the API quota is low, the sandbox-run count kept across restarts, and per-call token logging to `run-calls.jsonl`. Every script the pipeline writes runs on this repository's `sandbox.yml` Actions workflow, with networking off and a 300-second limit, never on a local machine.
- **Load cap:** at most six replicates at once (`MAX_REPLICATES` in drive.py, which also caps the scheduler's K and its K file), and at most six sandbox jobs in flight from this folder (`SANDBOX_SLOTS`, default 6). New dispatches pause while fewer than 1,000 GitHub API requests remain in the hour. The account's API quota of 5,000 requests per hour is shared with the cited-conjecture sweep and other work.
- **Verifier:** the pipeline's own. Any candidate the analyst names is rebuilt from its construction alone by a fresh call and checked exactly on the sandbox. A confirmed one ends the run with `SUCCESS.md`.
- **Audit:** this folder's `audit.py`, a copy of the cited sweep's (its third amendment). It makes two separate GPT-6.2 Astra calls, neither shown the run's transcripts. One writes an independent exact check that runs on the sandbox. The other lists every hypothesis or convention of the statement that the witness might violate. The one change from the cited copy, made now, is that its hypothesis prompt describes the paper as the paper posing the statement rather than a paper citing it from earlier work. The audit decides nothing.
- **Before the first run:** each target gets the full prior-work check that the cited sweep's fourth amendment requires and that funnel.md records as still outstanding. That means the papers citing the source, older literature on the same object (above all for x005, whose bound goes back to a 2018 post by Fijalkow and is studied by Bose et al.), the issues, pull requests and file trees of the AI-result repositories, Zenodo and lefttosolve. A target found settled is not run and is reported as dropped for prior work. Dropping a target this way is allowed; adding one is not.
- **Withheld:** phase A's triage proposed a specific payoff for x008's question, and funnel.md records witness-size estimates for every survivor. None of these is in any statement file or prompt. If a run finds the object the triage proposed, the report says so.

## What counts as a result

A claim moves through these steps in order. It counts as a result only after the last.

1. **Verifier-confirmed:** `SUCCESS.md` in the replicate folder. This is a lead, nothing more.
2. **Hand-checked:** the audit runs, then a person reads the statement on the rendered page of the source and recomputes the witness with independent code on the sandbox, checking every hypothesis, not only the conclusion. The verdict goes in `hand-checks.md`.
3. **Lean on Actions:** the refutation is formalised and compiled by this repository's public Lean workflows, never on a local machine. It goes in its own results folder with an exact gate.
4. **Prior work and novelty:** later arXiv versions of the source, its citing papers, the AI-result repositories, Zenodo, lefttosolve and a web search, all for this witness and this statement. A claim found earlier elsewhere is reported as known, with the source.
5. **Independent statement review:** a reviewer who has not seen the run reads the statement the run tested and the paper's printed statement. The reviewer decides whether the witness refutes what the paper states, only our corrected reading, or neither. For the three questions read as universal (x006, x008, x011), a witness answers the paper's question and contradicts nothing the paper asserts. It is reported that way.

## What is reported

Every outcome is reported, whatever it is.

- **The funnel:** phase A's columns, continued as targets run, verifier-confirmed, hand-checked, compiled in Lean, new after prior work, and passing the statement review.
- **A table with one row per target:** field, source and label, whether the run read the extracted or the corrected statement, the outcome, epochs, sandbox runs, model calls and tokens, and the closest attempt named in the research log. The outcome is one of: verified counterexample, completed without one, invalid input, infrastructure failure, unfinished, or dropped before its run for prior work.
- **Corrected inputs reported apart:** runs on corrected statements are counted apart from runs on the extracted ones.
- **Tokens:** model calls and tokens are taken from `run-calls.jsonl`, as the model tool reports them per call. A call that reported no usage is counted as such, never estimated.
- **Labels:** an outcome is labelled by the field of its source paper, as "a mathematical statement from a physics paper" or "a mathematical statement from an economics and game theory paper". It is never "a physics conjecture" or "an economics conjecture".
- **Empty runs:** a run that finds nothing says nothing about the statement beyond what it searched.

## What is not done without an amendment

No further replicates, targets or phases are added unless a dated amendment, written before those runs, says so. This includes the cited sweep's rules for second replicates, near-miss replicates, paired replicates with a retrieved second paper, and comparisons with original sources. None of them applies here automatically. An amendment says why it was written and what had been seen when it was written, and its runs are reported apart.
