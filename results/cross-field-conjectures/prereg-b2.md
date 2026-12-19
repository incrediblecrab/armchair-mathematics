# Preregistration amendment: phase-B2 counterexample pilot

Written on December 4, 2026, before any phase-B2 run. It is a dated amendment to [prereg.md](prereg.md), which provides that further targets or phases are added only by such an amendment, written before the runs it affects. It is published before the first B2 run, and nothing in it is changed afterwards; later changes are further dated amendments appended below. prereg.md itself is unchanged, and B2 is reported apart from the first pilot (B1).

## Why it was written, and what had been seen

Phase A2 (operations research, four survivors, [funnel.md](funnel.md) entries 18 to 21) and phase A3 (every remaining arXiv field, seventeen survivors, [phase-a3/funnel-a3.md](phase-a3/funnel-a3.md)) ran after prereg.md was written and found 21 statements that no B1 target covers. B2 asks the same question as B1 of these: whether the counterexample pipeline finds verified counterexamples to them, and how often each step after the verifier removes a claim.

When this amendment was written, the B1 pilot had been running since 9:20 AM. Its state, from the replicate folders and [hand-checks.md](hand-checks.md):

- x002 was dropped before its run for prior work ([prior-pilot.md](prior-pilot.md)).
- x008-r1 ended with `SUCCESS.md` (1 epoch, 2 sandbox runs). The hand check in hand-checks.md gives HOLDS for our universal reading. There is no Lean proof yet, and the claim has not passed the later steps of prereg.md.
- x003, x004, x005, x006 and x011 finished without a confirmed counterexample.
- x007-r1 and x009-r1 finished without a counterexample after one or two epochs, with the orchestrator stopping because it argued that the statement is true. x011-r1 stopped after eleven epochs with the same kind of argument for its qubit case. The arguments are in `targets/x007-r1/FINAL.md`, `targets/x009-r1/history.json` (epoch 1, the reason for "stop"; its FINAL.md log is empty) and `targets/x011-r1/FINAL.md`. For x007 a proof check and a prior-work search are recorded in [prior-x007.md](prior-x007.md). None of the three has been formalised in Lean.
- x001-r1 and x010-r1 were still running.

These outcomes did not choose the B2 targets, except that they were the reason for the rule on claimed proofs below. [selection-b2.md](selection-b2.md) gives the selection criteria and the reasons for each choice; the prior-work check is in [prior-b2.md](prior-b2.md).

## Fixed before any B2 run

- **Targets:** the statements `y001` to `y010` in [selection-b2.md](selection-b2.md), less any dropped there for prior work before its run. Each has an arXiv version and a label in `targets/y0NN/target.json`, and the statement its run reads in `targets/y0NN-r1/statement.md`, whose SHA-256 is listed in selection-b2.md. Nine of the ten read a corrected statement (`statement-corrected.md`): the pipeline's own extraction, unchanged, followed by a paragraph marked as added by a person, giving our reading where it differs from the print or a definition the extraction lacks. This is human input beyond the paper and the label. y007 reads the pipeline's extraction as it is.
- **Replicates:** one per target, `y0NN-r1`, in the order of [queue-b2.txt](queue-b2.txt).
- **Pipeline, verifier, audit and infrastructure:** exactly as in prereg.md. Version 2 of `../can-ai-do-it-too/harness/auto.py`, imported read-only and unchanged, pinned at git blob `d17d074d413a8a4b7038db19ef15d471fd39bd57` (SHA-256 `0352cdb5891024a7ed5a36d86287c533fd0b4a9bdf2afd5e911bae5fe391d01e`; checked again on December 4, 2026, when this amendment was written); GPT-6.2 Astra for every role, a budget of 14 epochs and 500 sandbox runs per replicate, no web access, prompts that never say whether a counterexample exists. This folder's `drive.py` and `audit.py`, unchanged. Every script the pipeline writes runs on this repository's `sandbox.yml` Actions workflow, with networking off and a 300-second limit, never on a local machine.
- **Load cap, shared with B1:** at most six replicates at once across B1 and B2 together, and at most six sandbox jobs in flight from this folder (`SANDBOX_SLOTS`; the slot locks in `.state/slots/` are shared by every process, so B1 and B2 jobs share the six). B2 replicates start only as B1 replicates finish. Each scheduler counts only the replicates in its own queue, so the cap is kept by the command line, not by the code: B2's scheduler is started as `drive.py schedule queue-b2.txt K` with K equal to six minus the number of B1 replicates still running. `.state/k` is read by both schedulers, so it is not written while B1's scheduler is still running; once B1's scheduler has exited, K may be raised to six by writing 6 to `.state/k`. New dispatches pause while fewer than 1,000 GitHub API requests remain in the hour, as in B1.
- **Token log:** the B2 runs' model calls are logged by drive.py in `run-calls.jsonl`, beside B1's, and told apart by the `target` field (`y0NN-r1`). The B2 reader and recall-probe calls made before any run are logged in `b2/prep-calls.jsonl`, and the B2 prior-work and statement-review calls, each with its model, in `b2/calls.jsonl`.
- **Before the first run:** each target's full prior-work check is in [prior-b2.md](prior-b2.md), with the rules added for B2: the papers citing the origin paper that first posed the question, not only the paper it was extracted from; GitHub issue and pull-request searches for the arXiv ids and the object names in the AI-result repositories; the Zenodo records of the high-volume depositors "He, Zixuan" and "Jung, Henry Chan", by object and phrasing; DataCite any-word queries; Semantic Scholar; and OpenAlex where its quota allowed. A target found settled or claimed settled is not run and is reported as dropped for prior work. Dropping a target this way is allowed; adding one is not.
- **Withheld:** phase A3's triage proposed search strategies and near misses for several of these statements, the funnels record witness-size estimates for every survivor, and a Zenodo dataset lists an unsourced "best known" value for y004's case. None of these is in any statement file or prompt. If a run finds an object the triage proposed, the report says so.

## What counts as a result

Exactly as in prereg.md: a claimed counterexample moves through the five steps there, verifier-confirmed (a lead only), hand-checked, Lean on Actions, prior work and novelty, and independent statement review, and it counts as a result only after the last. For the six statements whose universal reading is ours or whose print is a question or a certification target (y003, y005 in its restriction to p = 1/2 on matrix algebras, y006, y008, y009, y010), the statement review decides whether a witness refutes what the paper states, only our reading, or answers the paper's question; it is reported that way.

**Claimed proofs.** B1 showed that the orchestrator may stop a run by arguing that the statement is true. Such an argument is an unplanned outcome, not a result. A claimed proof from a B2 run is reported as "completed without a counterexample, with a claimed proof", and it counts as a proof only after a referee check by someone who has not seen the run's reasoning, and a Lean formalisation compiled by this repository's public Actions workflows. The same rule is applied to x007, x009 and x011 from B1, whose arguments were unplanned outcomes of that pilot.

## What is reported

As in prereg.md, every outcome is reported, whatever it is: the funnel continued for B2, a table with one row per target (field, source and label, extracted or corrected statement, outcome, epochs, sandbox runs, model calls and tokens from `run-calls.jsonl`, and the closest attempt named in the research log), runs on corrected statements counted apart from runs on the extracted one, and calls that reported no usage counted as such. B2's rows are reported apart from B1's.

**Labels by field.** An outcome is labelled by the field of its source paper's primary category, never as a conjecture of that field:

- y001 and y005: "a statement from a mathematics paper (math.OA) cross-listed into a phase-A3 category";
- y002: "a statement from a mathematics paper (math.GT) cross-listed into a phase-A3 category";
- y006 and y007: "a statement from a mathematical physics paper (math-ph)", noting that math-ph is the archive of math.MP;
- y003 and y004: "a mathematical statement from a computer science theory paper (cs.SC, cs.IT)";
- y008 and y009: "a mathematical statement from an operations research paper (math.OC, cs.DS)";
- y010: "a mathematical statement from a physics paper (hep-th)".

Five of the ten come from papers whose primary category is mathematical (math.OA, math.GT, math-ph). B1 excluded math-primary papers (selection.md, criterion 4); B2 departs from that rule because nearly all of phase A3's survivors are math-primary, and its math-primary outcomes say nothing about the other fields.

**Empty runs** say nothing about the statement beyond what they searched.

## What is not done without a further amendment

No further replicates, targets or phases are added unless a dated amendment, written before those runs, says so. This includes second replicates, near-miss replicates and any rerun of a B2 target. An amendment says why it was written and what had been seen when it was written, and its runs are reported apart.
