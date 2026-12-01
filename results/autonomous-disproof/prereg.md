# Preregistration

Written on December 1, 2026, before the held-out conjectures were drawn and before the autonomous pipeline was run on any of them.

Hypothesis: a fixed AI system (GPT-6.2 Astra agents orchestrated by an Astra orchestrator, no human input after start), given only the paper that states a conjecture, can find the counterexample that humans later found.

The only human input per target is the conjecture: its paper (arXiv version that states it) and the statement's label. Every later decision (which strategy to run next, how long, when to stop) is made by the orchestrator. Nothing is changed between targets.

Targets: the Caiolo–Ferroni–Hoster conjecture (arXiv:2605.28474v1, Conjecture 7.3) and six held-out conjectures from 1337isnot1337/solved-conjectures (checkout f4dc8be), chosen by `benchmark/select.py`: computational disproofs with a small witness and an arXiv source, ordered by folder name and shuffled with seed 20261201, skipping any whose recall probe shows Astra already knows the counterexample.

Success for a target: the pipeline's independent verifier confirms an explicit counterexample to the stated conjecture, and a judge that knows the human answer agrees it is a valid counterexample (it need not be the human one). The judge sees the answer only after the run.

Reported regardless of outcome: per target, success or failure, rounds, model calls, sandbox runs, and the closest attempt.

Addendum (December 1, 2026, before the draw and before any run): each target is run as three independent replicates of the same frozen pipeline (separate target folders `<name>-r1`, `-r2`, `-r3`), to measure how often the system succeeds, not just whether it can. A target counts as solved if any replicate succeeds; the success rate across replicates is reported too.

Addendum 2 (December 1, 2026, after the 21 runs started and before any result): the Caiolo–Ferroni–Hoster conjecture gates this project, so it gets ten more replicates (r4 to r13) of the same frozen pipeline, unchanged. Nothing in the pipeline is altered; only the number of independent attempts grows. Its success rate is reported over all thirteen. A confirmed counterexample will then be certified in Lean.

Deviation (December 1, 2026, recorded after seeing the stops): for pham-denominator-degree and zhu-jacobi-stirling the classification found no numbered label, so the frozen rule passed the placeholder "the main conjecture". Each reader correctly reported that no statement carries that label, and every replicate stopped at once. These six runs (r1 to r3 of each) test the target specification, not the AI, and are reported as invalid. Because the label is part of the conjecture, the one human input allowed, each target gets three new replicates (r4 to r6) with a descriptive label naming the statement and nothing about its answer: "the conjecture on the degree of the reduced denominator of the Bulgarian-solitaire limiting generating function H_P" and "the conjecture that the generalized Jacobi–Stirling row-generating polynomials are coefficientwise Hankel-totally positive". The pipeline is unchanged.
