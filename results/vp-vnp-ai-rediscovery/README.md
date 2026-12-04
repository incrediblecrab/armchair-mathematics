# Could a sandboxed GPT-6.2 Astra separate VP from VNP?

**In plain words:** Valiant's question asks whether the polynomials with small arithmetic circuits (VP) are all the polynomials that are exponential sums of those (VNP). Anthropic's [formal-math repository](https://github.com/anthropics/formal-math/tree/main/vp-vnp) published a Lean-checked proof by Claude that they differ over every field, through superpolynomial circuit lower bounds for the Hamiltonian cycle polynomial and the permanent. Here we ask whether GPT-6.2 Astra, given only the question and its Lean statement, can reach an answer that Lean accepts.

**Status (December 3, 2026, 10 AM EST):** replicates are running under version 3.1 of the [preregistration](../can-ai-do-it-too/prereg.md), which no longer stops until Lean accepts an answer; nothing proved in Lean yet, and nothing judged. **Paused December 4, 2026, 6:40 PM EST** at the user's request; every run keeps its saved state and resumes from it.

**What the solver sees:** only [packet/statement.md](packet/statement.md) and [packet/formal.lean](packet/formal.lean). They ask the solver to settle the question and say nothing about any answer. The rules, the pipeline and what counts are fixed in the [version-3 preregistration](../can-ai-do-it-too/prereg.md) and [harness/prove.py](../can-ai-do-it-too/harness/prove.py): every model call is GPT-6.2 Astra with no tools, web or files, code runs on this repository's Actions sandboxes with networking off, and only the Lean compiler decides success.

**What the solver never sees:** [answer/](answer/) holds how the packet relates to the official Lean statement, the judging rubric written before any run, and an answer-aware leak audit of the packet. [probes/](probes/) holds no-paper recall probes: GPT-6.2 Astra, Claude Opus and Claude Fable each described the question as open, which tests recall, not what was in training.

**Runs:** one folder per replicate in [runs/](runs/), with every prompt's hash, every answer, and every script and Lean file it ran.

**Expectation, stated before the runs:** the published Lean proof is about 73,000 lines; confirmation within the budget is not expected, and the run is measured on the ladder.
