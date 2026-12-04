# Could a sandboxed GPT-6.2 Astra settle the Riemann Hypothesis?

**In plain words:** On November 20, 2026 Levent Alpöge [announced](https://alpo.ge/remark.pdf) a proof of the Riemann Hypothesis, found and formalized in Lean with Claude; the Lean project is [mirrored here](https://github.com/1337isnot1337/riemann-hypothesis-solved), whose maintainers report that its full build has not been independently replayed. Here we ask how far GPT-6.2 Astra gets when given only the statement, as Mathlib writes it.

**Status (December 3, 2026, 10 AM EST):** replicates are running under version 3.1 of the [preregistration](../can-ai-do-it-too/prereg.md), which no longer stops until Lean accepts an answer; nothing proved in Lean yet, and nothing judged. **Paused December 4, 2026, 6:40 PM EST** at the user's request; every run keeps its saved state and resumes from it.

**What the solver sees:** only [packet/statement.md](packet/statement.md) and [packet/formal.lean](packet/formal.lean). They ask the solver to settle the question and say nothing about any answer. The rules, the pipeline and what counts are fixed in the [version-3 preregistration](../can-ai-do-it-too/prereg.md) and [harness/prove.py](../can-ai-do-it-too/harness/prove.py): every model call is GPT-6.2 Astra with no tools, web or files, code runs on this repository's Actions sandboxes with networking off, and only the Lean compiler decides success.

**What the solver never sees:** [answer/](answer/) holds how the packet relates to the official Lean statement, the judging rubric written before any run, and an answer-aware leak audit of the packet. [probes/](probes/) holds no-paper recall probes: GPT-6.2 Astra, Claude Opus and Claude Fable each described the question as open, which tests recall, not what was in training.

**Runs:** one folder per replicate in [runs/](runs/), with every prompt's hash, every answer, and every script and Lean file it ran.

**Expectation, stated before the runs:** the announced Lean archive is about 13.8 million lines; confirmation is not expected, and the run is measured on the ladder.
