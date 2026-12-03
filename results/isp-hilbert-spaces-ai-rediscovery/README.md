# Could a sandboxed GPT-6.2 Astra settle the invariant subspace problem on Hilbert space?

**In plain words:** The invariant subspace problem asks whether every bounded operator on a separable infinite-dimensional complex Hilbert space leaves some closed subspace other than zero and the whole space unchanged. Anthropic's [formal-math repository](https://github.com/anthropics/formal-math/tree/main/isp-hilbert-spaces) published a Lean-checked answer by Claude: no, there is an operator on ℓ² with no such subspace. Here we ask whether GPT-6.2 Astra, given only the question and its Lean statement, with no paper and no web, can reach an answer that Lean accepts.

**Status (December 2, 2026):** replicate 1 is running; no result yet.

**What the solver sees:** only [packet/statement.md](packet/statement.md) and [packet/formal.lean](packet/formal.lean). They ask the solver to prove the statement or its negation and say nothing about any answer. The rules, the pipeline and what counts are fixed in the [version-3 preregistration](../can-ai-do-it-too/prereg.md) and [harness/prove.py](../can-ai-do-it-too/harness/prove.py): every model call is GPT-6.2 Astra with no tools, web or files, code runs on this repository's Actions sandboxes with networking off, and only the Lean compiler decides success.

**What the solver never sees:** [answer/](answer/) holds how the packet relates to the official Lean statement, the judging rubric written before any run, and an answer-aware leak audit of the packet (verdict: not leaky). [probes/](probes/) holds no-paper recall probes: GPT-6.2 Astra, Claude Opus and Claude Fable each said the problem is open on Hilbert space, which tests recall, not what was in training.

**Runs:** one folder per replicate in [runs/](runs/), with every prompt's hash, every answer, and every script and Lean file it ran.
