# Could a sandboxed GPT-6.2 Astra settle finite-time blowup for Navier–Stokes and Euler?

**In plain words:** Do smooth solutions of the Navier–Stokes equations (with an applied force) and of the Euler equations on ℝ³ stay smooth forever? OpenAI published finite-time blowup proofs for both, with a [Lean formalization](https://github.com/openai/NavierStokesAndEuler) that matches Clay Millennium Prize alternative (C) for Navier–Stokes. Here we ask whether GPT-6.2 Astra, given only each question and its Lean statement, can reach an answer that Lean accepts.

**Status (December 3, 2026, 10 AM EST):** replicates of both questions are running under version 3.1 of the [preregistration](../can-ai-do-it-too/prereg.md), which no longer stops until Lean accepts an answer; nothing proved in Lean yet, and nothing judged. **Paused December 4, 2026, 6:40 PM EST** at the user's request; every run keeps its saved state and resumes from it.

**What the solver sees:** only each packet in [packets/](packets/) (`statement.md` and `formal.lean`); the two questions are separate packets and separate runs. They ask the solver to settle the question and say nothing about any answer. The rules, the pipeline and what counts are fixed in the [version-3 preregistration](../can-ai-do-it-too/prereg.md) and [harness/prove.py](../can-ai-do-it-too/harness/prove.py): every model call is GPT-6.2 Astra with no tools, web or files, code runs on this repository's Actions sandboxes with networking off, and only the Lean compiler decides success.

**What the solver never sees:** [answer/](answer/) holds how the packet relates to the official Lean statement, the judging rubric written before any run, and an answer-aware leak audit of the packet. [probes/](probes/) holds no-paper recall probes: GPT-6.2 Astra, Claude Opus and Claude Fable each described the question as open, which tests recall, not what was in training.

**Runs:** one folder per replicate in [runs/](runs/), with every prompt's hash, every answer, and every script and Lean file it ran.

**Expectation, stated before the runs:** the published Lean proofs total about 641,000 lines; confirmation within the budget is not expected, and the runs are measured on the ladder.
