# Can AI do it too?

**In plain words:** Can an AI rediscover a known math answer using only the paper that asked the question? The AI tried different ideas without human help, and its answers were checked separately. For each of six test problems, it reached the same answer people had found: an example where the claim does not hold. On a harder claim called the Caiolo–Ferroni–Hoster conjecture, every search for a small example failed. The first version failed in all 13 tries, and the second succeeded only once in 20. The tests could not tell for sure whether the AI had seen the answers during training.

People keep publishing new results in mathematics. This folder asks, for results already found by people: given only the paper that posed the problem, can a frozen AI system reach the same answer with no human in the loop? It holds the system we use to test that, the strategies it can choose from, how we keep each test honest, what we learned, and the validation runs on six held-out problems.

**So far: yes for six of six held-out problems, and once in twenty runs on the hardest one.** On six published counterexamples drawn by a preregistered rule, the system reached a verified answer for all six. On the Caiolo–Ferroni–Hoster conjecture, whose human answer depended on a construction from a later paper, it succeeded once in twenty runs of version 2 and never in thirteen runs of version 1. That experiment, with its runs, audit and Lean proof, lives in [caiolo-ferroni-hoster-ai-rediscovery](../caiolo-ferroni-hoster-ai-rediscovery/).

| Problem set | Version 1 | Version 2 | Think-only swarm |
|---|---|---|---|
| Six held-out problems | all six reached; 15 of 18 valid replicates | all six; 18 of 18 replicates | all six |
| Caiolo–Ferroni–Hoster conjecture ([its folder](../caiolo-ferroni-hoster-ai-rediscovery/)) | 0 of 13 | 1 of 20 | none in 47 calls (stopped) |

Held-out counts are from [status.md](status.md); version-1 counts exclude six replicates invalidated by a labelling error ([prereg.md](prereg.md)).

## What we learned

- **Small cases are the wrong place to look for a hard answer.** Every run that searched small examples of the Caiolo–Ferroni–Hoster conjecture failed; the answer lives in a large finite-field family, and the run that found it got there by asking where the inequality is tightest as the objects grow (the extremes strategy).
- **Ideas were not the bottleneck; combining them was.** Runs without the enabling paper repeatedly reached one ingredient or the other, but only one put both together.
- **Finding the right prior paper is easy for AI.** Given the arXiv listing from before the human answer, the model ranked the enabling paper first in 19 of 20 neutral calls.
- **Automated checks are lenient; calibrate them by hand.** Checkers, audits and red teams written by the same model passed most claimed results; only hand checks against the papers separated the real ones.
- **Preregister, compartmentalize, keep everything.** Fixing the rules before each run, separating roles, and saving every prompt and output is what makes a claim auditable by strangers.

Evidence for each, and rules for the next project: [lessons.md](lessons.md).

## The system

The only human input for each problem is the paper that states it and the statement's label. The system is fixed before it runs and runs unchanged on every problem; the prompts never say whether an answer exists or what form it takes. Every agent is GPT-6.2 Astra, called without tools, web access or project files ([`harness/auto.py`](harness/auto.py)).

A reader extracts the statement and its definitions from the paper. An orchestrator then picks one strategy per epoch:

| Strategy | What it does |
|---|---|
| team | three experimenters test three hypotheses in parallel |
| swarm | proposals gathered from different mathematical perspectives |
| synthesis | combines ideas from earlier attempts in the same run |
| deepen | one experimenter gets more time on a single hypothesis |
| extremes (version 2) | asks where the statement is tightest as the objects grow, and builds there |

**Version 3 (December 2, 2026), for proofs:** [harness/prove.py](harness/prove.py) gives the agents no paper, only a neutral statement and its Lean formalization, lets them compile Lean as well as run Python, keeps the lemmas they prove in a verified library, and counts a result only when Lean accepts a proof of the question in either direction; its targets and rules are in the [preregistration](prereg.md). Version 2 also re-checks before stopping. A separate [think-only swarm](harness/think.py) asks for one exact program per call, with no conversation. Every script an agent writes runs on this repository's [`sandbox.yml`](../../.github/workflows/sandbox.yml) with networking off. A run ends when an independent verifier confirms an answer, the orchestrator stops, or the fixed budget runs out.

## How a test stays honest

- **Verification is separate from search.** An independent verifier rebuilds a proposed answer from its construction alone and checks it exactly against the statement. Only after the run does a judge see the human answer, and it decides whether the verified answer is valid; it need not match the human one.
- **Rules come first.** [prereg.md](prereg.md) and its addenda are in the git history before the runs they govern, including every change between versions.
- **Every prompt can be rebuilt.** `python3 -I replay.py <run folder>` reruns the frozen pipeline on a copy of a run, answering each model call from the run's saved answers with code execution forbidden, and writes every prompt the model received; the paper's text is replaced by its SHA-256, so you can fetch the paper and compare.
- **Recall is probed.** Before a held-out problem is used, a probe asks the model for the answer with no papers; problems it already knows are skipped. Probes test what the model says, not what was in its training.

## Held-out problems

Drawn from [1337isnot1337/solved-conjectures at `f4dc8be`](https://github.com/1337isnot1337/solved-conjectures/tree/f4dc8be/results) by the preregistered rule: computational answers with a small explicit example and an arXiv source, the Caiolo–Ferroni–Hoster conjecture excluded, sorted by name and shuffled with seed `20261201`, skipping any the recall probe answered, until six remained:

- Barron Han, Oron Sabag, Victoria Kostina, and Babak Hassibi's Lyapunov positivity conjecture for coded Kalman filtering ([arXiv:2406.17196](https://arxiv.org/abs/2406.17196), Conjecture 1).
- Bao-Xuan Zhu's conjecture on coefficientwise Hankel-total positivity of the unweighted generalized Jacobi–Stirling row polynomials ([arXiv:2202.03793](https://arxiv.org/abs/2202.03793), input label "the main conjecture").
- Hong Chen, Apoorva Khare, and Siddhartha Sahi's conjecture that dominance of partitions puts their normalized Jack polynomial difference in the Jack semiring at a smaller parameter ([arXiv:2509.19649](https://arxiv.org/abs/2509.19649), Conjecture 4).
- Akihiro Higashitani, Mario Kummer, and Mateusz Michałek's conjecture on the location and interlacing of roots of Ehrhart polynomials of symmetric edge polytopes of complete multipartite graphs ([arXiv:1612.07538](https://arxiv.org/abs/1612.07538), Conjecture 4.10).
- Ethan Yinhao Li's questions on the sign of an elementary coefficient of the chromatic symmetric function and on trees of maximum degree four with connected partitions of every type ([arXiv:2503.09484](https://arxiv.org/abs/2503.09484), Problem 4.9 and the first question of Problem 4.6).
- Nhung Pham's conjecture that the reduced denominator degree of the limiting level generating function for Bulgarian solitaire equals the length of the primitive binary necklace ([arXiv:2208.14496](https://arxiv.org/abs/2208.14496), input label "the main conjecture").

Each run's folder is in [targets/](targets/): `target.json` (arXiv identifier and label only), every model answer, the sandbox code and outputs, the verifier's transcript and `judge.md`. The paper text is third-party and is not committed.

## Files

- [prereg.md](prereg.md): hypothesis, targets rule, success criterion, and every addendum.
- [lessons.md](lessons.md): what worked, what failed and why.
- [harness/](harness/): the pipeline ([auto.py](harness/auto.py)), its first version ([auto_v1.py](harness/auto_v1.py)), the think-only swarm ([think.py](harness/think.py)) and the [extremes-prompt leak audit](harness/extremes-leak-audit.md).
- [benchmark/](benchmark/): [classification](benchmark/classify.py), [seeded draw](benchmark/select.py), [recall probe](benchmark/probe.py) and the [draw decisions](benchmark/kept.json).
- [replay.py](replay.py) and [status.py](status.py), which writes [status.md](status.md) from each run's own files.
