# Can AI disprove a conjecture with no human in the loop?

The only human input for each target is the conjecture itself: the paper that states it and the statement’s label. The AI system is fixed in advance and runs unchanged on every target. It decides which strategy to try, how long to pursue it, and when to stop. The prompts never say whether a counterexample exists.

## Setup

Every agent is GPT-6.2 Astra. A reader extracts the statement and its definitions from the paper. An orchestrator then chooses among four steps: **team** tests three hypotheses, **swarm** gathers proposals from different mathematical perspectives, **synthesis** combines ideas from earlier attempts, and **deepen** gives one experimenter more time on a single hypothesis. All experiment code runs on this repository’s [`sandbox.yml`](../../.github/workflows/sandbox.yml) with networking off. A run ends when the independent verifier confirms a counterexample, the orchestrator decides to stop, or the fixed budget runs out.

## Targets

The main target is the **Caiolo–Ferroni–Hoster conjecture**: Giovanni Caiolo, Luis Ferroni, and Elena Hoster conjectured that the dual Chow polynomial of every matroid has only nonpositive real zeros ([arXiv:2605.28474v1](https://arxiv.org/abs/2605.28474v1), Conjecture 7.3). The [Caiolo–Ferroni–Hoster rediscovery experiment](../caiolo-ferroni-hoster-ai-rediscovery/) is in the neighboring results folder.

The six held-out targets come from [1337isnot1337/solved-conjectures at `f4dc8be`](https://github.com/1337isnot1337/solved-conjectures/tree/f4dc8be/results). The preregistered rule selects computational disproofs with a small explicit counterexample and an arXiv source, excludes the main target, sorts the eligible folders by name, and shuffles them with seed `20261201`. In draw order, a recall probe asks GPT-6.2 Astra for a counterexample without showing it any papers. A separate judge compares the response with the human answer. The draw skips targets for which the probe gives any valid explicit counterexample and keeps the first six that pass the filter:

- Barron Han, Oron Sabag, Victoria Kostina, and Babak Hassibi’s Lyapunov positivity conjecture for coded Kalman filtering ([arXiv:2406.17196](https://arxiv.org/abs/2406.17196), Conjecture 1).
- Bao-Xuan Zhu’s conjecture on coefficientwise Hankel-total positivity of the unweighted generalized Jacobi–Stirling row polynomials ([arXiv:2202.03793](https://arxiv.org/abs/2202.03793), input label “the main conjecture”).
- Hong Chen, Apoorva Khare, and Siddhartha Sahi’s conjecture that dominance of partitions puts their normalized Jack polynomial difference in the Jack semiring at a smaller parameter ([arXiv:2509.19649](https://arxiv.org/abs/2509.19649), Conjecture 4).
- Akihiro Higashitani, Mario Kummer, and Mateusz Michałek’s conjecture on the location and interlacing of roots of Ehrhart polynomials of symmetric edge polytopes of complete multipartite graphs ([arXiv:1612.07538](https://arxiv.org/abs/1612.07538), Conjecture 4.10).
- Ethan Yinhao Li’s questions on the sign of an elementary coefficient of the chromatic symmetric function and on whether a vertex of degree four must be adjacent to two leaves in a tree of maximum degree four with connected partitions of every type ([arXiv:2503.09484](https://arxiv.org/abs/2503.09484), Problem 4.9 and the first question of Problem 4.6).
- Nhung Pham’s conjecture that the reduced denominator degree of the limiting level generating function for Bulgarian solitaire equals the length of the primitive binary necklace ([arXiv:2208.14496](https://arxiv.org/abs/2208.14496), input label “the main conjecture”).

## What counts as a disproof?

An independent verifier rebuilds a proposed counterexample from its construction alone and checks it exactly against the statement. Only after the run does a judge see the human answer and decide whether the verified construction is a valid counterexample. It need not match the human one. Each target gets three independent replicates: one success counts as a disproof, and the success rate across replicates is reported as well.

## Results

The initial 21 runs started on December 1, 2026. After they started and before any result, an addendum specified ten more replicates for the Caiolo–Ferroni–Hoster conjecture alone, with its success rate to be reported over all thirteen. Results will be added here.

## Files

- [Preregistration and addenda](prereg.md)
- [Autonomous disproof pipeline](harness/auto.py)
- [Benchmark classification](benchmark/classify.py), [seeded draw](benchmark/select.py), and [recall probe](benchmark/probe.py)
- [Held-out draw and recall decisions](benchmark/kept.json)
- [Target papers, input labels, and replicate folders](targets/)
