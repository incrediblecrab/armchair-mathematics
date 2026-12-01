# Novelty

What is and is not new here, as of December 1, 2026, from a search of arXiv and the web (four queries; a search cannot prove absence, so every "no prior instance found" below is provisional until a full literature review).

## The axis that matters: what did humans supply?

The question here is not whether AI can find counterexamples (it can; see below) but how much human input the loop needed. From the sources found (abstracts and summaries, not full reads):

| Work | Human input in the loop | AI role |
|---|---|---|
| Sum-product disproof with GPT-5.5 Pro ([arXiv:2607.20525](https://arxiv.org/pdf/2607.20525)) | A prompt supplied the unit-distance proof and told the model to use the same approach; the authors call it human-guided | Carried out the guided approach (7 of 8 trials) |
| Find, Attempt and Recommend ([arXiv:2608.16977](https://www.alphaxiv.org/abs/2608.16977)) | Experts supply the research direction; humans review the filtered output (77 of 6,453 candidates reached them) | Mines papers, attempts problems, recommends |
| Count Ex Machina ([arXiv:2608.29595](https://arxiv.org/pdf/2608.29595)) | Researchers worked with GPT Pro over twelve months; the degree of steering is not stated in the summary | Produced over 15 counterexamples with certificates |
| Goemans's unsplittable-flow conjecture ([arXiv:2611.23244](https://arxiv.org/pdf/2611.23244)) | Described as AI-assisted | Generated the counterexample; did not establish a procedure to find the topology |
| The human disproof of this conjecture ([solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/caiolo-ferroni-hoster)) | A person chose the problem, and the disproof adapts the Bérczi–Coron–Eur–Li construction, which it credits | Not recorded: the public record dates the posts but not the search path ([review](../caiolo-ferroni-hoster-ai-rediscovery/original-workflow/review.md)) |
| **This work, version 2, replicate v2-r13** | **The conjecture's paper and its label, nothing else**; every later decision was the frozen system's, auditable prompt by prompt ([prompts](targets/caiolo-ferroni-hoster-v2-r13/prompts/index.md)) | Chose strategies, built the construction, verified it |

On that axis this run sits at the end no source above reaches: no human input after the conjecture. That is the claim we make, provisionally, pending a fuller literature review; it is a claim about the loop, not about the mathematics, which people found first.

## Not new

- The counterexample to Conjecture 7.3 of Caiolo, Ferroni and Hoster (arXiv:2605.28474) was found by people in November 2026 and recorded in [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/caiolo-ferroni-hoster), adapting the construction of Bérczi, Coron, Eur and Li ([arXiv:2610.17135](https://arxiv.org/abs/2610.17135)). Our runs rediscover it; they do not discover it.
- The real-rootedness of dual Chow polynomials of paving matroids, which several of our no-paper runs re-derived, is published: [arXiv:2611.40956](https://arxiv.org/abs/2611.40956).
- Mining recent papers for open conjectures and attacking them with language models is established: the Find, Attempt and Recommend pipeline ([arXiv:2608.16977](https://www.alphaxiv.org/abs/2608.16977)), Count Ex Machina's library of model-found counterexamples ([arXiv:2608.29595](https://arxiv.org/pdf/2608.29595)), and case studies such as Goemans's unsplittable-flow conjecture ([arXiv:2611.23244](https://arxiv.org/pdf/2611.23244)). Our arXiv sweeps belong to this line.
- A Lean formalization of this counterexample family is reported by solved-conjectures. Ours (../caiolo-ferroni-hoster-ai-rediscovery/lean-formalization) is independent of it (its formalizers never saw that Lean), not first.

## Possibly new (no prior instance found)

- A preregistered, compartmentalized test of whether a frozen AI system rediscovers a published disproof with the enabling human paper withheld, validated on a held-out set of other disproved conjectures. The closest prior case, the sum-product disproof with GPT-5.5 Pro ([arXiv:2607.20525](https://arxiv.org/pdf/2607.20525)), explicitly supplied the key prior argument.
- The result: given only arXiv:2605.28474v1 and its label, the frozen version-2 pipeline rebuilt the published family and certified the counterexample at q = 32 (replicate v2-r13), with six held-out conjectures disproved by the same frozen system.
- The retrieval finding: given only the arXiv listing up to the day before the human disproof, the model ranked the enabling paper first in 19 of 20 neutral calls (../caiolo-ferroni-hoster-ai-rediscovery/frozen-neutral.md).

## Not yet checked

- Whether each of the eight hand-checked sweep leads (../arxiv-sweeps/leads.md) is already known, for example from a later version of its paper or a paper citing it.
- A full literature review on autonomous mathematical discovery, including work not indexed by these searches.
