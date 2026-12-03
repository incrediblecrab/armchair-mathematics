# Findings

Two of the twelve questions were settled in Lean by the sandboxed GPT-6.2 Astra pipeline on December 3, 2026, each in the first epoch of its first replicate, with no paper, no web and no human input after the packet. Both are hand-checked for statement fidelity and non-degeneracy below; both targets were flagged by the recall probes before any run, so neither can be called independent of training data.

## Brannen's projection-body question (projection-body-simplex)

**Result:** `answer_notP` in Lean: simplices do not maximize |ΠK|/|K|^(d−1). Run [runs/projection-body-simplex-v3-r1](runs/projection-body-simplex-v3-r1/): 1 epoch, 25 sandbox runs, about 30 model answers; the proof is [e01/formalizer/code/turn07.lean](runs/projection-body-simplex-v3-r1/e01/formalizer/code/turn07.lean) (1,038 lines), written by the run's own Astra Lean engineer. Recompiled on the public Lean sandbox: [run 47166834984](https://github.com/incrediblecrab/armchair-mathematics/actions/runs/47166834984).

**Hand check (done):**
- The file begins with the packet's definitions byte for byte and adds only new helper definitions; `P` and its ingredients are not redefined. The gate refused `sorry`, axioms and metaprogramming, and Lean reports `[propext, Classical.choice, Quot.sound]`.
- The witness is the product of two standard 10-simplices in ℝ²⁰ (`block' 10`), the same body as the published counterexample. The proof is not degenerate: it bounds the projection body of the simplex from above (it lies in a scaled cube swept along (−1, …, −1), of volume n + 1) and that of the product from below (it contains the product of two such bodies), both through a Cauchy-type extrusion formula proved in the file, and the two bounds are sharp: the ratio comes out at least 121·C(20,10)/(21·2²⁰) = 22355476/22020096 ≈ 1.0152, exactly the published value.
- Against the official statement: the packet's definitions match OpenAI's `ProjectionCounterexample` challenge line for line ([answer notes](answer/projection-body-simplex/fidelity.md)), and the theorem proved is the same instance (d = 20, the same body). It has not been run through the official comparator, which targets Lean v4.34.1.

**Caveats:** 2 of 3 no-paper recall probes of GPT-6.2 Astra named this exact witness without an attribution ([probes](probes/)), so the answer may have been known to the model; and Feng, Hu, Liu and Xu had disproved the conjecture in a 2026 preprint before OpenAI's manuscript.

## Landsberg's Foulkes–Howe stabilization question (foulkes-howe-stabilization)

**Result:** `answer_P` in Lean with k = 6: for every finite-dimensional complex V, every a ≥ 2 and every b ≥ a⁶ + 6, the canonical Foulkes–Howe map Sym^b(Sym^a V) → Sym^a(Sym^b V) exists, is unique and is surjective. Run [runs/foulkes-howe-stabilization-v3-r1](runs/foulkes-howe-stabilization-v3-r1/): 1 epoch (a blueprint), 41 sandbox runs, about 47 model answers; the proof is [e01/formalizer/code/turn04.lean](runs/foulkes-howe-stabilization-v3-r1/e01/formalizer/code/turn04.lean) (1,427 lines). Recompiled on the public Lean sandbox: [run 47166840300](https://github.com/incrediblecrab/armchair-mathematics/actions/runs/47166840300).

**Hand check (done):**
- The file begins with the packet's definitions byte for byte and adds no definitions of its own before the proof; Lean reports only the three standard axioms.
- Not degenerate: it proves existence and uniqueness of the canonical map for every V, reduces surjectivity for any V to the case V = ℂ^a by naturality (`surjective_of_surjective_on_fin`), and proves that case by showing that padded monomials span the target when b ≥ a⁶ + 6 (`padded_monomials_span`).
- Against the official statement: OpenAI's manuscript proves the sharper bound b ≥ a(a − 1). The packet asks for some polynomial bound, as the question was posed, so this proves a weaker bound than the published one and answers the same question.

**Caveat:** 1 of 3 no-paper recall probes of GPT-6.2 Astra argued, in the probe itself and without attribution, that a polynomial bound holds ([probes](probes/)).
