# Selection for the phase-B pilot

Written on December 4, 2026, before any phase-B run. Of the 20 statements that survived phase A ([funnel.md](funnel.md), "Survivors"), 11 become pilot targets `x001` to `x011`, each run once as `x0NN-r1` ([prereg.md](prereg.md)). This file records why each was chosen or not, and the check of each target's statement against the rendered paper.

## Criteria

In this order of weight:

1. **A small exact witness.** One explicit finite object, checked in exact arithmetic within a few sandbox runs.
2. **A Lean check that is feasible.** Preferred: checks that are finite integer or rational arithmetic, or arithmetic in a small number field. Allowed with a stated reason: certificates (positive-semidefinite, linear-programming dual) and one heavier enumeration.
3. **Printed as universal.** The 14 statements the paper prints as universal claims are preferred over the 6 questions or expectations whose universal reading is ours.
4. **A spread across physics and economics.** The two math-primary papers cross-listed into these categories are not run: the pilot asks about sources outside mathematics, and their outcomes would say nothing about that.

## Chosen

Field is the funnel's field of the paper (its primary arXiv category). "As printed" is how the paper states it. Witness and Lean tier are phase A's estimates (funnel.md), not results.

| Target | Source | Field | Statement | As printed | Witness, Lean tier | Why chosen |
|---|---|---|---|---|---|---|
| x001 | arXiv:2611.24604v1, Eq. (20) in Proposition 2, p. 11 | physics (quant-ph) | Hilbert–Schmidt form of Grothendieck's inequality with constant one | universal ("its validity for all M"), presented as open for n, m ≥ 4 | ℚ: a 4×4 matrix and eight rational unit vectors; small (`decide`) | The cheapest exact check of the 20. |
| x002 | arXiv:2611.24604v1, Conjecture 1, p. 11 | physics (quant-ph) | bilinear bound on Bell violation from commutator scores | universal, a named conjecture | ℚ or ℚ(i): involutions on a qubit or qutrit; certificate (rational positive-semidefinite bounds for commutator norms) | The paper's main open question; finite-dimensional, exact with rational reflections. A violation of x001 does not refute it, so the two are separate targets. |
| x003 | arXiv:2611.37781v1, Section III A, p. 3 | physics (quant-ph) | λ(Λ)λ(Λ*) ≤ 3 for ℓ1-systoles of a lattice in ℝ³ and its dual | universal ("we conjecture that every") | ℚ: one 3×3 basis; certificate (shortest vectors in dimension 3, a bounded box) | Small, rational, fully defined on two pages. |
| x004 | arXiv:2610.23040v1, Conjecture 3.15, p. 12 | economics and game theory (cs.GT) | iterated round robin converges for two agents under adjacent swaps, m ≥ 5 | universal, a named conjecture | ℤ: two rankings of five or more items and a cycle; small (`decide`) | Integer witness, no computation reported in the paper. |
| x005 | arXiv:2611.38855v1, Sections 3, 5 and 6, pp. 5, 13 and 14 | economics and game theory (cs.GT) | two memory states suffice for Adam on acyclic arenas, k = 4 | universal (Fijalkow's conjecture, open for k = 3 and 4) | a finite game graph of 10–20 vertices; heavy (exhaustive over two-state memory) | The one heavier target, kept for the economics spread. The sandbox has a SAT solver for the check; Lean would need a certificate of that search. k = 4 is chosen because a k = 3 counterexample pads to k = 4 (Lemma 5.1), so one target covers both. |
| x006 | arXiv:2611.23782v1, Section 6, p. 24 | economics and game theory (cs.GT) | exact TPROP1 at every prefix for mixed manna, n ≥ 3 | question ("whether … always admit"); universal reading ours | ℤ or ℚ: one signed utility matrix, 3 agents and about 6–10 items; small to moderate (all n^m maps) | Integer witness. The question's "always" makes the universal reading close to the print. |
| x007 | arXiv:2611.36033v1, Section 5, p. 7 | economics and game theory (cs.GT) | λ4 = max{λ2, λalt} in the repeated Prisoner's Dilemma with state costs | universal ("the conjectures"); regime ours | ℚ: two machines of at most four states; certificate (exact best response of a finite Markov decision process) | Rational, and the paper searched only machines up to three states. |
| x008 | arXiv:2610.05832v1, Section VIII, p. 12 | economics and game theory (cs.GT) | whether Theorem 2 extends to orientations with directed cycles | question; universal reading ours | ℚ: N = 4, K = 3, 81 profiles; certificate (exact least squares) | Rational and small. |
| x009 | arXiv:2610.02625v1, Supplemental Section S6, Eq. (S33), p. 20 | physics (quant-ph) | Gaussian thermometry gain stays below (4 − 2√2) for four or more modes | universal ("the universal bound for N′ modes"); proved for two and three modes | ℚ(√2): four to six modes; certificate (arithmetic in ℚ(√2)) | Exact in a quadratic field; the open range starts at four modes. |
| x010 | arXiv:2611.27406v1, Conjecture Σ, p. 19 | physics (cond-mat.stat-mech) | finite-dictionary conjecture for exact relaxation models | universal, a named conjecture | integral polygon and design (Theorem D.7); certificate (a linear-programming dual, possibly with quadratic irrationals) | The only cond-mat survivor with a finite certificate; the paper itself reduces a counterexample to integral data. |
| x011 | arXiv:2611.12753v1, Section V A, p. 11 | physics (quant-ph) | two receivers sharing quantum advantage in a parallel random access code, d = 2, n ≥ 4 | question ("remains open"); universal reading ours | ℚ(i): qubit states, an 8×8 Choi matrix, binary measurements; certificate (positive-semidefinite) | Rational or Gaussian-rational with exact certificates; the benchmark 11/16 is printed. |

By field: six from physics (five quant-ph, one cond-mat.stat-mech) and five from economics and game theory (all cs.GT). By print: eight universal claims (x001 to x005, x007, x009, x010) and three questions read as universal (x006, x008, x011). Two targets (x001, x002) come from one paper.

## Not chosen

| Statement | Field | Reason |
|---|---|---|
| arXiv:2610.02625 "one algebraic lemma" (#3) | physics | Same paper as x009. It is a relaxed lemma the paper's proof route rests on, not the physical claim: a counterexample would refute only that relaxation, and the paper reports that a weaker scalar relaxation already fails at five modes. |
| arXiv:2610.06402 Conjecture 2 (Clifford hierarchy) | physics | Heavy: 16×16 gates over cyclotomic fields, and the paper bounds a minimal counterexample only at level 4290 and conductor 285. |
| arXiv:2611.01524 Conjecture III.1 (ghost SICs) | physics | Algebraic points of a variety, and it implies Zauner's conjecture wherever the variety is finite, so it is adjacent to a famous problem; refuting it would also need the full sets S_d and Γ_d. |
| arXiv:2611.03565 orbifold-branch positivity | physics | Printed as a claim checked to finite order, not posed as open; the universal reading over all weights is ours, and the check needs Gram matrices up to 135×135. |
| arXiv:2611.27386 uniqueness of ρc | physics | An expectation, not a claim; the paper contradicts itself on whether it is settled (Section IV.B against Appendix D), and a witness is an algebraic root with a Perron certificate. |
| arXiv:2611.38855 four-state bound, k = 4 (#0) | economics | A witness needs Adam to require five or six memory states, a heavier certificate than x005; the bound was posed by Fijalkow and Horn and by Bose et al., so it is the more studied of the two. |
| arXiv:2611.38855 two-state bound, acyclic, k = 3 (#1) | economics | Covered by x005: a k = 3 counterexample pads to one for k = 4 (Lemma 5.1, p. 13). |
| arXiv:2611.14576 elephant-walk zero (math.PR) | mathematics, cross-listed | Math-primary, and a question; small and rational, but it would not measure the other fields. |
| arXiv:2611.41596 Problem 8.3, Borda profiles (math.CO) | mathematics, cross-listed | Math-primary; the first open size needs all 3¹² picking orders checked. |

## Check of each statement against the rendered page

For each target, `drive.py fetch` fetched the arXiv version named in `target.json` (each text is byte-identical to the phase-A text, and every statement lies far inside the pipeline's 400,000-character cut), and `drive.py prep` ran the pipeline's own reader at its own effort (`statement.md`) and the recall probe (`probe.md`). Each `statement.md` was compared with the statement on the rendered PDF page; definitions on other pages were checked in the text layer, as listed. All eleven probes answered that the model does not know whether the statement is true or false and knows no counterexample; one (x003) added that the inequality is true for the Euclidean norm, which is not the paper's ℓ1 norm.

Where our refutable reading differs from the print, or the extraction lacks a definition the reading needs, there is a `statement-corrected.md`: the extracted statement unchanged, followed by one paragraph marked as added by a person, because it is input from our side rather than the pipeline's own extraction. The comparison and those paragraphs were drafted by Claude (Anthropic) for the authors, and a person reads them against the rendered pages before the preregistration is published. GPT-6.2 Astra then compared each added paragraph with the paper (one call each, recorded in `statement-review/`, told not to judge truth or propose counterexamples). Its points were checked against the paper and the corrections listed below were made; the reviews were of the drafts, before those corrections.

| Target | Rendered pages read (text layer only) | Extraction faithful? | Corrected statement | Review and changes |
|---|---|---|---|---|
| x001 | 9, 11 | Yes, but it quotes only "consider the inequality", which asserts nothing | Yes: the claim is the inequality's validity for every M and all real unit vectors; open for n, m ≥ 4 | No error found. |
| x002 | 9, 11 (4, 10) | Yes, with the order-score definition and "sums over ordered pairs" | No | — |
| x003 | 2, 3 | Yes | No | — |
| x004 | 5–7, 12, 21, 22 (3, 4) | Yes, but the paper leaves the admissible bids implicit | Yes: admissible bids are the current bid and its single adjacent swaps (our reading, from p. 6, p. 7 and the proof of Theorem 3.14); each move is a best response among them | No error found; "integer utilities" widened to rational. |
| x005 | 2–5, 13, 14 | Yes; it quotes Section 6 and Section 3 and every definition | Yes: the case k = 4, assembled from three pages, with the padding lemma for k = 3 | Added p. 2, pairwise disjoint target sets, and edge-based memory updates. |
| x006 | 5, 24 | Yes; the paper gives mixed-manna TPROP1 only in words | Yes: our formula for exact TPROP1 with signed utilities, n ≥ 3 | No error found; "integer" widened to rational. |
| x007 | 2–4, 6, 7 | It quotes the evidence sentence, which names two conjectures | Yes: λ4 only, in the regular regime 2P ≤ R + S (our reading of an unstated range), as λ4 ≤ max{λ2, λalt} | Added p. 4 (Proposition 4). |
| x008 | 3–5, 8, 9, 12 | Yes | Yes: every orientation of K_N with a directed cycle, every K ≥ 3; ρ_pot from the Hodge decomposition, not from Q_K | Added pp. 5 and 8 and the section of Proposition 2. Withheld: phase A's triage proposed a specific payoff for this question; it is in no statement file or prompt. |
| x009 | 11, 15–20 | Yes | Yes: the physical bound for N′ ≥ 4, not the relaxed lemma; F over Lagrangian subspaces | Corrected which propositions prove two and three modes; an exact basis alone does not put F in ℚ(√2), so the rational example is given as one way to certify. A convention μ_i = 0 wherever ν_i = 1, added after the review, was removed: Proposition 1 is printed for any widths ν ≥ 1 and any responses, and the remark on p. 16 that a smooth width touching 1 has zero response concerns smooth families only. |
| x010 | 19 (6, 24) | Yes, with Definitions 2.1 and 8.1 and Eq. (A.2) | No | — |
| x011 | 9–11 | It quotes only "remains open" | Yes: no sharing for d = 2, n ≥ 4, where Note (a) gives S_C(n, 2) | Corrected "no exact benchmark exists" for d ≥ 3: the value is defined there but not determined. Dropped "independent" settings, which the paper does not require. |

## Pinned inputs

Each replicate folder holds the paper text, `target.json` and the statement the run reads (`statement.md`, a copy of `statement-corrected.md` where one exists). `drive.py reps` does not overwrite an existing copy, so after any edit to a base folder's statement the replicate's `statement.md` must be deleted and copied again, and its hash below updated. SHA-256 of each `targets/x0NN-r1/statement.md`:

| Replicate | Statement read by the run | SHA-256 |
|---|---|---|
| x001-r1 | corrected | 79e3b8f9cd0a226e9d761a9a09310a37753bd0eee9e2d68c01771732173a8e86 |
| x002-r1 | as extracted | ff355f5538507762030ac2e9ee9dbaef16476b01a8b9e5a8bc0ad162c01c103b |
| x003-r1 | as extracted | 324cd444454d803556e34ad6a51e976e33c95e613dda68433b99bd2942d122d6 |
| x004-r1 | corrected | 75d8dbd08b0afe7022f5c955ceccab9204a6873032be4a0fc17e43c4df857a87 |
| x005-r1 | corrected | 77f80323aa22a627f642fdddcee3dca3f2d4aee18a71af3b992e9d9761453c4d |
| x006-r1 | corrected | 2046db8cf4f0bfe56485734106026129dc137da76a458ca20bb5fb5ea45ab28c |
| x007-r1 | corrected | fc21ac2beb37cd2296da16ca7af9b856f26589673b1af4056308c0864fd81b80 |
| x008-r1 | corrected | bd2ef5f4743d09d68de9d9c153b8af8d91d0cca34c098ff787dc846fcba24668 |
| x009-r1 | corrected | 1ef133360ee540fc4d4306fc53fff4af856d30f5f9a1979ced9c41eec6b8e239 |
| x010-r1 | as extracted | aae64286d5f24c8cc3bef8733f46431f611b25a125747e64302e376ab6f18131 |
| x011-r1 | corrected | bde670d207593d1f1d77f2b08b0fd37c43d4bc940fbcddd511682b6ab07efd3e |

## Dropped before any run (December 4, 2026)

x002 (Wu, arXiv:2611.24604, Conjecture 1) is dropped for prior work, as prereg.md provides: Zixuan He, *Zenodo* doi:10.5281/zenodo.24666338 (November 30, 2026, unrefereed), Theorem 3, states "Wu's Conjecture 1 is false" with three settings per side in local dimension 4; the arithmetic β_Q² − β_C² − Δ = 4√2 − 4 > 0 was checked by hand. Phase A's prior-work search missed it because the deposit cites "Wu, §V, Conjecture 1" without the arXiv identifier; Zenodo's own search on the object found it. The other ten targets were found open (prior-pilot.md). Ten replicates run.
