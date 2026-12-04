# Selection for the phase-B2 pilot

Written on December 4, 2026, before any phase-B2 run. Of the 21 statements that survived phase A2 ([funnel.md](funnel.md), entries 18 to 21) and phase A3 ([phase-a3/funnel-a3.md](phase-a3/funnel-a3.md), entries 1 to 17), 10 become pilot targets `y001` to `y010`, each run once as `y0NN-r1` ([prereg-b2.md](prereg-b2.md)). This file records why each was chosen or not, and the check of each target's statement against the rendered paper. Below, "A2 #n" and "A3 #n" are the entry numbers in those two funnels.

## Criteria

In this order of weight:

1. **A small exact witness.** One explicit finite object, checked in exact arithmetic within a few sandbox runs.
2. **A Lean check that is feasible.** Preferred: checks that `decide` or a certificate can do over ℤ, ℚ or a finite field. Allowed with a stated reason: certificates in a number field, and one heavier target kept for the spread of fields.
3. **Printed as universal.** A statement the paper prints as a claim about every object is preferred over a question or a remark whose universal reading is ours.
4. **Open.** Only after the full prior-work check in [prior-b2.md](prior-b2.md), never because the triage said so.
5. **A spread of fields.** B1's fourth criterion excluded papers whose primary category is mathematical. B2 departs from it: 13 of the 17 phase-A3 survivors and one phase-A2 survivor have a mathematical primary (math.*, or math-ph, which is the archive of math.MP), and without them there would be four phase-A3 candidates. Their outcomes are labelled by field (prereg-b2.md) and say nothing about the other fields.

## Chosen

Field is the field of the paper's primary arXiv category. "As printed" is how the paper states it. Witness and Lean tier are the funnels' estimates and ours, not results; none of them is in any statement file.

| Target | Source | Field | Statement | As printed | Witness, Lean tier | Why chosen |
|---|---|---|---|---|---|---|
| y001 | arXiv:2610.34388v1, Conjecture 11.1, item 7 clause, PDF p. 57 (A3 #1) | mathematics (math.OA), cross-listed | weighted Araki–Lieb–Thirring: the violation constant of item 7 is G² − 1 | universal, a named conjecture | ℚ: a rational diagonal density and positive semidefinite A, B = S² with S rational, 2×2 or 3×3; small (`decide`) | The cheapest exact check of the 21; the lower bound is proved, so one tuple above G² refutes the clause. |
| y002 | arXiv:2610.24247v1, Conjecture 1, Eqs. (7.54)–(7.56), PDF p. 51 (A3 #2) | mathematics (math.GT), cross-listed | mock-theta formula for the A-series of Σ̄(2,3,7) | universal, a named conjecture (an identity of q-series) | ℤ: one q-coefficient of 48(A − F₀ − Σ); small (`decide` on truncated series) | Integer arithmetic only; the paper fitted the correction to "the very first terms" (p. 52) and does not say how far it checked. |
| y003 | arXiv:2611.23622v1, Section 3, PDF p. 8 (A3 #4) | computer science, theory (cs.SC) | no product gate of degree ≥ 3 in a six-gate ℂ×ℂ circuit whose six parts are independent | an open case stated as what remains to be excluded; universal reading ours | ℚ: one six-gate circuit; small certificate (polynomial identities and one nonzero 6×6 minor) | Rational, small, and outside mathematics proper. |
| y004 | arXiv:2610.17897v2, Introduction, PDF p. 2 (A3 #5) | computer science, theory (cs.IT) | Dobbertin's conjecture at n = 6: NLB₁₂ = 2010 | universal, a named conjecture (1995) | ℤ: one balanced truth table of 4,096 bits; certificate (a Walsh–Hadamard transform of 4,096 values) | Integer and finite; n = 6 is chosen because NLB₆ = 26 follows from the paper's p. 2, so one function refutes it. Famous, so a counterexample is unlikely. The "best known 2,012" of a Zenodo dataset was traced and is not a construction (prior-b2.md). |
| y005 | arXiv:2610.34388v1, Section 11.2(4), PDF pp. 58–59, and PDF p. 31 (A3 #6) | mathematics (math.OA), cross-listed | subadditivity constant: c_p^T = t_p(κ_Z) at p = ½ | a question for every p, called a conjecture for p = ½ (p. 31); restricted to matrices by us | ℚ: rational S, T and X with X² ≤ S² + T², plus a rational upper bound on t_{1/2}(κ); certificate | Same paper as y001, a different inequality; operator monotonicity of the square root makes a rational certificate possible. Two targets from one paper, as x001 and x002 in B1. |
| y006 | arXiv:2610.18512v1, Section 11.4 after Theorem 11.12, PDF p. 47 (A3 #7) | mathematical physics (math-ph) | the R-run determinant det(F + D_R) never vanishes at a kernel vector | a "not known" remark; universal reading ours | an element of ℚ(cos 2π/N): one word, kernel vector and R-run; certificate (exact zero in a cyclotomic field) | Exact, and the paper's own search gave values as small as 4·10⁻⁶ without deciding. |
| y007 | arXiv:2610.36784v1, Section 5, PDF p. 7 (A3 #3) | mathematical physics (math-ph) | the BGW resonance polynomial P_m has exactly three roots in (0, 1) for every m ≥ 3 | universal ("the remaining part of the BGW conjecture") | ℚ: one m ≥ 49 with four certified sign changes; certificate (rational evaluations), heavier as m grows | Rational; the paper checked m ≤ 48. A trureturing attempt ended without a counterexample (prior-b2.md), so the odds look low. |
| y008 | arXiv:2611.37113v1, Section 7, Open Problem 3, PDF pp. 31–32 (A2 #19) | operations research (math.OC) | no balanced single-root 17-block stack beats the spinal optimum S*(17) | a certification target; reading as a claim ours | ℚ: 17 blocks with rational positions and forces; certificate (exact equilibrium and a rational bound on S*(17)) | The operations-research spread; rational. Paterson and Zwick's numerics found spinal optima up to N = 19, so the claim is probably true. |
| y009 | arXiv:2611.08671v3, Section 11, PDF p. 20 (A2 #20) | operations research (cs.DS) | overlap-count greedy BPE saves 2/5 of every optimum | open question; universal reading ours ("extends to all optima") | ℤ: one string or word table and a run; small (`decide`) if a small instance exists, otherwise a replay certificate | Integer counting; the paper proves the bound when optimal tokens have at most three letters. A witness may have to be large. |
| y010 | arXiv:2611.18539v1, Eq. (2.24), PDF p. 13 (A3 #8) | physics (hep-th) | finite-N trace relations have the open-loop presentation T_{d;N} ≃ R_> | universal ("We conjecture that"; tested "for all examples we tested") | ℚ: one multidegree and a combination of open loop equations outside OLE_{|A|>N}; certificate (exact rank), heavy if the multidegree is large | The one heavier target, kept so that one statement from a physics paper is run; its definitions are complete on two pages. |

By field: two computer science theory (cs.SC, cs.IT), two operations research (math.OC, cs.DS), one physics (hep-th), two mathematical physics (math-ph) and three from math-primary papers cross-listed into phase-A3 categories (math.OA twice, math.GT). By print: five universal claims (y001, y002, y004, y007, y010), two questions or remarks read as universal (y005, y006), one open case read as universal (y003), one open question read as universal (y009) and one certification target read as a claim (y008). Two targets (y001, y005) come from one paper.

## Not chosen

| Statement | Field | Reason |
|---|---|---|
| A2 #18, Stone's conjecture (arXiv:2611.38511) | operations research (math.OC) | A witness is at least 7×7 with 4 ≤ m(A) ≤ n − 3, and certifying Q₀ needs a polyhedral computation over 2ⁿ complementary cones, a heavy Lean certificate. Open for 45 years, and active: Henry Chan Jung's Zenodo deposit of December 4, 2026 (10.5281/zenodo.24807311) restricts Cao's normal form further. |
| A2 #21, Fourier-grid geodesic and the constrained Hessian (arXiv:2611.19210) | mathematics (math.NA), cross-listed into math.OC | A question with no direction; a witness needs KKT multipliers and a null vector in a real cyclotomic field, and the reduction to that field is our reading, not the paper's. |
| A3 #9, three-soliton divisibility (arXiv:2611.22194, Remark 9.20(iii)) | mathematical physics (math-ph) | A "we do not know" remark; the certificate is a Laurent-polynomial identity on a curve, heavier than the math-ph targets chosen. |
| A3 #10, the componentwise three-soliton conjecture (arXiv:2611.22194) | mathematical physics (math-ph) | Algebraic witness (a curve of degree at least 3 and an S₄ value), likely heavy; the conjecture is quoted from Part I. |
| A3 #11, corank of the leading-order Jacobian (arXiv:2610.18512) | mathematical physics (math-ph) | Heavy: 2m×2m matrices over ℚ(ζ_m)⁺ for a prime m beyond 43; same paper as y006. |
| A3 #12, completeness of Bethe classes (arXiv:2610.18512) | mathematical physics (math-ph) | Heavy: a witness is an extra non-degenerate solution of a polynomial system; same paper as y006. |
| A3 #13, generators of Obs_HT(sl_N) (arXiv:2611.29713) | physics (hep-th) | A hedged belief ("it seems plausible"), not a conjecture; heavy cohomology computation. |
| A3 #14, genus-three formula for D-series minimal strings (arXiv:2611.32150) | physics (hep-th) | Heavy: the genus-three free energy must be reconstructed to order ℏ⁶ by the paper's own procedure before it can be compared with (G.7); y010 is the hep-th target. |
| A3 #15, sheet count of leafless graphs (arXiv:2611.29381) | mathematics (math.SP), cross-listed | A question; a witness needs a certified minimal polynomial of a Green function, heavy. |
| A3 #16, twisted reverse inclusion for Whitehead doubles (arXiv:2611.24826) | mathematics (math.GT), cross-listed | Heavy: a certified colored-Jones annihilator over ℚ(t, M). |
| A3 #17, Temperley–Lieb invariants for Petrescu's family (arXiv:2611.25638) | mathematics (math.OA), cross-listed | Heavy (a 7ⁿ×7ⁿ kernel at an algebraic phase), and the paper already excludes every transcendental phase and many algebraic ones. |

## Check of each statement against the rendered page

For each target, `drive.py fetch` fetched the arXiv version named in `target.json` (each text is byte-identical to the phase-A2 or phase-A3 text, and every statement lies inside the pipeline's 400,000-character cut: the latest, y001 and y005, at about character 317,000 of 406,000), and the pipeline's own reader at its own effort wrote `statement.md` and the recall probe `probe.md`. These calls ran through drive.py's `prep` with its log redirected to `b2/prep-calls.jsonl`, so that B1's `run-calls.jsonl` was not touched (README, phase B2). All ten probes answered that the model does not know whether the statement is true or false and knows no counterexample.

Each `statement.md` was compared with the statement on the rendered PDF page, read as an image; definitions on other pages were checked in the text layer, as listed. Where our refutable reading differs from the print, or the extraction lacks a definition the reading needs, there is a `statement-corrected.md`: the extracted statement unchanged, followed by one paragraph marked as added by a person, because it is input from our side rather than the pipeline's own extraction. As in B1, the comparison and those paragraphs were drafted by Claude (Anthropic) for the authors, and **a person reads them against the rendered pages before the amendment is published**; that reading had not happened when this file was written. GPT-6.2 Astra then compared each added paragraph with the paper (one call each, recorded in `statement-review/y0NN.md` and `b2/calls.jsonl`, told not to judge truth or propose counterexamples). Its points were checked against the paper and the corrections listed below were made; the reviews were of the drafts, before those corrections.

| Target | Rendered page read (other pages: text layer) | Extraction faithful? | Corrected statement | Review and changes |
|---|---|---|---|---|
| y001 | 57 (10, 11, 36) | Yes; it quotes the conjecture's first clause and the item 7 row of Table 3 | Yes: item 7 only, and only the upper half (Proposition 5.53 proves the lower), written out as Tr(ρ(B^{1/2}AB^{1/2})²) ≤ G² Tr(ρBA²B) | No error found. |
| y002 | 50, 51 (14, 46, 55) | Yes; every definition is quoted, (7.24) with the Gaussian binomial, checked on the rendered p. 46 | Yes: the identity coefficient by coefficient, the rule for k + n < 0 in (7.51), and the conventions for E₂ and θ | No error found. |
| y003 | 8 (2, 3, 5, 14) | Yes; it quotes the open-case paragraph and Definition A.1 | Yes: our universal reading, with the eight variables, the four outputs and "parts" defined | No error found; rational coefficients noted as sufficient, not necessary. |
| y004 | 2 (3) | Yes | Yes: the case n = 6 only, NLB₆ = 26 from the paper's p. 2, and the refutable half NLB₁₂ ≤ 2010 | Removed the claim that Dobbertin's construction attains 2010, which the paper does not state; removed "first open case", since n = 5 is open as far as the paper goes. |
| y005 | 58 (30, 31) | Yes; general p, with the definitions of c_p^T and t_p | Yes: p = ½ on matrix algebras (a special case of the question, the case the paper calls a conjecture), and only the upper half (Theorem 5.40(c) proves the lower) | Page references corrected (the problem runs onto p. 59); added that an upper bound on t_{1/2} must cover all x. |
| y006 | 47 (35, 37, 39–41, 85) | Yes; it quotes Theorems 11.6 and 11.12 and the definitions of F and D | Yes: our universal reading, D_R written out, f(m_t) ≠ 0 at every tetrahedron of the word | Page references corrected (Theorem 11.6 is stated on p. 41, D_R on p. 35); dropped a restriction to Bethe classes that the paper does not need; added that a witness answers the question and does not contradict Theorem 11.12. |
| y007 | 7 (1–3) | Yes, with the recurrence (2.3), K_m (2.4) and P_m (2.5) | No | — |
| y008 | 31 (4, 5, 32, 52, 53) | Yes; it quotes the open problem and the model | Yes: N = 17 only, the model at η = 0, S*(17) from Eq. (80) and Table 10 | Every feasibility condition of Section 2.1 listed in the criterion; a non-spinal tie does not refute; page references extended. |
| y009 | 20 (6, 7, 18, 32) | Yes | Yes: every overlap-greedy run, any tie-breaking, against every partial k-sequence | Page references corrected; fresh symbols stated; what O_k counts made explicit. |
| y010 | 13 (12) | Yes, with (2.18) and (2.22) | Yes: "≃" read as injectivity of the natural map, OLE_{|A|>N} = OLE ∩ F_> | Extended from N ≥ 1 to N ≥ 0, since the paper treats N = 0; multipliers in ℚ[T_•]; the certificate must use the full span of trace-monomial multiples. |

## Pinned inputs

Each replicate folder holds the paper text, `target.json` and the statement the run reads (`statement.md`, a copy of `statement-corrected.md` where one exists). `drive.py reps` does not overwrite an existing copy, so after any edit to a base folder's statement the replicate's `statement.md` must be deleted and copied again, and its hash below updated. SHA-256 of each `targets/y0NN-r1/statement.md`:

| Replicate | Statement read by the run | SHA-256 |
|---|---|---|
| y001-r1 | corrected | 0d4b42dede164fc8e8d6d7265ce78004eb97778410586053503ea63897dc6f28 |
| y002-r1 | corrected | 481df0203f96dd1cd71dbd16359fa5d7983fcb354eccdeb5a7d8e13783d31c08 |
| y003-r1 | corrected | f2a4e9db8ba7569580c9ca6e679400360b161a9b1ee1ec7a490a84f946931d41 |
| y004-r1 | corrected | 1e67b9ceb5a8e3ad3717544c732383cfa46ae4bf65e1fcdda7458ff630f96796 |
| y005-r1 | corrected | 953a32815a2910512140e74435a0c34ee0513408149ca9934d1b8f2976653a74 |
| y006-r1 | corrected | 9b497a6b180a671df75e4345a67812294583c88456952689483aec52a3a8619a |
| y007-r1 | as extracted | b158500181a9372502de5a0f47511c66a87e6c980534f94ec91ef1367b200e0f |
| y008-r1 | corrected | 6db8e128aa3ac303c045e0b5b313661545682be2cd5013820bdacaaddda632d3 |
| y009-r1 | corrected | a2c50b24fb0bf529e7d1ed942492e3d96da4b993c03c269fd99bb837f9e78332 |
| y010-r1 | corrected | f5f36ae12683d7a1e396ddc30b94612d659c34b40398a8508ae634c1e4cd04bd |

## Dropped before any run (December 4, 2026)

None. The prior-work check ([prior-b2.md](prior-b2.md)) found no record that settles or claims to settle any of the ten statements as its run reads it, so ten replicates are queued. The Zenodo dataset that lists "best known 2,012" for twelve-variable balanced functions, which would refute y004 if a function attained it, was traced: it gives no function or source for that value, its own function reaches 2,010, and its sixteen-variable entry in the same column exceeds an upper bound that a deposit claims with a Lean proof (Zenodo 10.5281/zenodo.24546078, unrefereed), so the column is not evidence of a construction (prior-b2.md, y004).
