# Selection, follow-up targets, round 2

Targets prepared on December 3, 2026 for review, by the method of the first round ([selection-followups.md](selection-followups.md)). They come from the problems that our results leave open after the first round of follow-ups, and from sources that literature audits brought in since. No amendment in [README.md](README.md) covers them yet, and nothing here is queued: [queue-followups-2.txt](queue-followups-2.txt) lists one round-1 replicate per target for the reviewer. A draft of the amendment is at the end.

## What changed since round 1

These are now settled, and no target below depends on them being open:

- Hlavinka's Conjecture 5.5 fails for every k ≥ 3 (E4 in [hand-checks.md](hand-checks.md)), in Lean.
- Benedetti–Menara Question 9.3 has a negative answer for d = 4, that is in dimension 3 (E5), in Lean.
- Chen's Conjecture 3.10 fails in rank 5 (E6). Rank 4 was searched with no failure (E7), which is evidence only.
- Stapledon's Conjecture 12.4 fails in its fixed-interior-point case (E8), in Lean.

Makhlin's monomial question (f001) has a pending claim at n = 12. It is treated as open, and no target below depends on its outcome.

## Sources

One GPT-6.2 Astra call per source, with the round-1 prompt unchanged, the source's full text and the README of the matching result as on main of this repository. For the Chen sources the README on main predates E6 and E7, so those two hand-check entries were appended to it, under a heading saying so.

| Source | Version read | Result README passed |
|---|---|---|
| Clarke and Kölbl, arXiv:2412.06524 | v2 (latest; the published version in Forum of Mathematics, Sigma was not read) | stapledon-equivariant-ehrhart |
| Clarke, arXiv:2610.17988 | v1 (only version) | stapledon-equivariant-ehrhart |
| Stapledon, arXiv:2311.17273 | v3 (latest) | stapledon-equivariant-ehrhart |
| Ziegler, "A counterexample to Stapledon's effectiveness conjecture", Zenodo 10.5281/zenodo.23202549 | version 2 of record 23202548 (the PDF read in round 1, same bytes) | stapledon-equivariant-ehrhart |
| Holmes, arXiv:1611.07354 | v3 (latest) | normal-complexes-hirsch-fd1 |
| Gao and Hänni, "Boolean elements in the Bruhat order", Combinatorial Theory 5(3) (2025) #13 | the journal PDF (the arXiv v1 has no Questions 4.4 and 4.5) | hlavinka-weak-boolean-patterns |
| Negron and Schedler, arXiv:1809.08715 | v2 (latest) | hall-littlewood-schur-positivity |
| Belmans and Smirnov, arXiv:1911.09414 | v2 (latest) | hall-littlewood-schur-positivity |
| Hlavinka, arXiv:2611.12751 (round 1 source) | v1 (only version) | hlavinka-weak-boolean-patterns |
| Benedetti and Menara, arXiv:2611.08071 (round 1 source) | v1 (only version) | normal-complexes-hirsch-fd1 |
| Chen, arXiv:2601.21496 (round 1 source) | v4 (latest) | chen-cluster-monomial-log-concavity, with E6 and E7 |
| Chen, arXiv:2610.09312 (round 1 source) | v3 (latest) | chen-cluster-monomial-log-concavity, with E6 and E7 |
| Stapledon, arXiv:1003.5875 (round 1 source) | v3 (latest) | stapledon-equivariant-ehrhart |

## Method

Each of the 13 calls was asked, as in round 1, for every open statement in the source and every statement the result directly suggests that one explicit finite object could refute, with an exact check of a few minutes in Python with the standard library or sympy, and that the result does not already settle, even after a trivial modification of the witness. Each statement was to be quoted verbatim with its label and page, and every numbered item rejected was to be listed with a reason. All 13 answers parsed, and every one of the 134 quoted candidates occurs in the source's text layer. The prompt, the sources and the answers were kept outside the repository.

The README passed with each of the eight new sources is about a statement in a different paper, while the prompt tells the model the result is about a statement in the source. Its "what our result does" field was therefore read with care for those sources.

Round 1's hand rule was applied to the restrictions Astra proposed. A restriction is kept when it fixes a parameter that defines the class (dimension, rank, k, number of variables) or a class that someone posed separately, and our witnesses say nothing about the other values. Restrictions on the size of the witness (dimension of a smaller counterexample, group order, degree) ask only for a smaller counterexample and are dropped, and so are hypotheses nobody has posed (IDP for Conjecture 12.2, abelian or cyclic groups, closed or orientable surfaces, spheres, balls, path-shaped seeds, squarefree monomials). The reason recorded for such drops is "not posed by anyone", not "settled".

Two of the kept targets turn a question that asks whether an example exists into the statement that none exists (f015), or a characterisation question into a closure property (f020). Those readings are ours, and the corrected statements say so.

Prior work was checked before any target folder was made (below). Each kept statement was then read on the rendered page; pages below are printed page numbers. None was misquoted. One exact computation was run on the runner (`search.yml`) to decide the scope of f018 (see its entry); no code ran on this machine.

## Targets

| Target | Source | Label | Restriction (statement-corrected.md) |
|---|---|---|---|
| f012 | 2311.17273v3 | Question 4.36 (p. 40; repeated in 2412.06524v2, pp. 4 and 26) | none: Conjecture 1.3 (p. 3) under a G-invariant lattice triangulation |
| f013 | 2412.06524v2 | Conjecture 1.5 (p. 4) | Stapledon's special case (1003.5875v3, p. 37): a G-fixed lattice point in the interior; the combination is ours |
| f014 | 2610.17988v1 | Conjecture 8.5 (p. 38) | none |
| f015 | Zenodo 23202549 | Question 8.2 (p. 7) | the negation of its second sentence: an IDP polytope Q with h*_Q(−1) = 0 has h*_Q(t)/(1 + t) ≥ 0 |
| f016 | 2311.17273v3 | Question 3.10 (p. 23) | the second statement only: effectiveness of h*_N when exp(G) divides N |
| f017 | 2611.08071v1 | Question 9.3 (p. 21) | dimension 4 (d = 5) |
| f018 | 2601.21496v4 | Conjecture 3.10 (p. 10) | ranks n = 4 and n = 6 |
| f019 | 2601.21496v4 | Conjecture 5.11(1) (p. 22) | the unimodality half, ranks n = 4, 5, 6, read slice by slice as in f007 |
| f020 | Combinatorial Theory 5(3) #13 | Question 4.4 (p. 18) | read as closure of the 2-boolean elements under BP containment, and under linear containment |

The cids continue round 1's numbering: 9012 to 9020 for f012 to f020, which index no row of `candidates.json`. For f015 and f020, whose sources are not on arXiv, the `arxiv_id` field names the record ("Zenodo 10.5281/zenodo.23202549 (A. S. Ziegler, not on arXiv)", and the journal issue for Gao and Hänni), and `paper.txt` is the PDF's text layer, placed by hand as round 1 did for the MathOverflow thread. For the other seven, `drive.py fetch` fetched the arXiv version above.

`drive.py prep` ran on all nine targets. Every `statement.md` and `probe.md` was read. Each labelled statement the reader quoted agrees with the rendered page; the quoted definitions were spot-checked against the text layer only. No prep call failed. All nine probes say they do not know whether the statement is settled and give no counterexample. For each target, `targets/<id>/statement-corrected.md` is the extracted statement unchanged (checked byte for byte), followed by one paragraph marked "Added by a person, pending the reviewer's check against the rendered pages". `<id>-r1/statement.md` is a copy of the corrected file, checked with `cmp`. Where a statement has known counterexamples outside the target, its corrected paragraph names them, so that a run does not rediscover them.

## Candidates by source

**arXiv:2311.17273v3** (Stapledon 2023).
- *Kept:* Question 4.36 (f012) and the second statement of Question 3.10 (f016).
- *Settled:*
  - Conjecture 1.2 (the effectiveness conjecture), by Chalmers's S₃ polytope, Clarke's Examples 5.6 and 5.7 and Ziegler's examples.
  - Conjecture 1.3 as stated, by Example 4.35 in this paper; its fixed-interior-point case by our E8.
  - [Sta11a, Conjecture 12.1], in this paper (Examples 4.37–4.39) and by Elia, Kim and Supina.
  - The converses of Theorem 1.4 that start from polynomiality, by the effectiveness counterexamples.
- *No cheap exact check:*
  - the first statement of Question 3.10, and Question 3.22, since refuting either needs a proof that no invariant (regular) lattice triangulation exists;
  - Question 4.33 and the open case after it (Example 2.16), which need a proof that no linear system of parameters of a given type exists.
- *Not posed by anyone:* Conjecture 12.2 under the integer decomposition property, for cyclic or abelian groups, with |G| < 30, in dimension at most 13, under a G-invariant triangulation; Conjecture 1.3 in dimension at most 16, or for reflexive polytopes; the triangulation-per-cyclic-subgroup criterion of Example 4.39 turned into an implication.
- *Not statements:* the request to extend the theory to rational polytopes, the remark on other commutative-algebra results, and the combinatorial-formula problem in Example 3.7.

**arXiv:2412.06524v2** (Clarke and Kölbl).
- *Kept:* Conjecture 1.5 in the fixed-interior-point case (f013). Stapledon's triangulation question, repeated on pages 4 and 26, is f012.
- *Settled:* Conjecture 1.5 as stated, by its own Example 1.6 and by Stapledon's Example 4.35. Conjecture 1.3 (the first clause is Stapledon's Conjecture 12.3, f010 of round 1; the second is refuted by our Conjecture 12.2 result).
- *Subsumed:* the middle part of Question 6.4 (Conjecture 1.5 for hypersimplices with an invariant triangulation) is the hypersimplex case of f012.
- *Not a target:* Conjecture 6.3. GPT-6.2 Astra notes that its maximality clause fails as printed for k = 1 (Δ_{1,n} is a simplex, invariant under all of S_n); this is a degenerate case the authors surely did not intend, and was not checked further. Its claimed negative answer to the dihedral part of Question 6.4 (the winding number is not dihedrally invariant) shows only that one model fails, not that the coefficients are not permutation representations, and was not checked.
- *Not refutable by one object:* the request for a simpler proof of Theorem 4.1, Question 6.1 (asks for multiplicities) and the first part of Question 6.4 (a classification).
- *Not posed by anyone:* the IDP, cyclic, abelian, order and dimension restrictions of Conjecture 1.3, and the reflexive case of Conjecture 1.5.

**arXiv:2610.17988v1** (Clarke).
- *Kept:* Conjecture 8.5 (f014).
- *Settled:*
  - Conjecture 2.1, by its own Examples 5.6 and 5.7 and §9.
  - The dichotomy suggested before Question 8.8 (E either empty or all odd integers) is answered negatively in a claimed note by E. Badalov, figshare 10.6084/m9.figshare.35185750 (December 2, 2026): for Example 5.6, φ_{mP} is effective exactly for m ≥ 2. Only the abstract was read. GPT-6.2 Astra independently sketched the same for 3P.
  - The implications (5) ⇒ (4) and (4) ⇒ (3′) of Question 3.2, in this paper (Examples 5.6–5.7, Corollary 8.4).
- *Asks for a smaller witness:* Question 6.8 (the least dimension of an order-two counterexample, known to be at most six), and its sharpness for order two.
- *An existence question that refutes nothing:* Question 6.7 (a 3-dimensional polynomial example with an obstructing face). Ziegler and Chalmers claim effectiveness holds in dimension three (preprints.org 202611.1588, not read).
- *No cheap exact check:* the converse (3′) ⇒ (3) of Question 3.2.
- *Not refutable by one object:* Question 6.9 (classification) and Question 8.8 itself.
- *Flagged, not dropped as settled:*
  - Question 6.6. GPT-6.2 Astra argues that Ziegler's 13-dimensional R(Q) is minimal in the question's sense with normalised volume 28 and h*₂ = 2, which would answer it negatively. Not checked.
  - Conjecture 8.7. GPT-6.2 Astra sketches a short proof for odd dilates (multiply φ_P by ∏_j Σ_{a<m} λ_j^a t^a, which is effective and equals det(I − t^m ρ)/det(I − tρ) for odd m, then take every m-th coefficient). Not checked; a proof is preregistered as the-omega-institute/trureturing #26306 (open). Either way it is not a counterexample target.
  - The question in Remark 8.9 (does polynomiality of φ[t] imply that φ[1] is a permutation representation, for order two). GPT-6.2 Astra sketches a volume-doubling proof. Not checked.
- *Not posed by anyone:* IDP, cyclic, abelian, order and dimension restrictions of Conjecture 12.2, and the reflexive and dimension restrictions of Conjecture 12.4.

**Zenodo 23202549** (Ziegler).
- *Kept:* Question 8.2, as the negation of its second sentence (f015).
- *Asks for a smaller witness:* the smallest dimension of a counterexample ("not known", page 6), and an order-two example in dimension 4 to 7.
- *Settled:* Stapledon's Conjecture 12.1 and the effectiveness conjecture, by this note.

**arXiv:1611.07354v3** (Holmes).
- *Nothing kept.*
- *Kept elsewhere:* the fd = 1 Hirsch question in dimension 4 that GPT-6.2 Astra derived from Remark 5.6 is f017, from its source.
- *Beyond 2n:* "do the bounds of Larman and Barnette hold for larger values of d?" Larman's bound is 2^{d−3}n, so a counterexample at d = 4 needs a normal complex with diameter above 2n, the target Santos calls "an extremely ambitious goal" (excluded in round 1 for the same reason). For Barnette's bound, Holmes reports failures for d = 3, 4, 5; GPT-6.2 Astra reads Remark 3.6 as needing more than 2n for d ≥ 6 too. The 2n bound itself is excluded for the same reason.
- *Not refutable by one object:* the polynomial and linear bound questions, the d-step generalisation, and the request for the largest diameters at d = 5, n = 10 and d = 6, n = 12.
- *Settled:* the d-step conjecture in this class (µ(4, 8) = 6 > 4, Proposition A.11); the 1.05n question, by Holmes's Theorem 5.3 and by E1.
- *Not posed by anyone:* orientable or closed surfaces, pseudomanifolds without boundary, 3-spheres, 3-balls and bounded polytopes with fd = 1; the 3-banner case.

**Combinatorial Theory 5(3) #13** (Gao and Hänni).
- *Kept:* Question 4.4 (f020), with the closure reading.
- *Not refutable by one object:* Question 4.5 (asks for another notion of k-boolean that is a pattern condition) and the extension to Coxeter groups (page 3).
- *Not posed by anyone:* strong-to-weak heredity for k ≥ 3, deletion with a loss of one, size bounds below 4k − 1, and the inversion-budget class.

**arXiv:1809.08715v2** (Negron and Schedler) and **arXiv:1911.09414v2** (Belmans and Smirnov).
- *Nothing kept.*
- *Settled:* the vanishing of H^{>0}(G/P, ∧^• T_{G/P}) for maximal parabolics in general, by Belmans and Smirnov's Proposition D (SGr(3, 2n), n ≥ 4); the experts' expectation for partial flag varieties (page 2 of Belmans–Smirnov), by the same and by the full-flag computations.
- *Flagged:* whether HH•(G/P) is generated by HH¹ (Remark 20(1)); GPT-6.2 Astra argues from global vector fields that it is not, in general. Not checked, and not a counterexample target either way.
- *No cheap exact check:* Conjecture F (a counterexample must have every higher cohomology group vanish, which Euler characteristics cannot certify), the inclusion of OGr(n − 1, 2n + 1), Remark 46 and the degeneration questions of Appendix A (all need the differentials of a spectral sequence where the Euler characteristic is zero), and the expectation that Bott vanishing fails for every G/P other than projective space (needs every ample twist).
- *Not statements, or existential:* "It seems likely that the conditions of the corollary hold for some other homogeneous spaces" (Negron–Schedler, Remark 2.2), Remark 8.6, and the requests in Remark 20(2) and Remark A.3.
- *Famous or not cheap:* Conjectures 10.5 and 10.7 of Negron–Schedler, Ruan's conjecture, the Ginzburg–Kaledin conjecture.
- *Already targets, or depending on f001:* every Hall–Littlewood restatement Astra derived (Stanley's claim for n = 4, 5 is f002; Makhlin's monomial question is f001, pending; honest characters for ∧^p T with p ≤ 3 is the same problem in other t-degrees).
- *Not posed by anyone:* gaps at least 3, at least one gap above 2 at n = 6, gaps at least max(2, n − 2), and real t in [0, 1] (all dropped in round 1 too).

**arXiv:2611.12751v1** (Hlavinka). Nothing kept.
- *Settled:* Conjecture 5.5 for every k (E4); the page-49 refinement, as literally worded (E3).
- *No cheap exact check:* the positroid inheritance question after Theorem 5.19 (as in round 1), and the mirror-symmetry statements.
- *Not posed by anyone:* size bounds below 4k − 1, a loss of one in Lemma 5.4, a (k + 1) bound for all patterns, strong-to-weak heredity, and the inversion-budget class.

**arXiv:2611.08071v1** (Benedetti and Menara).
- *Kept:* Question 9.3 in dimension 4 (f017).
- *Already targets:* Question 9.4, first alternative (f006).
- *Settled or claimed, as in round 1:* Question 9.1 (trureturing #31369); Conjecture 7.1 (claimed disproof in lefttosolve2/open-math-agents pull request #183648, still open; r = 2 claimed proved by S. Levinstein, Zenodo 10.5281/zenodo.24536098).
- *Beyond 2n:* Questions 9.5 and 9.6, and the 2n bound.
- *No fixed cutoff:* Question 9.2. GPT-6.2 Astra notes that the 7-vertex witness already rules out every cutoff of at least 7 on the overlap support; a cutoff of 6 or less was posed by nobody.
- *Not posed by anyone:* 6n/5 in dimension 2, closed or orientable surfaces, 3-balls, spheres, the 3-banner case, and 1.05n for polytopes (a version of Santos's problem).

**arXiv:2601.21496v4 and arXiv:2610.09312v3** (Chen).
- *Kept:* Conjecture 3.10 for n = 4 and n = 6 (f018), and the unimodality half of Conjecture 5.11(1) for n = 4, 5, 6 (f019).
- *Settled:* Conjecture 3.10 and both halves of Conjecture 5.11(1) as printed (A₇, merged; log-concavity also A₅, E6); Conjecture 5.11(2) and Question 8.2 of 2610.09312 (merged).
- *Not posed by anyone:* even ranks as a class, seeds without an internal triangle (path quivers), pure powers, squarefree monomials, monomials in diagonals through one vertex, seeds one flip from a fan, degree bounds, fixed seed classes, and the A₅ octagon seed without the pair 27, 35.
- *A consequence only:* interval support of every slice (as in round 1), and Lemma 3.9 without interval support.

**arXiv:1003.5875v3** (Stapledon 2011).
- *Kept elsewhere:* the fixed-interior-point case with effectiveness is f013, from Clarke and Kölbl's wording.
- *Already targets:* Conjecture 12.3 (f010; GPT-6.2 Astra again sketched an integrality argument, not checked, and the f010 run finished without a counterexample).
- *Settled:* Conjectures 12.1, 12.2, 12.4 and its fixed-interior-point special case.
- *Not posed by anyone:* Conjecture 12.2 for cyclic, abelian, IDP, non-degenerate-hypersurface or fixed-interior-point cases, and with virtual permutation characters; the reflexive and dimension restrictions of 12.4. GPT-6.2 Astra also claims that a smaller version of our 12.2 witness exists (three-coordinate blocks rotated by an element of order 3); not checked.
- *Not refutable by one object:* the research directions on page 37, as in round 1.

## Prior work before compute

Checked on December 3, 2026, before any target folder was made.

- **Issues and pull requests.** GitHub's issue and pull-request search ran over the seven repositories together (the-omega-institute/trureturing, 1337isnot1337/solved-conjectures, mxym/math, Javiops/conjeturas-resultados, kolinhuang0427/open-math-results, s66lem/conjectures, lefttosolve2/open-math-agents): every source id with and without its version suffix, 2408.03792, 2007.08490, 2609.10513, the Zenodo ids 23202548 and 23202549, and keyword queries for every kept candidate: 57 queries in all, including the two calibration queries below, all returning without error. The query form was checked first on known hits: "2611.22824v1" returns trureturing #31996, and "2307.10852" returns open-math-agents #110931.
- **File trees.** The full trees of s66lem/conjectures, Javiops/conjeturas-resultados, 1337isnot1337/solved-conjectures, mxym/math and kolinhuang0427/open-math-results were searched by name. The trees of trureturing and open-math-agents were truncated by the API and were searched only in part; their issues and pull requests were searched in full.
- **DataCite.** Zenodo only, then all clients, by relevance, for each topic. The search was checked first on a known hit: "near-Hadamard" returns 10.5281/zenodo.24265532.
- **Citing works.** OpenAlex lists 6 works citing 2311.17273, 4 citing 2412.06524, 1 citing 2610.17988, 1 citing 2601.21496 (that is 2610.09312), none citing 2610.09312 or 2611.08071, 7 citing 1611.07354 and 8 citing Gao–Hänni. Those on equivariant Ehrhart theory were read where they bear on a kept statement (2610.17988, 2610.41529, 2606.11005, 2605.15061, 2505.07623, 2511.16612, 2608.27438); none mentions Question 4.36, Question 3.10, Conjecture 8.5 beyond its source, or the integer decomposition property in the equivariant setting. Semantic Scholar was not queried.
- **Papers.** Ferroni's arXiv:2609.10513v2 was read for f015: its IDP polytopes with non-unimodal h* are Cayley sums of rectangular prisms, and it does not consider h*(−1) or the quotient by 1 + t.
- **Web search.** Searches on each kept statement found nothing beyond the papers listed.
- **lefttosolve.** The pages for the new source ids were not opened.

Hits that do not settle the kept targets:
- f014: trureturing #26354 (open) is a preregistered attempt to prove Conjecture 8.5. After two rounds it was paused, with no counterexample and no convention error reported.
- f018 and f019: trureturing #34246 (open) probed seed independence in A₄ to A₆ up to total degree 4.
- f017: E. Ferudun, Zenodo 10.5281/zenodo.23072343 (September 30, 2026), is about 2-dimensional surfaces with boundary; see Flags.

## Flags for the reviewer

- **Prior work on a merged result, found while checking f017.** E. Ferudun, "A Negative Answer to a Question of Santos on the Dual Diameter of Surfaces with Boundary", Zenodo 10.5281/zenodo.23072343 (deposited September 30, 2026; only the abstract was read). It gives a 7-vertex triangulation of the real projective plane minus two discs with dual diameter 5, which it identifies with a complex of Holmes; that is our merged 2-dimensional witness. Gluing copies along boundary edges, it gets f̄(2, n) ≥ n − 3 + ⌊(n − 2)/5⌋, which at n = 5t + 2 is E1's 6t − 1. The merged `results/normal-complexes-hirsch-fd1` README does not cite it; it predates our merge and E1. It does not compute flag deficiency. This folder was not edited.
- **f018, rank 6.** Gluing a triangle onto the octagon of the A₅ witness does not carry the failure over: with the triangle on boundary edge 07 or on boundary edge 12 (edges that occur only in p₂₇'s expansion), the corresponding nonagon monomials p₂₇ · p₃₅^m for m = 24 and 30 have no log-concavity failure in any direction. This was an exact computation on the runner, with the octagon as a control (it reproduced all 12 violations of E6 and the row 85,189,605,930, 26,293,088,250, 8,413,788,240) and a planted defect that was flagged. Other edges, other exponents and other monomials were not tried. Rank 4 is low-promise after E7; rank 6 is the open part with more room.
- **Readings fixed by hand.**
  - f013 combines Clarke and Kölbl's hypothesis (H* an effective polynomial) with Stapledon's special case (a fixed interior lattice point). Each is posed; the combination is not.
  - f015 is the negation of an existence question, restricted to the single-polytope sentence; an IDP counterexample to the first sentence also counts.
  - f016 is the second statement of Question 3.10 only.
  - f019 reads Definition 3.2 slice by slice, as f007 did.
  - f020 reads Question 4.4 as closure under containment. The transitivity of both containments, which makes closure necessary, is our argument. Its notion of 2-boolean for Weyl groups is the abstract's, since Definition 4.1 covers permutations only. This is the lowest-confidence target: the run has to implement BP containment in non-type-A Weyl groups.
- **Probe prompts for f015 and f020** read "arXiv:Zenodo …" and "arXiv:Combinatorial Theory …", because `drive.py prep` always writes "arXiv:". Both probes said they did not know.
- **GPT-6.2 Astra's unchecked proof sketches,** recorded as leads, not as reasons for any drop: Clarke's Conjecture 8.7 for odd dilates; the question in Clarke's Remark 8.9; integrality in Stapledon's Conjecture 12.3; a negative answer to Clarke's Question 6.6 through Ziegler's R(Q); a smaller witness for Conjecture 12.2; a negative answer to Belmans–Smirnov Remark 20(1).
- **Coverage limits.** Semantic Scholar was not queried. The trureturing and open-math-agents trees were searched only in part. The lefttosolve pages for the new ids were not opened. Clarke and Kölbl were read in arXiv v2, not in the published version. The Ziegler–Chalmers dimension-three preprint (preprints.org 202611.1588) could not be read.
- **Hard or low-promise targets.** f017 needs a 4-dimensional normal complex with fd = 1 beyond the Hirsch bound; none is known, and cones do not work. f014 has resisted a preregistered proof attempt but no counterexample is known. f016 needs a group whose exponent is smaller than its order; none of the known effectiveness counterexamples has one.
- **Scripts with `c????` slug patterns** skip the f targets, as in round 1.

## Draft amendment (not yet in README.md)

**Ninth amendment, December 3, 2026, before the runs it adds.** *Second round of follow-up targets.* After the first round settled Hlavinka's Conjecture 5.5 for every k ≥ 3, Benedetti–Menara Question 9.3 in dimension 3, Chen's Conjecture 3.10 in rank 5 and Stapledon's Conjecture 12.4 in its fixed-interior-point case, the same method was applied again: GPT-6.2 Astra, with the round-1 prompt unchanged, read in full the round-1 sources whose results moved and the sources that literature audits had brought in (Clarke and Kölbl, Clarke, Stapledon 2023, Ziegler's note, Holmes, Gao and Hänni, Negron and Schedler, Belmans and Smirnov), and listed open statements one object could refute; a person kept those quoted correctly from the rendered pages and still open after a prior-work search in the AI-result repositories, on Zenodo and in the citing papers, under round 1's rule for restrictions. The nine kept are `f012` to `f020` ([selection-followups-2.md](selection-followups-2.md)). Two are readings of questions rather than conjectures (`f015`, the negation of an existence question; `f020`, a characterisation question read as closure under containment), and one (`f013`) combines a restatement and a special case posed in different papers; each says so in its corrected statement. Each target gets one round-1 replicate on its corrected statement, which a person wrote and which is checked against the rendered source before its run starts. Like the first round, these are reported apart from the cited-conjecture tranches as human-selected input, and the phase-2, near-miss and original-comparison scripts do not apply to them. Makhlin's monomial question (`f001`) is treated as open, and no target depends on its outcome.
