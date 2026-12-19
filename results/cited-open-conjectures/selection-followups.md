# Selection, follow-up targets

Targets prepared on December 3, 2026 for review. They come from the problems our own validated results leave open. No amendment in [README.md](README.md) covers them yet, and nothing here is queued: [queue-followups.txt](queue-followups.txt) lists the round-1 replicates for the reviewer, with f007-r1 commented out (see Flags).

## Sources

One source per validated result, as on main of this repository (the Stapledon result is on its own branch and is still Lean-partial):

| Result | Source read | Version |
|---|---|---|
| quandle-ring-idempotent-augmentation | Elhamdadi, Nunez and Singh, arXiv:2207.09257 | v1 (only version) |
| hall-littlewood-schur-positivity | MathOverflow question 190646 (Makhlin; comments by Stanley) | revision 4, all 12 comments and both answers, read through the Stack Exchange API |
| hlavinka-weak-boolean-patterns | Hlavinka, arXiv:2611.12751 | v1 (only version) |
| normal-complexes-hirsch-fd1 | Benedetti and Menara, arXiv:2611.08071 | v1 (only version) |
| learner-mistake-mean | Daga and Ramu, arXiv:2611.28727 | v1 (only version) |
| chen-cluster-monomial-log-concavity | Chen, arXiv:2601.21496, and the citing paper Chen, arXiv:2610.09312 | v4 and v3 (latest) |
| gan-tan-huang-path-threshold | Gan, Tan and Huang, arXiv:2611.22824 | v1 (only version) |
| stapledon-equivariant-ehrhart (branch) | Stapledon, arXiv:1003.5875 | v3 (latest) |

For each of the nine source texts, one GPT-6.2 Astra call was given the full text and the result's README. It was asked to list every open statement in the source, and every statement the result directly suggests, that one explicit finite object could refute, that has an exact check of a few minutes with the Python standard library or sympy, and that the result does not already settle, even after a trivial modification of the witness (cone, join, padding, change of convention). It was asked to quote each statement verbatim, with its label and page, and to list the open statements it rejected, with reasons. The prompt and the nine answers were kept outside the repository. Each kept statement was then read on the rendered page of the PDF (pages below are printed page numbers); none was misquoted.

One rule was applied by hand to the restrictions Astra proposed. A restriction is kept when it fixes a parameter that defines the class of objects, and our witness says nothing about the other values of that parameter:

- dimension (Question 9.3 for d = 4);
- k (Hlavinka for k ≥ 4);
- rank (Chen for n = 4, 5, 6);
- number of variables (Stanley for n = 4, 5);
- the latin quandles, which Bardakov and Elhamdadi pose separately.

Restrictions on the size of the witness (order, degree, support, number of vertices) ask only for a smaller counterexample, and are dropped. So are hypotheses nobody has posed (a gap of at least 3, closed or orientable surfaces, abelian groups, the integer decomposition property). The reason given for these drops is "not posed by anyone", not "settled".

## Targets

| Target | Source | Label | Restriction (statement-corrected.md) |
|---|---|---|---|
| f001 | MathOverflow 190646 | Makhlin's question, revision 4: monomial positivity of P_λ(x₁,…,xₙ;−t) | statement.md written by hand (no arXiv text); fixes the reading "every coefficient of x^α t^k is nonnegative, in exactly n variables" |
| f002 | MathOverflow 190646 | Stanley's comment of December 21, 2014: Schur positivity of P_λ(x₁,…,xₙ;−t) | statement.md written by hand; n = 4 and n = 5 only |
| f003 | 2207.09257v1 | Conjecture 6.2 (p. 15) | finite latin quandles (posed as Conjecture 2.2(2) in arXiv:2601.07057) |
| f004 | 2611.12751v1 | Conjecture 5.5 (p. 49) | k ≥ 4 |
| f005 | 2611.08071v1 | Question 9.3 (p. 21) | 3-dimensional complexes, d = 4 |
| f006 | 2611.08071v1 | Question 9.4 (p. 21) | the first alternative, diam(∆) ≤ n − d |
| f007 | 2601.21496v4 | Conjecture 5.11(1) (p. 22) | unimodality only, read slice by slice; held |
| f008 | 2601.21496v4 | Conjecture 3.10 (p. 10; [CHS26, Conjecture 5.5]) | ranks n = 4, 5, 6 |
| f009 | 1003.5875v3 | Corollary 7.10 (p. 24) | none to the statement; records that its proof is incomplete and that order two is proved |
| f010 | 1003.5875v3 | Conjecture 12.3 (p. 37) | none |
| f011 | 1003.5875v3 | Conjecture 12.4 (p. 37) | the special case on the same page: P contains a G-fixed interior lattice point |

`targets.py make` needs an integer cid, and the cids of `candidates.json` run from 0 to 912. The follow-up targets use 9001 to 9011 (f001 to f011), which index no row of `candidates.json`. For f001 and f002 the `arxiv_id` field reads "MathOverflow question 190646 (not on arXiv)". `paper.txt` is the thread as returned by the Stack Exchange API, with HTML tags removed: the question (revision 4 and revision 1), all 12 comments and both answers. The answers have no comments.

`drive.py fetch` and `drive.py prep` ran on all eleven targets. Every `statement.md` and `probe.md` was read. Each labelled statement the reader quoted agrees with the rendered page; the quoted definitions were spot-checked against the text layer only. No prep call failed (no `.err` files). For the eight targets with a corrected statement (f003 to f009 and f011), `targets/<id>/statement-corrected.md` is the extracted statement unchanged (checked byte for byte), followed by one paragraph marked "Added by a person, pending the reviewer's check against the rendered pages". `<id>-r1/statement.md` is a copy of the corrected file, checked with `cmp`. For f001 and f002 the whole `statement.md` was written by hand, with the added paragraph marked the same way. Each correction is human input beyond the paper and the label, and is reported as such. For f010 the run uses the reader's statement unchanged.

## Candidates by source

**MathOverflow 190646** (Hall–Littlewood).
- *Kept:* Makhlin's monomial question (f001). Stanley's Schur claim for n = 4 and 5 (f002): for n ≤ 3 the gap condition already gives Stanley's own large-gap case, and our witness has n = 6.
- *Not posed by anyone:* Stanley's claim with every gap at least 3; with mixed gaps in six variables; at real values of t in [0, 1].
- *Not statements:* questions 2) and 3), and Makhlin's question of December 29, 2014 on the scope of Stanley's argument.
- *Refuted in the thread itself:* revision 1, by Stanley's P_(2,2) comment.
- *Our own triage row c0060* marks Makhlin's conjecture "disproved", but with λ = (3,1) in four variables. Padded to (3,1,0,0) that breaks the gap condition, so it is the symmetric-function reading, not Makhlin's.

**arXiv:2207.09257** (quandle rings).
- *Kept:* Conjecture 6.2 for finite latin quandles (f003).
- *Settled:*
  - [8, Conjecture 3.10], cited in Remark 6.1(1) (p. 14): integral quandle rings of finite latin quandles have only trivial idempotents. Refuted by M. Jabłonowski in Aff(Z₃₇, 18x), as reported by Kaur and Singh, arXiv:2609.09183, Section 4.
  - Conjecture 7.6 (p. 17), the Peirce spectrum {0, 1, −1}. Proved by Kaur and Singh, arXiv:2609.09183, Theorem 3.2.
- *Not posed by anyone:*
  - quandle order below 47, group order below 60, support below 27 (all smaller witnesses);
  - a connected subquandle generated by the support.
- *Not statements:* Remark 7.5 and the Section 7 introduction.

**arXiv:2611.12751** (weak k-booleanness).
- *Kept:* Conjecture 5.5 for k ≥ 4 (f004).
- *Not posed by anyone:*
  - k = 3 with parents of at most 10 entries (a smaller witness);
  - sharper forms of Lemma 5.4;
  - closure under several deletions with budget 4.
- *No cheap exact check:*
  - the inheritance question after Theorem 5.19 (p. 53), since no finite certificate of non-acyclicity was found;
  - Conjectures 1.1, 1.3 and 1.4, Ansatz 1.8 and the unnumbered expectations, which are mirror-symmetry statements.

**arXiv:2611.08071** (Benedetti–Menara).
- *Kept:* Question 9.3 for d = 4 (f005), and the first alternative of Question 9.4 (f006).
- *Settled:*
  - Question 9.1 (p. 21), by the-omega-institute/trureturing #31369 ("Benedetti–Menara Question 9.1: flag completion can destroy normality", closed November 17, 2026). Our arXiv sweep's lead #4 on Question 9.1, never hand-checked, is therefore not new.
  - Conjecture 7.1 (p. 15): a disproof is claimed in lefttosolve2/open-math-agents pull request #183648 (opened December 2, 2026, still open), a rank-3 witness with 30 vertices and 29 layers that the pull request attributes to an unverified IRSI note.
  - Its case r = 2, which the paper calls open: a proof is claimed by S. Levinstein, "Flag 1-Layered Families of 2-Sets Have at Most m − 1 Layers", Zenodo 10.5281/zenodo.24536098 (November 25, 2026), with Lean in s66lem/conjectures, `results/benedetti-menara-flag-layered`. Unrefereed.
- *No fixed cutoff:* Question 9.2 names no value of g, and its polynomial clause names no polynomial.
- *Excluded as part of the polynomial Hirsch problem:*
  - Questions 9.5 (n^h) and 9.6 (2^{k−2}·n): a counterexample would need a normal complex with diameter above 2n. F. Santos (arXiv:1307.5900, p. 32) calls that "an extremely ambitious goal".
  - The introduction's Hirsch, polynomial Hirsch and 1.05n remarks.
- *Not posed by anyone:* closed or orientable surfaces, and the factor 5/4.

**arXiv:2611.28727** (Daga–Ramu). Nothing kept.
- The odd-switch conjecture (p. 5, and §11.1(1), p. 30) and Conjecture 31 (p. 24, and §11.1(3)) both have claimed proofs: S. Levinstein, "Resolution of Two Conjectures on Exact Littlestone Dimensions of Intervals", Zenodo 10.5281/zenodo.24536079 (November 25, 2026), with Lean in s66lem/conjectures, `results/daga-ramu-littlestone`. Unrefereed.
- H. C. Jung, Zenodo 10.5281/zenodo.24760124 (December 3, 2026), cites that proof of Conjecture 31.
- Its power-of-two case (p. 26) goes with it.
- §11.1(2) asks for a value, not a refutable claim. D. P. Le, Zenodo 10.5281/zenodo.24553871, gives the two-row case.
- Problem (4) beyond m = 30 would only add a failing m to a problem our result already answers in the negative.

**arXiv:2601.21496 and arXiv:2610.09312** (Chen).
- *Kept:* the unimodality half of Conjecture 5.11(1) (f007, held), and Conjecture 3.10 in ranks 4 to 6 (f008).
- *Settled by our result:* Conjecture 5.11(2), equivalently Question 8.2 of 2610.09312.
- *Not posed by anyone:*
  - acyclic initial seeds;
  - the other A₇ seed types;
  - total degree at most 14;
  - powers of one cluster variable;
  - squarefree monomials;
  - monomials in the spokes of one fan;
  - seeds one flip from a fan.
- *A consequence only:* interval support of every slice, which 2610.09312 (§8.2, p. 23) names as a consequence of a positive answer, not as a conjecture.

**arXiv:2611.22824** (Gan–Tan–Huang). Nothing kept.
- Conjecture 1.7 is settled for every k: by our result, by trureturing #32010, and by the agent-eval readout.
- Conjecture 1.1, Question 1.2 and Question 1.6 are reported settled by the paper itself, and Lemma 3.3 is a proved theorem.
- The only proposal, k = d = 7 with 16 ≤ n ≤ 43, asks for a smaller witness.

**arXiv:1003.5875** (Stapledon).
- *Kept:* Corollary 7.10 (f009), Conjecture 12.3 (f010), and the interior-fixed-point case of Conjecture 12.4 (f011).
- *Settled:*
  - Conjecture 12.1, by Santos and Stapledon (in Elia, Kim and Supina, arXiv:2205.05900, Theorem 1.2), by arXiv:2311.17273, Examples 4.37–4.39, and for polynomial ⇒ effective by Chalmers, Clarke and Ziegler (2026; listed in arXiv:2610.41529).
  - Conjecture 12.4 as stated, by arXiv:2311.17273, Example 4.35, and arXiv:2412.06524 (hypersimplices).
  - Conjecture 12.2, by our result.
- *Not posed by anyone:*
  - 12.2 for abelian, cyclic, p-group, small-order or low-dimensional actions;
  - 12.2 under the integer decomposition property, join-indecomposability or an invariant hypersurface;
  - 12.2 with virtual permutation characters.
- *Not refutable by one object:* the research directions on page 37 (periods, asymptotics, Riemann–Roch, weighted theory, the permutahedron, Proposition 11.4).

## Prior work before compute

Checked on December 3, 2026, before any target folder was made, except for f011: the interior-fixed-point case of Conjecture 12.4 was first dropped as a subcase, then restored after the papers showed that the known counterexamples have no interior lattice point. Its folder was made before its last checks (a web search, and the two places in arXiv:2610.17988 and arXiv:2311.17273 that mention interior or fixed lattice points, neither of which bears on it). No run has started.

- **Issues and pull requests.** GitHub's issue and pull-request search ran over the seven repositories together (the-omega-institute/trureturing, 1337isnot1337/solved-conjectures, mxym/math, Javiops/conjeturas-resultados, kolinhuang0427/open-math-results, s66lem/conjectures, lefttosolve2/open-math-agents), at about 25 queries a minute. That made 96 queries, all of which returned without error:
  - every source id, with and without each version suffix;
  - the related ids 2204.11288, 2402.14661, 2408.03792, 2601.07057, 2610.17988, 2205.05900, 2311.17273, 1911.11159, 2412.06524 and 2610.41529;
  - "190646" and "mo-190646";
  - keyword queries for every candidate.
  
  The query form was checked first on known hits:
  - "2611.22824v1" returns trureturing #31996. The unversioned "2611.22824" returns nothing, which is why both forms were searched.
  - The keywords "Gan Tan Huang Conjecture 1.7" return #31996 and #32010.
  - "2307.10852" returns open-math-agents #110931.
- **File trees.** The full trees of s66lem/conjectures, Javiops/conjeturas-resultados, 1337isnot1337/solved-conjectures, mxym/math and kolinhuang0427/open-math-results were searched by name. This found the two s66lem folders above, which the issue search had missed.
- **DataCite.** Zenodo only (`client-id=cern.zenodo`, 15 results by relevance), then all clients (20 results). The arXiv records were read separately, newest first. The Zenodo search was checked first on a known hit: the near-Hadamard query returns 10.5281/zenodo.24265532. This search found the three Levinstein-related drops above.
- **lefttosolve.**
  - `mo-190646` is listed as open, and nobody has taken it. Its formal statement (pull request #122846) is Makhlin's monomial version.
  - The pages for 2611.12751, 2611.08071 and 2610.41155 concern other statements.
  - The pages for 2207.09257, 2611.28727, 2601.21496, 2610.09312, 2611.22824, 1003.5875, 2601.07057, 2609.09183, 2311.17273 and 2610.41529 return 404.
- **Papers.** The abstracts or full texts of arXiv:2204.11288, 2402.14661, 2601.07057, 2608.09149, 2609.03799, 2609.09183, 2205.05900, 2311.17273, 2412.06524, 1911.11159, 2610.41529, 2610.17988 and 1307.5900 were read where they bear on a candidate. Ziegler's Zenodo record 10.5281/zenodo.23202548 was read too.
- **Web search.** Searches on Makhlin's question, weak k-booleanness, Benedetti–Menara's questions, Chen's conjectures, the quandle augmentation conjecture and Stapledon's Corollary 7.10 found no settlement. Searches on Conjecture 12.3 and on Conjecture 12.4 with an interior fixed point found nothing beyond the papers listed.

Hits that do not settle the kept targets:
- f001: lefttosolve lists `mo-190646` as open.
- f003: trureturing #16112 is an open registration of the unrestricted Conjecture 6.2.
- f008: trureturing #34246 (open) probed seed independence in A₄ to A₆ up to degree 4.
- f009: Clarke, arXiv:2610.17988v1, Section 3: "as far as we are aware, no proof or counterexample is known".

## Flags for the reviewer

- **f007 is held.** Two separate GPT-6.2 Astra answers each claim, by hand calculation and on a different monomial, a unimodality failure in the same A₇ seed as our witness. Neither was computed here, since no code ran on this machine, and the two do not confirm each other.
  - The answer on 2601.21496 claims that p₂₉ · p₃₇¹⁹ has the slice [a⁻⁴ b¹³ c⁻¹⁴ d⁻¹⁹ e¹⁷ f⁰] = 27132·(270 z⁻¹⁵ + 244 z⁻¹⁴ + 247 z⁻¹³).
  - The answer on 2610.09312 claims that p₂₉ · p₃₇²⁰ has the slice [a⁻⁴ b¹³ c⁻¹⁴ d⁻²⁰ e¹⁷ f⁰] = 123450600 z⁻¹⁵ + 112869120 z⁻¹⁴ + 120931200 z⁻¹³.
  
  If either holds, the unimodality half is refuted by a small change to our own witness, and f007 should be dropped in favour of an addendum to the Chen result. A sandbox check of the two slices should come first.
- **Readings fixed by hand.**
  - f007: Definition 3.2 as printed fixes one mode per coordinate for all rows at once. The target uses the slice-by-slice reading of the proof of Lemma 3.3.
  - f001: "positive coefficients" is read as nonnegative coefficients of every x^α t^k.
  - f011: a negative multiplicity does not count; the multiplicity must be exactly 0.
- **The f001 and f002 probes each name a counterexample, and neither applies.** The probes are not shown the statement, only the label. f001's probe gives λ = (2,1) and f002's gives λ = (2,2), and both break the gap condition λᵢ ≥ λᵢ₊₁ + 2. f001's probe says itself that it does not know the revision-4 statement. The probe prompt also reads "arXiv:MathOverflow question 190646 (not on arXiv)", because `drive.py prep` always writes "arXiv:".
- **Earlier searches.** Our arXiv sweep searched Question 9.4 (sweep #129, none found: complete for n ≤ 9, partial for n = 10). It ran Question 9.3 as sweep #128, which is where the d = 3 witness came from.
- **Hard searches.**
  - f005 and f006 need normal complexes beyond the Hirsch bound in a class where none is known.
  - f008 needs a failure in a rank where our exploratory search found none (two-variable monomials up to degree 12 in A₄ and 10 in A₅).
- **f009** overlaps candidate c0182 (the citing paper 2610.17988, "Section 3, Warning; [23, Corollary 7.10]"). That candidate was never selected, because its triage rated the check as expensive. Here the check is the same fixed-point count our Stapledon gate already does. A counterexample needs |G| ≥ 3, since Clarke proves the order-two case.
- **f002.** GPT-6.2 Astra sketched an argument that Stanley's claim holds whenever every gap is at least n − 2, which would cover n = 4 and leave n = 5 with at least one gap of 2 as the only open case. It was not checked. If it holds, f002 is in effect the n = 5 case.
- **f010.** GPT-6.2 Astra sketched a lattice-index argument that the formula of Conjecture 12.3 is always an integer. It was not checked, but it lowers the promise of f010.
- **Scripts with `c????` slug patterns.** Several of this folder's scripts select targets by that pattern, so they skip the f targets unless a follow-up rule says otherwise:
  - `retrieve.py` (phase 2, `c????-r1`);
  - `nearmiss.py` (`c????-*`);
  - `originals.py` and `fidelity.py` (`c\d{4}`).
  
  `status.py` and `drive.py schedule` take any folder name.
