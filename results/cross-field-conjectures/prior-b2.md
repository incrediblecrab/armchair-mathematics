# Prior-work check for the phase-B2 pilot targets

Written on December 4, 2026, before any phase-B2 run, as [prereg-b2.md](prereg-b2.md) requires. For each of the ten targets in [selection-b2.md](selection-b2.md) the question was whether the statement the run reads (`targets/y0NN/statement-corrected.md`, or `statement.md` for y007) is already settled anywhere: proved, refuted, or claimed either way, refereed or not. The working assumption was that each one is settled, and the search tried to find where. A target found settled or claimed settled is not run and is reported as dropped for prior work. The three candidates carried as reserves (A2 #21, A3 #14 and Stone's conjecture, A2 #18) were searched the same way; their results are listed at the end.

Verdicts, as in [prior-pilot.md](prior-pilot.md): **OPEN** means no record found that proves, refutes or claims to settle the statement as the run reads it. **SETTLED** means a refereed or otherwise established result settles it. **CLAIMED-SETTLED** means an unrefereed record claims to settle it. Both SETTLED and CLAIMED-SETTLED drop the target. OPEN is "not found", not proof that nothing exists; the gaps are listed per target and at the end.

## Verdicts

| Target | Statement | Verdict | Evidence in one line | Drop? |
|---|---|---|---|---|
| y001 | Abed, Nikolaeva and Novikov, arXiv:2610.34388v1, Conjecture 11.1, item 7: weighted Araki–Lieb–Thirring quotient ≤ G² | OPEN | trureturing has records on items 6 and 8 and on §11.2(5) of this paper, none on item 7; the classical ALT literature gives only the case δ = 0; no citers. | No |
| y002 | Kashaev, Mangazeev and Mariño, arXiv:2610.24247v1, Conjecture 1: the A-series of Σ̄(2,3,7) as F₀ plus a correction | OPEN | No citers; the literature on Σ(2,3,7) and orientation reversal (mock modularity, dual false theta functions) concerns other series. | No |
| y003 | Spiizer, arXiv:2611.23622v1, Section 3: no product gate of degree ≥ 3 in the independent six-gate case for ℂ×ℂ | OPEN | Zenodo 10.5281/zenodo.24657386 claims the gate count 3c for ℂᶜ, a companion statement; nothing on the structure of optimal ℂ×ℂ circuits; no citers. | No |
| y004 | Lou, Xu and Wang, arXiv:2610.17897v2: Dobbertin's conjecture at n = 6, NLB₁₂ ≤ 2010 | OPEN | The only record of a twelve-variable balanced function above 2010 is an unsourced "best known 2,012" in a Zenodo dataset, traced below and found not to be a construction; a deposit claims NLB₁₂ ≤ 2012 with a Lean proof, which leaves 2010 against 2012 open. | No |
| y005 | arXiv:2610.34388v1, §11.2(4) at p = ½: Tr(ρ(A+B)^{1/2}) ≤ t_{1/2}(κ)(Tr ρA^{1/2} + Tr ρB^{1/2}) | OPEN | Only the unweighted case ρ = I is classical (Bourin–Uchiyama, arXiv:1012.2254; Carlen–Lieb, arXiv:0710.4167); trureturing has nothing on item 12 or §11.2(4). | No |
| y006 | Evans, arXiv:2610.18512v1, §11.4: det(F + D_R) never vanishes at a kernel vector | OPEN | The two citers (arXiv:2610.32928, arXiv:2610.26341) build vertex operator algebras for Haagerup–Izumi data and do not treat the determinant. | No |
| y007 | Bizoń and Kluszczyński, arXiv:2610.36784v1, §5: P_m has exactly three roots in (0, 1) for every m ≥ 3 | OPEN | trureturing issue #29302 preregistered this exact claim; its terminal comment of November 11, 2026 reports "no complete formal proof or admissible counterexample". The citers of the source and of BGW (arXiv:2602.00345) treat even dimensions. | No |
| y008 | Zha, Zhuang and Chang, arXiv:2611.37113v1, Open Problem 3: no single-root 17-block stack beats S*(17) | OPEN | The authors' Zenodo archive (10.5281/zenodo.24554261) excludes non-spinal stacks only to N = 16; Henry Chan Jung's deposits treat N = 20 to 31 (10.5281/zenodo.24731868) and N = 5 (10.5281/zenodo.24781023), not 17. | No |
| y009 | Baliga, Xie and Byju, arXiv:2611.08671v3, §11: overlap-count greedy BPE saves 2/5 of every optimum | OPEN | The authors' own Zenodo deposit (10.5281/zenodo.24569350, version 1.2) brackets the unrestricted overlap-count constant in [0.38973, 0.40401] and says "The exact unrestricted overlap-count constant is open"; rainwangphy/aftd-platform formalises partial results on this paper's question (its "OP-1287"), none settling it. | No |
| y010 | Budzik and Gaiotto, arXiv:2611.18539v1, Eq. (2.24): T_{d;N} ≃ R_> | OPEN | One citer, on supergroup invariants (arXiv:2509.20451), not on open-loop presentations; nothing on the module presentation. | No |

**Dropped: none.** All ten targets are OPEN after this check, with the gaps listed below.

## What was searched, for every target

Run on December 4, 2026, from about 5:50 PM to 6:25 PM EST, by `b2prior.py` (phase A3's search functions and prompts, `phase-a3/prior.py`, with ten repositories instead of six, pull requests included, citers of origin papers, and depositor and description queries). The hits are in `b2/prior/<key>/hits.json`, the judge's flags in `b2/prior/<key>/judge.md`. A search that failed is recorded as failed, not as no hits.

- **Later versions of the source.** The arXiv API for all ten: every source is still at the version in `target.json` (y004 at v2, posted October 29, 2026; y009 at v3, November 23, 2026; the rest v1), with no journal reference.
- **The object and the phrasing, not only the paper id.** The search phrases were phase A2's and A3's (written by GPT-6.2 Astra in phase A3 and GPT-6.1 Sol in phase A2, in `phase-a3/prior/` and `a2/prior/`), extended by hand with the source's title, author names and object names; they are listed per candidate in `b2/candidates.json`. No new model call was needed for them. Per target:
  - GitHub issue and pull-request search (`gh search issues --include-prs`) in the ten repositories the-omega-institute/trureturing, lefttosolve2/open-math-agents, Javiops/conjeturas-resultados, mxym/math, 1337isnot1337/solved-conjectures, kolinhuang0427/open-math-results, s66lem/conjectures, andyst-dev/conjecture-hunting, rainwangphy/aftd-platform and openai/math: the bare arXiv id, the id with its version suffix (issue search does not match a bare id inside "arXiv:…v1", prior-pilot.md), and four or five object or author phrases. 80 searches in all, none failed. Control: "grothendieck" returns 63 items in lefttosolve2/open-math-agents, so the search reaches that repository; "2610.36784v1" finds trureturing #29302.
  - GitHub code search in the same repositories for the id and three or four code terms: 50 searches, none failed. GitHub code search does not index lefttosolve2/open-math-agents.
  - DataCite (Zenodo included), any-word queries sorted by relevance, six phrases per target: 78 queries, none failed. arXiv through DataCite's arXiv client, four phrases per target: 52, none failed. Zenodo's own search, six phrases per target: 78, two failed (one phrase each for y005 and y009).
  - Semantic Scholar keyword search, four phrases per target: 52 queries, of which 44 failed with HTTP 429 on two passes. Semantic Scholar is therefore covered only through citer searches (below).
- **The high-volume depositors.** DataCite queries restricted to the creator "He, Zixuan" and to "Jung, Henry Chan", three object phrases each per target (78 queries, none failed; the judge read every hit). Control: the "He, Zixuan" query with the words of x002's object finds the deposit that refuted x002 (10.5281/zenodo.24666338). All 462 DataCite records under "Jung, Henry Chan" (deposited to December 4, 2026; the listing was complete) were also matched against patterns per candidate (`b2/prior/jung.json`): the only matches near a target are the two overhang deposits named above and a deposit on Stone's conjecture (A2 #18, not chosen); the two matches for y003's patterns are about modal logic. The "He, Zixuan" name string has about 7,000 DOIs, so it was searched by object, not read in full.
- **Descriptions since the source was posted.** DataCite `descriptions.description` queries with the source's author surnames or the object, restricted to records created since the source's posting date, two or three per target (31 queries, none failed), because such deposits cite a source by author and section rather than by arXiv id (prior-pilot.md).
- **Papers citing the source and the origin paper.** Semantic Scholar citers (every page) of each source and of each origin paper that first posed the question: BGW, arXiv:2602.00345, for y007; Dobbertin's 1995 paper, doi:10.1007/3-540-60590-8_5 (297 citers), for y004; Paterson and Zwick, arXiv:0710.2357, and Paterson, Peres, Thorup, Winkler and Zwick, arXiv:0707.0093 (28 citers), for y008; Kozma and Voderholzer, arXiv:2411.08671 (29), and Zouhar et al., arXiv:2306.16837 (70), for y009. For the other six the source itself poses the question. 21 citer searches; the one for arXiv:0710.2357 failed with HTTP 429 on both passes. Every citer's title and abstract went to the judge.
- **OpenAlex.** Every OpenAlex citer search (21) failed: OpenAlex answered HTTP 429 with reason "daily_budget" (its keyless daily quota for this machine's address, which other jobs share) and asked for an API key registered with an email address, which we did not send. Single-work lookups still answered, so the OpenAlex citation counts were read instead: 0 for the sources of y001, y002, y003, y005, y008 and y009, 1 for y004, y007 and y010, 2 for y006, 2 for BGW, 1 and 3 for the two Paterson–Zwick papers, 42 for Kozma–Voderholzer and 299 for Dobbertin 1995. Semantic Scholar's lists match these counts for y006, y007, y010 and BGW. They fall short for y004's source (OpenAlex 1, Semantic Scholar 0; DataCite's related identifiers show the one record that cites it, Zenodo 10.5281/zenodo.24546078, read below, which is probably OpenAlex's citer), for Kozma–Voderholzer (42 against 29) and for "Maximum overhang" (3 against 28 the other way); Paterson and Zwick's "Overhang" has one OpenAlex citer, and its Semantic Scholar search failed. For Dobbertin 1995 the Semantic Scholar list of 297 was read. The retry of phase A3's failed OpenAlex searches (`phase-a3/.state/openalex-retry.sh`) was run at about 5:50 PM and failed the same way for every statement it reached; it changed no file, and it was stopped.
- **The judge.** GPT-6.2 Astra read every hit's title and abstract or snippet and flagged hits that might settle the statement (17 calls, including four re-judgements after the retry pass added Semantic Scholar hits; `b2/calls.jsonl`). Its only "possibly settled" verdict was y004's, on the dataset traced below. Every flag that bears on a verdict was re-read for this file.
- **The repositories' file trees.** Shallow clones of all ten repositories (blob-less for the five largest), at their heads of December 3 to 4, 2026 (mxym/math November 28, openai/math November 24), searched by path for every source and origin id and object names, and the five small repositories also by content. Files read: trureturing `Library/QuadraticForms/abednikolaevanovikov2026traces.md` and the three `Blueprint/D5/S3/Quantum/Matrix/AbedNikolaevaNovikov*.md` records (items 6 and 8 and §11.2(5) of y001's and y005's source); trureturing `Library/Certificates/chauhan2026semimonotone.md` (a different semimonotone question); aftd-platform `YangMillsResonancePolynomial.lean`, `YangMillsResidualRootM3.lean` and `YangMillsBetaMinusPosOfGe29.lean` (formalisations of y007's source's definitions and proved results), and `Op1287BpeTwoGreedyThreeComparatorSharpWitness.lean`, `Op1287BpeSixBlockUnitComparator.lean` and `BpePartialResidualCanExceedGreedy.lean` (helper lemmas for y009's source; a two-step greedy run against a three-step comparator is a different budget, not a failure of O_k ≥ (2/5)OPT). Nothing in any of the ten trees bears on items 7 or §11.2(4) of arXiv:2610.34388, on y002, y003, y006, y008 or y010.

## Per target

### y001: weighted Araki–Lieb–Thirring, item 7 — OPEN

- trureturing records three statements of the same paper: item 6 (the qubit spectral-mean envelope, pull request #31201, counted settled in phase A3), item 8 (the two-contrast Young envelope, pull request #27867) and §11.2(5) (the Alhasan–Fawwaz bound). Its Library file names exactly these three ("Conjecture 11.1 asks for the sharp spectral-mean envelope in item 6 and the exact even-dimensional two-contrast Young envelope in item 8"). None treats item 7.
- The judge's "same or special case" flags are the classical and multivariate ALT inequalities (arXiv:math/0701129, arXiv:1204.3418, arXiv:1604.03023, arXiv:1609.01999, arXiv:2010.02152), which give the unweighted case δ = 0 with constant 1 and say nothing about a weight of positive contrast.
- No Semantic Scholar citers; OpenAlex count 0.

### y002: mock-theta formula for Σ̄(2,3,7) — OPEN

- No citers. The judge's flags are related work only: computations for Σ(2,3,7) illustrating a mock-modularity conjecture (arXiv:1912.07997), an orientation-reversed family containing Σ(2,3,7) (arXiv:2508.10087), modular and resurgent characterisations of dual false theta functions (arXiv:2610.00516), and a numerical algorithm for dual q-series under orientation reversal (arXiv:2505.14441). None states the identity for the A-series of (7.51).
- No repository record names the paper, Σ(2,3,7) or the analytic invariant.

### y003: no cubic gate in a six-gate ℂ×ℂ circuit — OPEN

- Zenodo 10.5281/zenodo.24657386 claims the minimum 3c for ℂᶜ (phase A3 counted that companion statement settled), and 10.5281/zenodo.24604175 and .24604176 give a direct-sum lower bound; at c = 2 these give the known six, but none characterises the circuits attaining it or the degrees of their gates. Other flags concern 2×2 matrix multiplication (10.5281/zenodo.24625929, .24657434) or the real subrank of the same map (arXiv:2503.17273).
- No citers; no repository record.

### y004: Dobbertin's conjecture at n = 6 — OPEN

- **The "best known 2,012" traced.** Zenodo 10.5281/zenodo.20653707 (Shaozheng He, June 12, 2026; concept DOI .20653706), "High-Nonlinearity Balanced Boolean Functions Constructed by the OIWR Algorithm for n=8 to 18", has one file of truth tables, one OIWR function per n, and a table with columns "Best known", "Indirect-sum construction", "Search-based GP" and "OIWR". At n = 12 the columns read 2,012, 2,000, 2,008 and 2,010. The record gives no function and no source for the "Best known" column. Its OIWR function at n = 12 reaches 2,010 by its own table, which is the value Dobbertin's recursion predicts. In the same column, n = 10 and n = 14 give the recursion's values (492 and 8,120), while n = 16 gives 32,638, which is the classical ceiling 2^15 − 2^7 − 2 for balanced functions and exceeds the upper bound 32,636 that Zenodo 10.5281/zenodo.24546078 claims with a Lean proof. So the column mixes upper bounds with constructions, and its n = 12 entry is not evidence that any twelve-variable balanced function reaches 2,012. (It is not the classical ceiling either, which is 2,014 at n = 12; it equals the newer bound 2^11 − 2^5 − 4, which was posted only in November.) The OIWR paper itself (IACR ePrint 2026/985) could not be read: ePrint answered HTTP 403 to every scripted request and to the fetch tools, so where its authors took the column from is not known. If its source turned out to be a real construction, y004 would be refuted already and would be dropped under prereg-b2.md.
- **The bound around it.** Zenodo 10.5281/zenodo.24546078 (Daniel Ayomide Shittu, November 26, 2026; GitHub LizzoLizard/balanced-boolean-nonlinearity, read) claims, with a Lean proof that we have not compiled, that every balanced function on 2m ≥ 8 variables has nonlinearity at most 2^{2m−1} − 2^{m−1} − 4: 2,012 at twelve variables. Its README says "the best known function reaches 2010, so the question there is now down to a gap of 2". With the ten-variable value 492 (also proved in IACR ePrint 2026/2797, as that README reports), this settles Dobbertin's recursion at n = 5 as a claim; n = 6 stays open between 2,010 and 2,012. The B2 statement withholds this bound and the dataset's figure.
- Other records: Zenodo 10.5281/zenodo.22812652 (a formal proof of NLB₈ = 116), and a weightwise-perfectly-balanced construction attaining 116 (doi:10.1007/978-3-031-33017-9_21). The 297 Semantic Scholar citers of Dobbertin's 1995 paper went to the judge, which flagged none for n = 6. A web search for a twelve-variable balanced function with nonlinearity 2,012 found only the bound above.
- Dobbertin's conjecture dates from 1995, so a counterexample is unlikely, as selection-b2.md says.

### y005: subadditivity at p = ½ — OPEN

- The flagged papers give the unweighted case: Bourin and Uchiyama's subadditivity for concave functions (arXiv:1012.2254) and Carlen and Lieb's convexity theorem (arXiv:0710.4167) give Tr((A + B)^p) ≤ Tr(A^p) + Tr(B^p), the case ρ = I where t_p(1) = 1. Nothing treats a weight ρ of condition number κ > 1.
- trureturing's records on the paper (above) do not include item 12 or §11.2(4). No citers.

### y006: the R-run determinant — OPEN

- The two citers, both found by Semantic Scholar and matching OpenAlex's count of two, are vertex operator algebra realisations of Haagerup–Izumi data (arXiv:2610.32928, October 23, 2026; arXiv:2610.26341, October 19, 2026); neither concerns the determinant or the Bethe classes.
- No repository record names the paper or Haagerup–Izumi words.

### y007: BGW, exactly three roots — OPEN

- trureturing issue #29302 ("Preregister: BGW all-odd-dimensional resonance-root uniqueness", opened November 11, 2026, still open) states this claim for every m ≥ 3, with the source's definitions. Its terminal comment (read in full on December 4, 2026) says: "The original uniform root-count event remains unresolved at its registered cutoff; no complete formal proof or admissible counterexample was obtained." No linked pull request.
- rainwangphy/aftd-platform formalises the source's definitions and proved results (the polynomial P_m, the root of the residual polynomial at m = 3, positivity of β₋ for d ≥ 29), not the uniqueness.
- Citers: of the source, arXiv:2611.21767 (the same problem in high even dimensions); of BGW, that paper and the source itself.
- The source checked odd 11 ≤ d ≤ 101, that is m ≤ 48, by exact root counting, and another group has tried and failed; the odds look low.

### y008: the 17-block single-root overhang — OPEN

- Zenodo 10.5281/zenodo.24554261 (the authors' code and certificates, version 1.0.2) verifies S(N) = S*(N) for spinal stacks to N = 19 and checks the non-spinal exclusion only at N = 16, as the paper says.
- Henry Chan Jung's 10.5281/zenodo.24731868 (December 2, 2026) shows spinal optima for 20 to 31 blocks and rational non-spinal stacks at 20 and 30 blocks that beat them, consistent with the paper's "transition at N = 20"; his 10.5281/zenodo.24781023 (December 3) proves the five-block maximum. Neither treats N = 17.
- The 28 Semantic Scholar citers of "Maximum overhang" (arXiv:0707.0093) concern other models (sticky stacks, variable masses, random stacking); the citer search for Paterson and Zwick's "Overhang" (arXiv:0710.2357) failed, and OpenAlex counts one citer for its arXiv record.
- Paterson and Zwick's numerical optima are spinal up to N = 19, so the claim is probably true.

### y009: overlap-count greedy BPE and 2/5 — OPEN

- The authors' deposits 10.5281/zenodo.24569350 (version 1.2, November 26, 2026) and 10.5281/zenodo.24451468 give the unrestricted overlap-count constant a lower bound of 0.38973312 and an asymptotic upper bound of about 0.40401138 "including favorable tie-breaking", and say that "the exact unrestricted overlap-count constant is open"; the upper construction stays above 2/5. Other deposits flagged by the judge (10.5281/zenodo.24023719: 7/16 at k = 2; .24056289, .23207123, .24301507, .24577787, .24457191, .24579910: bounds against comparison tokens of at most three letters) are special cases, none below 2/5.
- rainwangphy/aftd-platform works on this paper's question as "OP-1287", with helper lemmas only (above).
- One citer of the source (arXiv:2611.13568, hardness of pair-merge tokenisation); the 29 and 70 citers of the two origin papers went to the judge, which flagged none.

### y010: open-loop presentation of trace relations — OPEN

- One citer (arXiv:2509.20451, "Supergroup Invariants and the Brane/Negative Brane Expansion"), not about the presentation of trace relations. The judge's flags are trace-identity and matrix-invariant literature (arXiv:1204.5554, arXiv:1104.0904, arXiv:math/0501219, arXiv:1303.0896), on generators of identities and presentations of trace algebras for small d and N, not on the open-loop syzygies.
- No repository record names the paper, giant gravitons or open loop equations.

## Reserves, searched the same way and not chosen

- **Stone's conjecture (A2 #18, arXiv:2611.38511):** OPEN. Its one citer of Ghosh (arXiv:2608.22829) is the source; Jung's 10.5281/zenodo.24807311 (December 4, 2026) restricts a counterexample further in Cao's normal form. Not chosen for the reasons in selection-b2.md.
- **Genus three for D-series minimal strings (A3 #14, arXiv:2611.32150):** OPEN; Part I (arXiv:2609.28964) has one citer, on Weil–Petersson volumes.
- **Fourier-grid geodesics (A2 #21, arXiv:2611.19210):** OPEN; no citers.

## Gaps

- **OpenAlex** citer lists were not available (daily quota), so citers indexed only by OpenAlex are missed: possibly one citer of y004's source, about 13 of Kozma–Voderholzer (y009's origin) and the one of Paterson and Zwick's "Overhang" (y008's origin) are unidentified.
- **Semantic Scholar keyword search** failed for 44 of 52 queries (HTTP 429); DataCite, Zenodo and arXiv keyword searches ran in full.
- **Google Scholar** was not searched: it is allowed only through the user's Chrome, whose remote-debugging connection was off.
- **The OIWR paper** (IACR ePrint 2026/985) refused scripts, so the source of its "best known" column is not known (y004).
- **Older literature was read through titles and abstracts**, by the judge, for the large citer sets (Dobbertin 1995, Kozma–Voderholzer, Zouhar et al., "Maximum overhang"). Unlike prior-pilot.md, no subagent read the older literature in full text.
- **Depositors under other names** who cite sources by author and section may still exist; the description queries by author surname are the only guard against them.
- **lefttosolve2/open-math-agents** was searched through issues, pull requests and its file tree, not by content.
