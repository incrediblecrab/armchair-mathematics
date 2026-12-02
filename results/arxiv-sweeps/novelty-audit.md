# Novelty re-audit of eleven result folders and c0413

State on December 2, 2026. Our earlier novelty checks missed two of three known results: the three-deletion entropy note in mxym/math (pull request #158) and arXiv:2610.39461. So this audit assumed every result was already known until a search showed otherwise.

Our eleven folders were first committed on December 2, 2026 (commits 56797b5d and 91916de1, branch `december-sweeps`). Every record cited below as KNOWN was posted before that.

## Verdicts

| Folder | Source | Verdict |
|---|---|---|
| chen-infinite-q-log-convexity | arXiv:0806.3392v2, Conjectures 1.4 and 1.8 | KNOWN (PrincipiaMathOrg/math-solutions, write-up dated September 18, 2026; Lean October 26, 2026) |
| gan-tan-huang-path-threshold | arXiv:2611.22824v1, Conjecture 1.7 | PARTIALLY KNOWN (refuted in trureturing pull request #32010, November 20, 2026; our split by k is not found there) |
| hlavinka-weak-boolean-patterns | arXiv:2611.12751v1, Conjecture 5.5 | NEW |
| latin-tableaux-monotonicity | arXiv:2610.29291v1, Conjecture 6.1 | KNOWN (kolinhuang0427/open-math-results, November 27, 2026, including our exact pair) |
| q-binomial-double-quotient | arXiv:2610.19249v1, Problem 7.2 | KNOWN (trureturing #21322 and pull request #22568, October 25–27, 2026, with the same quadruple) |
| normal-complexes-hirsch-fd1 | arXiv:2611.08071v1, Question 9.3 | NEW |
| ball-growth-concavity | arXiv:2610.16834v1, Question 6.9 | KNOWN (trureturing #28822, November 10, 2026; a refutation complete on paper with a different group) |
| pattern-count-cutoff | arXiv:2610.29846v1, §7 item 8 | KNOWN (1337isnot1337/solved-conjectures #374, November 24–26, 2026; the same counts 19188 and 17424) |
| monochromatic-sublattice-f11 | arXiv:2610.02833v1, Question 9.3 (Erdős #1183) | KNOWN (trureturing pull request #14703, October 9, 2026; f(11) ≥ 7 and more) |
| learner-mistake-mean | arXiv:2611.28727v1, §11.1 problem (4) | NEW |
| garsia-haiman-distributive-lattice | arXiv:2611.02749v1, Conjecture 1.2 | KNOWN (Javiops/conjeturas-resultados, November 30, 2026; N = 6 with a different triple) |
| c0413 (cited-open-conjectures) | arXiv:2207.09257, Conjecture 6.2, cited in 2610.20306v1 | NEW |

That leaves four NEW, one PARTIALLY KNOWN and seven KNOWN. "NEW" means only that nothing was found by the searches below, several of which were incomplete (see the last section).

## What was searched

For every source, the same nine places were checked, on December 2, 2026:

- **arXiv versions.** All eleven sources and both c0413 sources have only version 1, except Chen's 0806.3392, whose version 2 is from June 22, 2008. So no v2 corrects any of them.
- **Semantic Scholar citations.** Every citing paper is listed.
- **OpenAlex.** Work IDs were found for six sources, but the citation filter could not be run; see the last section.
- **GitHub code and issue/PR search.** Each arXiv id was searched, plus distinctive numbers from our witnesses and author or topic keywords.
- **AI-result repositories, read directly.** Full file trees were listed where possible and grepped for the ids and topics:
  - mxym/math;
  - Javiops/conjeturas-resultados, including all of `results/` and `lean/Conjeturas/`;
  - 1337isnot1337/solved-conjectures;
  - s66lem/conjectures;
  - kolinhuang0427/open-math-results;
  - PrincipiaMathOrg/math-solutions, including every MathDB Lean header and all 247 solution write-ups.
- **Issue searches in particular repositories.** the-omega-institute/trureturing, lefttosolve2/open-math-agents and google-deepmind/formal-conjectures were searched by issue and pull request, with author names and keywords.
- **Zenodo**, through its own search API.
- **lefttosolve.com** problem pages.
- **MathOverflow**, through the Stack Exchange API.
- **A general web search** for each conjecture with "counterexample".

Javiops/conjeturas-resultados has nine results (Lean folders Arxiv26060221002 through Arxiv26110274901). Two match ours: `khoroshkin-makedonskyi-common-basis` matches garsia-haiman-distributive-lattice, and `de-loera-mcallister-ehrhart-positivity` matches cited-open-conjectures c0035. The other seven are on unrelated conjectures (Allen et al., Blachar–Pajot–Salez, Chen–Parker–Zerbib, Fouli et al., Frankl–Gryaznov–Talebanfard, Swanepoel, Zou).

## Per folder

### chen-infinite-q-log-convexity: KNOWN

- **Where.** PrincipiaMathOrg/math-solutions has `mathdb/Principia/MathDB/Problem317479.lean` (Conjecture 1.4, "the LIS polynomials are not infinitely q-log-convex") and `Problem317480.lean` (Conjecture 1.8, "matching crossing polynomials fail third-order q-log-convexity").
  - Write-ups: `site-backup/mathdb-317479/mathdb-317479-solution.tex` and `mathdb-317480`. The 317479 write-up is dated September 18, 2026.
  - The Lean files were committed on October 26, 2026 ("mathdb: Lean formalizations of 143 machine-verified MathDB open problems").
- **What it shows.** Both refutations use the same index, the fifth entry of the third iterate of 𝓗. The leading coefficient of (𝓗³P)₅ is −32 at degree 34, and that of (𝓗³M)₅ is −14224. Our folder cites other negative coefficients of the same iterates (−2761419280 at x²⁷ and −2905300995989576 at x²⁶). It is the same failure.
- **Possibly new.** Only the correction of the misprinted coefficient of M₂₀(x) (250367036 for 250367636) was not found elsewhere.
- **Other citing work.** Papers citing 0806.3392 do not refute Conjectures 1.4 or 1.8; Semantic Scholar lists 19, including 1511.08653, 1703.06382, 1807.01062, 2610.18235 and 2610.36483.
  - 1807.01062 calls the Boros–Moll analogue open, and proves 3-q-log-convexity only for other families (Bell, Eulerian and similar).
  - The code search for 2761419280, 2905300995989576 and 250367636 found nothing.

### gan-tan-huang-path-threshold: PARTIALLY KNOWN

- **What is known.** the-omega-institute/trureturing has preregistration #31996 (November 20, 2026) and pull request #32010 ("Refute Gan–Tan–Huang Conjecture 1.7 on long paths"), merged on November 20, 2026.
  - Its witness: a 6-clique with three private leaves at each vertex, so n = 24 and d = k = 8. The threshold is 298/57, exceeded by 44/57. Lean uses t = 2 of a paper family k = d = 4t, n = 16t − 8.
  - It leaves "a sharp replacement threshold and the general connected forcing number" open.
- **What was not found.** Our folder's statement that the conjecture fails for every k ≥ 4 and holds for k ≤ 3 (with K_{⌊(k−1)/2⌋,d}, e.g. K₄,₉) appears nowhere.
- Semantic Scholar lists no citations of 2611.22824, and lefttosolve returns 404.

### hlavinka-weak-boolean-patterns: NEW

Nothing found that addresses Conjecture 5.5.

- The source paper is "Functorial Homological Mirror Symmetry for Acyclic Cluster Varieties" (Hlavinka, November 9, 2026, only v1).
- GitHub code search for "weak k-boolean" finds only this repository. The searches for "Hlavinka" and "2611.12751" find only arXiv feed bots.
- No issue or pull request in trureturing, open-math-agents, mxym/math, 1337isnot1337, Javiops or formal-conjectures mentions it.
- lefttosolve.com/p/arxiv-2611.12751 (and open-math-agents pull request #148391, closed unmerged) concern the paper's self-mirror statement, not Conjecture 5.5. Agent activity there is recorded as "handed it back (too hard)".
- Semantic Scholar lists no citations, and Zenodo has no hits.
- The web search finds only the paper and Gao–Hänni (arXiv:2007.08490), whose example concerns the strong notion.

### latin-tableaux-monotonicity: KNOWN

- **Where.** kolinhuang0427/open-math-results, `targets/daugherty-2610.29291-conj6.1/`: TARGET.md (updated November 27, 2026), COUNTEREXAMPLE.md, verify.py and AUDIT.md. They were committed on November 27, 2026 (d0d5c99e, "Sync all 26 verified results and 7 Lean 4 formalizations").
- **What it shows.** The main pair is μ = (6,5,5,3,2,1) → λ = (6,5,5,3,3,1), with LT 56 → 32.
  - Its "Additional Counterexamples" list includes our exact pair: (6,6,4,3,2,1) with LT 88 → (6,6,4,3,3,1) with LT 64.
  - The main pair is the one the paper itself names right after Conjecture 6.1 (rendered page 12). The paper says its conjectures were checked for n ≤ 22, and both counterexamples step from size 22 to 23.
- **Other records.** trureturing #20269 and pull request #20329 (Conjecture 6.3) and #26377 (Conjecture 6.2) concern other conjectures of the paper.
- Semantic Scholar lists no citations, and lefttosolve returns 404.

### q-binomial-double-quotient: KNOWN

- **Where.** the-omega-institute/trureturing #21322 ("answer Mirzavaziri–Yaqubi Problem 7.2 (arXiv:2610.19249) negatively", opened October 25, 2026), settled by pull request #22568, merged on October 27, 2026.
- **What it shows.** Its family is U = [30 + 420m choose 3]_q/[7]_q divided by [10]_q. At m = 0 that is our witness (N, k, a, b) = (30, 3, 7, 10), with −1 at q¹, q¹¹, q⁵⁵ and q⁶⁵. It covers every m ≥ 0.
- **Other records.** kolinhuang0427's `mirzavaziri-2610.19249-conj1` and google-deepmind/formal-conjectures #7239 concern other conjectures.
- Semantic Scholar lists no citations, and lefttosolve returns 404.

### normal-complexes-hirsch-fd1: NEW

Nothing found that addresses Question 9.3. The other records on this paper concern other statements in it:

- trureturing #29020 and pull requests #31369 and #31457 (Question 9.1, flag completion destroying normality, November 2026);
- s66lem/conjectures `results/benedetti-menara-flag-layered` (Conjecture 7.1 for r = 2);
- lefttosolve.com/p/arxiv-2611.08071 and open-math-agents pull request #183648 (the flag-layered conjecture);
- marcosmartinsalvador/conjecture-proofs pull request #3 (Conjecture 7.1);
- a Zenodo record on flag 1-layered families.

The s66lem result makes the paper's Main Theorem E(a) unconditional at p = d − 2. That is a diameter bound weaker than Hirsch, consistent with our example.

GitHub searches for "flag deficiency" and "Benedetti Menara Question 9.3" found nothing relevant. The web search found only the paper.

### ball-growth-concavity: KNOWN (on paper)

- **Where.** the-omega-institute/trureturing #28822 ("refute Antoine Gournay Question 6.9 (arXiv:2610.16834v1), even-ball log-concavity", opened November 10, 2026; still open).
- **What it shows.** The issue body gives a "refutation outline (complete on paper; all group-metric and counting steps remain to be kernel checked)".
  - The group is G_k = (C₂)^k ∗ (C₂)^k with coordinate involutions as generators. A positive determinant certificate shows b₆² < b₄b₈ for every k ≥ 13, i.e. concavity fails at m = 3.
  - Our witness (Z/3 ∗ Z/5, failure at n = 8) is different, but the question is already answered no in public.
- No merged result or Lean proof was found.
- **Not a match.** MathOverflow 187930 (Gournay, 2014) asks the sphere version, and open-math-agents #141816 concerns that sphere version.
- Semantic Scholar lists no citations, and lefttosolve returns 404.

### pattern-count-cutoff: KNOWN

- **Where.** 1337isnot1337/solved-conjectures issue #374 ("Blitvić–Kammoun–Steingrímsson packing cutoff question", opened November 24, 2026, closed November 26, 2026), with `results/blitvic-kammoun-steingrimsson-packing-cutoff/` published on November 26, 2026 (commit 2e54a945).
- **What it shows.** For every L ≥ 2 there are two patterns of length 3L + 1 and overlap 3L − 2 with equal counts through j = L and different counts at j = L + 1. "At length 16, the sixth counts are 19188 and 17424 after five equal counts." These are exactly our numbers.
- **What remains open.** Follow-up issue #883 (November 26, 2026) records the length-dependent half of item 8, which our folder also leaves untouched.
- **Other records.**
  - trureturing #20263 and pull request #20311 (Conjecture 7.1), #21304 (item 11), #21331 (item 10), #29499;
  - open-math-agents pull requests #57590, #62990 and #140758 (Conjecture 7.1);
  - arXiv:2611.06937 (Question 6, double factorial).
  - None of these concern item 8.

### monochromatic-sublattice-f11: KNOWN

- **Where.** the-omega-institute/trureturing preregistration #14535 (October 8, 2026) and pull request #14703, merged on October 9, 2026: "Erdős #1183: f(n) ≥ (n+3)/2 for odd n ≥ 11; refute Questions 9.2 and 9.3 of arXiv:2610.02833".
- **What it shows.** It contains the same n = 11 certificate, "all 924 balanced rank patterns, 0 uncovered", so f(11) ≥ 7. Beyond our folder, it proves f(n) ≥ (n+3)/2 for every odd n ≥ 11, and notes equality at n = 9.
- **Other records.**
  - anaxia-research/D7 pull request #1 (October 14, 2026, open) holds a separate paper on random and cardinality colourings.
  - The erdosproblems.com #1183 page and forum (accessed December 2, 2026) do not mention the f(11) result.
  - google-deepmind/formal-conjectures has #1183 formalized (pull requests #7655 and #7902).

### learner-mistake-mean: NEW

Nothing found that addresses §11.1 problem (4), the average-case comparison with the natural learner.

- **Different statements.** Salem Levinstein, Zenodo record 24536080 (November 25, 2026), and s66lem/conjectures `results/daga-ramu-littlestone` prove the paper's two conjectures:
  - the odd-k union-of-intervals Littlestone dimension;
  - Conjecture 31 on the randomized Littlestone dimension.
- The code search for our exact fractions (62525381384 and 2506417370713) found nothing.
- Searches for "Daga Ramu", "Littlestone" and "natural learner interval" in trureturing, open-math-agents and 1337isnot1337 found nothing.
- Semantic Scholar lists no citations, and lefttosolve returns 404.

### garsia-haiman-distributive-lattice: KNOWN

- **Where.** Javiops/conjeturas-resultados `results/khoroshkin-makedonskyi-common-basis/`, first commit November 30, 2026, 22:54 UTC (b7c2de6c, "counterexample for N = 6 (Lean ✅)"), with Lean in `lean/Conjeturas/Arxiv26110274901/`.
- **What it shows.** At N = 6, X = GH(3,3), Y = GH(2,2,2), Z = GH(4,1,1), in the component of x-degree 1 and y-degree 2:
  - dim X ∩ (Y + Z) = 35;
  - dim (X ∩ Y) + (X ∩ Z) = 26;
  - the other orderings give 50 ≠ 41 and 40 ≠ 31.
- Our triple (5,1), (3,3), (2,2,2) in bidegree (2,1) is different, but the conjecture is refuted at the same N.
- **Related positive result.** Guo, Kang, Su and Xiong (arXiv:2611.09638, November 6, 2026, Theorem 6.2) prove distributivity for the Garsia–Haiman modules of the diagrams obtained by removing one box from a single diagram. Our triple is not of that kind.

### c0413 (Elhamdadi–Nunez–Singh Conjecture 6.2, quandle-ring idempotents): NEW

- **No record found.** No integral idempotent of augmentation 0 was found in any repository, paper or post. The only public record of the conjecture is the-omega-institute/trureturing #16112 ("Resolve ENS Conjecture 6.2 on integral quandle-ring augmentation", opened October 13, 2026), still open with no comments.
- **Citing papers do not refute it.** Semantic Scholar lists 13 papers citing 2207.09257, and none refutes Conjecture 6.2. The relevant ones from 2026 prove it for classes:
  - Ta, 2610.20306: medial quandles and a larger class;
  - 2610.08204: Alexander quandles with (1 − φ)G a finite p-group, and finite quandles of cyclic type;
  - 2609.03799, 2609.09183 and 2608.01550 concern other conjectures, mainly the semi-latin idempotent conjecture, whose counterexamples have augmentation 1.
- **AI repositories.** No conjugation-quandle or augmentation-0 result appears in Javiops/conjeturas-resultados, mxym/math, 1337isnot1337/solved-conjectures, s66lem/conjectures, kolinhuang0427/open-math-results, PrincipiaMathOrg/math-solutions or open-math-agents.
  - trureturing #31259 (Bardakov–Elhamdadi core quandle idempotents) and #31992 (Clark–Elhamdadi–Saito–Yeatman) concern other problems.
- lefttosolve returns 404 for both arXiv ids, and Zenodo has no hits. The web search found only the papers above.

## What could not be searched, or only partly

- **OpenAlex citations.** The free daily budget for the `cites:` filter was used up on this network ("Rate limit exceeded … resets at midnight UTC"). No API key is registered on this machine, and I did not register one with the user's email.
  - So OpenAlex forward citations, and Zenodo records reached through OpenAlex, were not searched.
  - The OpenAlex work IDs found are: W7223232483 (2610.29291), W7225422721 (2611.08071), W7223210855 (2610.29846), W7220430360 (2610.02833), W7225189160 (2611.02749), W4362696606 (2207.09257, 15 citations by its count), W7221912456 (2610.20306).
  - Zenodo was searched directly instead.
- **GitHub.**
  - Code search (10 per minute) and issue search hit secondary rate limits several times. Each query was retried after a pause, but GitHub's code index lags new files; it did not find PrincipiaMathOrg's 0806.3392 files, which I found only through a keyword hit.
  - The trees of the-omega-institute/trureturing (56414 paths) and lefttosolve2/open-math-agents were truncated, so those two were searched only by issue/PR search and direct file checks.
  - raw.githubusercontent.com answered 429 for several open-math-agents `statements/` and `proofs/` files: 2611.22824, 2610.29291, 2610.19249, 2611.08071, 2610.16834, 2611.02749, 2207.09257 and 2610.20306.
- **Other sites.** principia-math.com itself was not crawled, only the repository's backups. Google full-web search was not available; the web search tool was used instead.
