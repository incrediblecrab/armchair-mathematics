# Among the open cases, the single green test for S(3;2,2,k) gives the threshold only for k = 10, 11, 12 (conditional on the cited value of S(3;2,2,k))

> Answer, conditional on the cited value of S(3;2,2,k): for k ≥ 6 with k mod 11 ∉ {6,7,8,9}, the single green test x + y + (k−2)z = t gives the correct threshold exactly for k = 10, 11, 12; for k = 10, 11 it also gives exactly the extremal colorings, and for k = 12 it does not.
> - [source] S(3;2,2,k) = 9k − 4, or 9k − 5 if k ≡ 1 (mod 5): Ahmed–Boza–Revuelta, arXiv:2612.27463v1, Theorem 1.1 (computer-assisted; not formalized here).
> - [Lean] For every k ≥ 21 and every N ≤ 10k − 11 there is a coloring of [N] with red and blue sum-free and no green solution of x + y + (k−2)z = t; for k = 13, 14, 15, 16 there is such a coloring of [9k − 4] (of [139] for k = 16). Combined with the cited value: for every k ≥ 13 with k mod 11 ∉ {6,7,8,9}, the single test is not sufficient at S(3;2,2,k).
> - [computation, certified] For k = 10, 11, 12 no coloring of [S(3;2,2,k)] has red and blue sum-free and no green test solution (SAT solving with DRAT proofs checked by drat-trim and re-checked as LRAT, and independently Glucose DRUP proofs checked by a second RUP checker; the CNF encoding is argued correct below and is not in Lean). For k = 10, 11 every coloring of [S − 1] with red and blue sum-free that passes the test is valid (same certification).
> - [Lean] For k = 12 a coloring of [103] with red and blue sum-free passes the test but is not valid (5, 6 and 63 = 9·5 + 3·6 are green).

**In plain words:** Color the numbers 1 to N red, blue and green so that no red number is the sum of two red numbers, and likewise for blue. The generalized Schur number S(3;2,2,k) is the first N at which green is then forced to contain a sum of k green numbers (repetition allowed), and a recent paper computed it. The paper asked whether the single green equation x + y + (k−2)z = t, which uses only three free summands, already forces the same threshold. Among the values the paper left open, it does exactly for k = 10, 11 and 12 (the paper had already settled k = 3, 4, 5, where it does, and the k with k mod 11 ∈ {6, 7, 8, 9}, where it does not), assuming the paper's computer-assisted value of S(3;2,2,k). For k = 13 to 16 we found explicit colorings that defeat it, and for every k ≥ 21 one pattern does: read each number through multiplication by the inverse of 5 modulo about 2k, and color by which of four arcs it lands in (one green arc around 0, a blue arc on each side of it, and a red arc opposite). For k = 10, 11 and 12 a SAT solver proves that no defeating coloring exists, with certificates that this folder re-checks.

## The question

From Tanbir Ahmed, Luis Boza and M. Pastora Revuelta, *Exact values and extremal colorings for the three-color off-diagonal generalized Schur numbers S(3; 2, 2, k)*, [arXiv:2612.27463v1](https://arxiv.org/abs/2612.27463v1) (December 16, 2026), the end of Section 8, quoted from the rendered page 23:

"For k ≥ 6 with k mod 11 ∉ {6, 7, 8, 9}, determine when the single equation x + y + (k − 2)z = t in green gives the correct threshold. For those k, does it also give exactly the extremal colorings?"

The definitions, from the rendered pages 1–3:

- "The integers need not be distinct. We call a set A k-sum-free if no sum of k elements of A belongs to A." A coloring of [N] = R ⊔ B ⊔ G is *valid* if R and B are sum-free and G is k-sum-free; a color class may be empty. S(3;2,2,k) is the least N with no valid coloring of [N].
- Theorem 1.1: "For every integer k ≥ 2", S(3;2,2,k) = 9k − 4 if k ≢ 1 (mod 5), and 9k − 5 if k ≡ 1 (mod 5). With u = k − 1 and ε = 1 exactly when 5 | u, N_k = 9u + 4 − ε, which is S(3;2,2,k) − 1.
- "a partition λ = (λ1, . . . , λs) of k specifies the test λ1x1 + · · · + λsxs = t in green. Again the variables need not be distinct. A family of such partitions is *sufficient* if every coloring of [S(3; 2, 2, k)] with R and B sum-free admits a green solution to at least one of its tests. We say that the family *preserves the extremal colorings* if the colorings of [Nk] with R and B sum-free that pass all its tests are exactly the valid colorings of [Nk]. Here passing a test means that its equation has no green solution."

The single test is the partition (k − 2, 1, 1). "Gives the correct threshold" is sufficiency: a valid coloring always passes the test, because x + y + (k − 2)z is a sum of k green numbers, so the single-test threshold is never below S(3;2,2,k), and passing colorings stay passing when restricted to a shorter interval. For the same reason "exactly the extremal colorings" fails precisely when some coloring of [N_k] with R and B sum-free passes the test without being valid.

What the paper settles: its Lemma 7.2 (a coloring modulo 11) shows that the single test is not sufficient when k mod 11 ∈ {6, 7, 8, 9}, and its Theorem 1.4 shows that one test suffices for 3 ≤ k ≤ 5. The range left open begins at k = 10 and continues 10, 11, 12, 13, 14, 15, 16, 21, 22, ….

## A uniform construction for every k ≥ 21

Let L = ⌊(k − 3)/3⌋, so that L ≥ 6 and 3L + 3 ≤ k ≤ 3L + 5. Let m = 6L + 4, or m = 6L + 5 when L ≡ 1 (mod 5); in both cases 5 ∤ m. Let w be the inverse of 5 modulo m and r(n) = wn mod m. Color n ∈ [N]:

- green if r(n) ∈ [0, L] ∪ [m − L, m − 1];
- blue if r(n) ∈ [L + 1, 2L + 1] ∪ [m − 2L − 1, m − L − 1];
- red otherwise, that is r(n) ∈ [2L + 2, m − 2L − 2].

In the coordinate r, green is an arc around 0, blue the two arcs beside it and red the middle arc: a blow-up of the Schur coloring of ℤ/5, carried back by multiplication by 5⁻¹.

**Claim.** For every N ≤ 10k − 11, red and blue are sum-free and green has no solution of x + y + (k − 2)z = t. Since S(3;2,2,k) ≤ 9k − 4 ≤ 10k − 11 for k ≥ 7, the single test is not sufficient at S(3;2,2,k).

**Proof.**

- *Red and blue.* r is additive modulo m, so it is enough that the arcs are sum-free in ℤ/m. Two red residues sum to a number in [4L + 4, 2m − 4L − 4]; since m ≤ 6L + 5, this misses [2L + 2, m − 2L − 2] modulo m. Two residues from the positive blue arc sum to [2L + 2, 4L + 2], which lies above that arc and below m − 2L − 1 because m ≥ 6L + 4; the negative arc is symmetric, and a positive plus a negative blue residue lands in the green arc [−L, L].
- *Small green numbers.* 5r(n) ≡ n (mod m). Writing s(n) for the residue taken in (−m/2, m/2], n − 5s(n) is a multiple of m of absolute value at most 9 + 5L < 6L + 4 ≤ m for n ≤ 9, so n = 5s(n). Hence the only green number in [1, 9] is 5, with r(5) = 1, and every green number is at least 5.
- *z ≥ 10.* Then t = x + y + (k − 2)z ≥ 5 + 5 + 10(k − 2) = 10k − 10 > N.
- *z ≤ 9.* Then z = 5 and r(t) ≡ r(x) + r(y) + (k − 2) (mod m) with k − 2 ∈ [3L + 1, 3L + 3]. In signed residues, s(x) + s(y) + (k − 2) ∈ [L + 1, 5L + 3], which lies strictly between the green arcs [−L, L] and [m − L, m) because m − L ≥ 5L + 4. So t is not green.

The bound 10k − 11 is sharp for this coloring: on [10k − 10], 5 + 5 + (k − 2)·10 = 10k − 10 with 5, 10 and 10k − 10 all green. L ≥ 6 is where the small-green step needs k ≥ 21; at L = 5 (m = 34) the number 9 is green too. The construction does not use k mod 11; for k ≥ 21 it also covers the residues 6–9, which the paper's Lemma 7.2 already settles.

**k = 13, 14, 15, 16.** Explicit colorings of [113], [122], [131] and [139], found by a SAT solver, defeat the test (`lean/SchurSingleTest/K13.lean`–`K16.lean`). k = 17–20 are the residues 6–9 modulo 11.

**k = 12 is not preserved.** An explicit coloring of [103] = [N_12], found by a SAT solver, has red and blue sum-free and no green solution of x + y + 10z = t, but 5, 6 and 63 = 9·5 + 3·6 are green, so green is not 12-sum-free (`lean/SchurSingleTest/Extremal12.lean`).

## Lean

`lean/` is a Lake project on the repository's pin (Lean v4.36.0, Mathlib fc4f59e577fe), built from the root `lean/` project like every other folder.

- `SchurSingleTest/Defs.lean` states the paper's notions. `SingleTestSufficient k N` quantifies over all partitions of `Finset.Icc 1 N` into Finsets R, B, G (pairwise disjoint, empty classes allowed) with R and B sum-free (`∀ x ∈ R, ∀ y ∈ R, x + y ∉ R`, so x = y is included) and concludes `∃ x ∈ G, ∃ y ∈ G, ∃ z ∈ G, x + y + (k - 2) * z ∈ G`. `SingleTestPreservesExtremal k N` says that every such partition with no green solution of the test has `∑ f ∉ G` for every `f : Fin k → ℕ` with values in G. `Sval k := if k % 5 = 1 then 9 * k - 5 else 9 * k - 4` is the cited value of Theorem 1.1, taken as a definition and not proved.
- `Check.lean`: Boolean checks over bit masks of the three color classes, with soundness lemmas that transfer them to the Finset statements.
- `Uniform.lean`: `core` proves the construction above for any L ≥ 6, m ∈ {6L + 4, 6L + 5}, 5w ≡ 1 (mod m), 3L + 3 ≤ k ≤ 3L + 5 and N ≤ 10k − 11; `single_test_not_sufficient_ge21` gives `¬ SingleTestSufficient k N` for every k ≥ 21 and N ≤ 10k − 11; `single_test_fails_at_threshold` gives `¬ SingleTestSufficient k (Sval k)` for every k ≥ 21. No case analysis on k and no `decide` in this part.
- `K13.lean`–`K16.lean`: the explicit colorings, checked by `decide +kernel` (kernel evaluation, no compiled code trusted).
- `Main.lean`: `single_test_not_sufficient_from_13 (k : ℕ) (hk : 13 ≤ k) (h11 : k % 11 ≠ 6 ∧ k % 11 ≠ 7 ∧ k % 11 ≠ 8 ∧ k % 11 ≠ 9) : ¬ SingleTestSufficient k (Sval k)`.
- `Extremal12.lean`: `single_test_not_preserving_extremal_12 : ¬ SingleTestPreservesExtremal 12 103`.
- `Audit.lean` fails the build if any of these theorems depends on `sorryAx` or on an axiom other than `propext`, `Classical.choice` and `Quot.sound`.

The package's own Lake build, with the repository's other Lean, passed in `lean.yml` run 50546437682 (December 19, 2026), its audit printing the same axioms for every theorem below. Output of the audit, from a GitHub Actions run of `lean-sandbox.yml` (run 50542003309, December 19, 2026, Lean v4.36.0) on a single file that concatenates the package's modules in import order:

```
SchurSingleTest.Uniform.core depends on: [propext, Classical.choice, Quot.sound]
SchurSingleTest.Uniform.single_test_not_sufficient_ge21 depends on: [propext, Classical.choice, Quot.sound]
SchurSingleTest.Uniform.single_test_fails_at_threshold depends on: [propext, Classical.choice, Quot.sound]
SchurSingleTest.K13.single_test_not_sufficient_13 depends on: [propext, Classical.choice, Quot.sound]
SchurSingleTest.K14.single_test_not_sufficient_14 depends on: [propext, Classical.choice, Quot.sound]
SchurSingleTest.K15.single_test_not_sufficient_15 depends on: [propext, Classical.choice, Quot.sound]
SchurSingleTest.K16.single_test_not_sufficient_16 depends on: [propext, Classical.choice, Quot.sound]
SchurSingleTest.single_test_not_sufficient_from_13 depends on: [propext, Classical.choice, Quot.sound]
SchurSingleTest.single_test_not_preserving_extremal_12 depends on: [propext, Classical.choice, Quot.sound]
```

Planted defects, each a slightly false variant, all fail to compile:

| variant | run | where it fails |
|---|---|---|
| package, K13 coloring with the red number 2 recolored green | 50542008041 | `K13.green_check` (`decide` finds the check false); the audit then reports `sorryAx` |
| package, k = 12 summand 6 changed to 7 (total 64) | 50542013002 | `E12.summands_green` |
| `green_res` with k ≤ 3L + 6 (false for m = 6L + 4: x = y = 5L, z = 5) | 50537560008 | `omega` in `green_res` |
| `green_free` with N ≤ 10k − 10 (false: 5 + 5 + 10(k − 2) is green) | 50537564923 | `omega` in the z ≥ 10 step |
| the combined statement from k = 12 (false by the certificates below) | 50538860676 | only the k = 12 goal |

The last three ran on the earlier single-file versions (`schur_uniform` run 50537156635, combined `schur_from13` run 50537569010), whose proofs `Uniform.lean` and `Main.lean` keep unchanged. The explicit colorings were first compiled one file each (k = 13: run 50529887697; 14: 50530312396; 15: 50530312367; 16: 50530312311; k = 12: 50530552230); the package uses the same masks with one shared checker.

## Certificates for k = 10, 11, 12

**Encoding** (`src/encode.py`). Variables V(c, i) for i ∈ [N] and c ∈ {R, B, G}.

- *suff(k, N)*: each i gets at least one color and at most one; for c ∈ {R, B} and x ≤ y with x + y ≤ N the clause ¬c_x ∨ ¬c_y ∨ ¬c_{x+y}; for every z ≥ 1 and x ≤ y with t = x + y + (k − 2)z ≤ N the clause ¬G_x ∨ ¬G_y ∨ ¬G_z ∨ ¬G_t (repeated literals merged). Each clause excludes one forbidden monochromatic configuration, and every forbidden configuration is excluded by some clause (x ≤ y by symmetry), so the models are exactly the colorings of [N] with red and blue sum-free that pass the test. UNSAT of suff(k, S) means the test is sufficient.
- *ext(k)*: suff(k, S − 1) plus a gadget saying that some sum of k green numbers is green: reach(1, s) = G_s; reach(j, s) → ⋁_a p_{j,s,a} with p_{j,s,a} → reach(j − 1, s − a) and p_{j,s,a} → G_a; and a clause ⋁_t q_t with q_t → reach(k, t) ∧ G_t. By induction on j, reach(j, s) in a model implies that s is a sum of j green numbers, so a model is a passing coloring that is not valid; conversely, a passing non-valid coloring extends to a model by setting every auxiliary variable to its true value. UNSAT of ext(k) means every passing coloring of [S − 1] = [N_k] is valid, and since valid colorings always pass, the two sets are equal.

**Pipeline** (December 19, 2026, GitHub Actions search runs): CaDiCaL 1.5.3 through python-sat 1.9.dev17 wrote a DRAT proof; drat-trim (Marijn Heule and Nathan Wetzler, MIT licence, commit 2e3b2dc0ecf9) verified it ("s VERIFIED") and wrote LRAT; a short LRAT checker written for this folder (`src/lrat_check.py`, RUP hints only, standard-library Python) re-checked the LRAT against the same CNF. The five LRAT certificates are committed in `src/lrat/`.

| instance | variables / clauses | CNF SHA-256 | lemmas | runs |
|---|---|---|---|---|
| suff(10, 86) | 258 / 9,772 | da11b663… | 1,740 | 50535177334, 50535668795 |
| suff(11, 94) | 282 / 11,414 | 49e5a69e… | 1,587 | 50535180622, 50535668795 |
| suff(12, 104) | 312 / 13,889 | 285c9e78… | 1,918 | 50535183721, 50535668795 |
| ext(10) on [85] | 30,241 / 68,725 | 4e431b68… | 1,392 | 50535186620, 50535668795 |
| ext(11) on [93] | 39,997 / 89,658 | aa3f5b54… | 2,829 | 50535189862, 50535668795 |

Both runs of each instance produced identical CNF, DRAT and LRAT hashes; regenerating them from scratch with `src/regenerate.py` (search runs 50542599704 and 50543059003) reproduced every CNF and LRAT hash again. Every solve took under a second. Satisfiable controls behave as they should: suff(k, S − 1) for k = 10, 11, 12 (the k = 10 and 11 models are valid colorings; the k = 12 model passes the test but is not valid), ext(12) (a passing non-valid coloring of [103]) and suff(13, 113) (run 50535193379).

For k = 10 and 11 the certificates and the valid colorings of [85] and [93] in `src/data/valid_colorings.json` also pin the Schur numbers themselves: no valid coloring of [86] or [94] exists, because a valid coloring would pass the test, so S(3;2,2,10) = 86 and S(3;2,2,11) = 94 [computation, certified] without the cited theorem. For k = 12 the answer still uses the cited lower bound S(3;2,2,12) ≥ 104, and for k ≥ 13 the cited upper bound S(3;2,2,k) ≤ 9k − 4.

**Independent second chain.** An independent review wrote its own encoder (clause sets equal to these, 0 differences, for k = 10, 11, 12) and checked Glucose 4 DRUP proofs of all five instances with its own forward RUP checker; CaDiCaL 1.9.5 and MiniSat 2.2 agree on every UNSAT and SAT answer (search run 50540284692). Its gadget for ext(10) and ext(11) has the same design as the one here, so for preservation this is one encoding checked twice, not two encodings.

**A control that did not reject, recorded as it is.** In the first runs each DRAT proof was also truncated to its first half. For suff(10) drat-trim rejected the truncation; for ext(10) it reported "s VERIFIED" (run 50535186620), probably because the first half already contained a refutation (drat-trim trimmed the 14,950-line proof to 1,392 core lemmas). Whatever drat-trim verifies is a refutation, so this does not affect soundness, but the control tested nothing. It was replaced by controls that no sound checker can pass, now part of the gate: the certificate against the formula without the test clauses, which is satisfiable.

## How it was checked

`src/final_check.py` uses only the Python standard library and runs in under a minute.

- **Explicit colorings.** The masks are read from the Lean sources, so the gate checks exactly the colorings Lean checks: a partition of [N] with N = S(3;2,2,k), red and blue sum-free and no green test solution, each by brute force and again with bit sets; each coloring also satisfies every clause of suff(k, N). For k = 12 the Lean summands are green with green total 63, and the set of green 12-term sums meets green.
- **Uniform construction.** For every k = 21, …, 1000 and k = 2000, 2001, 5000, 5001 on [10k − 11], and for every k = 21, …, 1000 on [S(3;2,2,k)], with bit sets; by brute force over all ordered pairs and triples for k = 21, …, 25; the only green number in [1, 9] is 5; the parameter conditions hold for every k = 21, …, 10⁴.
- **Encodings.** Each CNF is regenerated and its SHA-256, variable and clause counts equal those printed on the runner, as do those of the five satisfiable control formulas. The suff clause sets for k = 10, 11, 12, and the first part of ext for k = 10, 11, equal a separately written enumeration of all forbidden configurations over all ordered triples. The gadget accepts the Lean k = 12 coloring with true auxiliary values and rejects the valid coloring of [85] only at its last clause.
- **Certificates.** Each LRAT decompresses to the SHA-256 printed on the runner and is accepted by `src/lrat_check.py` with the recorded number of lemmas and the empty clause.
- **Valid colorings** of [85] and [93] for k = 10 and 11: red and blue sum-free, green k-sum-free.
- **Planted controls,** all rejected: each certificate with one hint removed, against the formula without the test clauses (shown satisfiable), and cut just before its empty clause; the k = 13 coloring with the red number 2 recolored green; the construction with k = 3L + 2, just outside its window; the construction on [10k − 10]; and a clause set missing one clause.

Gate output on GitHub Actions (search run 50543059003, December 19, 2026, on the certificates regenerated from scratch in the same run, whose hashes equal the committed ones): 80 of 80 checks passed in 46 s.

## What is not claimed

- S(3;2,2,k) is not re-derived. The answer is conditional on Theorem 1.1 of the paper, whose upper bound is computer-assisted. In Lean, `Sval` is a definition.
- The k = 10, 11, 12 facts are certified computation, not Lean: the proofs are checked by drat-trim and by this folder's LRAT checker, and the correctness of the CNF encoding is argued above, not formalized.
- The cases k mod 11 ∈ {6, 7, 8, 9} belong to the paper (Lemma 7.2). The second half of the question concerns only the k where the test gives the threshold, so nothing is claimed about preservation for k ≥ 13.
- Nothing is claimed about the paper's other results, its Theorem 1.2 count of extremal colorings, or the classification of valid colorings of [S(3;2,2,k) − 2] it also asks about.

## Prior work (checked December 19, 2026)

The values S(3;2,2,k) = 9k − 4, and 9k − 5 for k ≡ 1 (mod 5), were announced by Ahmed, Boza, Revuelta and Sanz at Discrete Math Days 2022 (Theorem 1 of their extended abstract, DOI [10.22429/euc2022.016](https://doi.org/10.22429/euc2022.016)), and F. Arevalo's computational note of August 7, 2026 ([fabianarevalo.com/generalized-schur](https://fabianarevalo.com/generalized-schur)) reached them through k = 10; neither discusses a single or weighted test equation. The December 2026 paper proves the values, shows that the two tests x + jy + (k − 1 − j)z = t, j ∈ {1, 3}, preserve both the threshold and the extremal colorings, shows that among families of partitions into at most three parts every sufficient or extremal-preserving family must contain (k − 2, 1, 1), and settles the single test for 3 ≤ k ≤ 5 (Theorem 1.4) and for k mod 11 ∈ {6, 7, 8, 9} (Lemma 7.2). In the diagonal three-color problem a single weighted test is known to suffice: by the abstracts of Chang, De Loera and Wesley ([arXiv:2210.03262](https://arxiv.org/abs/2210.03262)) and Khamseh and Safareh ([arXiv:2611.01714](https://arxiv.org/abs/2611.01714)), the three-color Rado number of x + (k − 1)y = z equals S(3;k,k,k) = k³ + 2k² − 2.

A search of papers, preprints, deposits and public repositories (arXiv, DataCite, OpenAlex, GitHub code, issues, pull requests and commits, and targeted repositories of other groups that post open-problem results) found no earlier record of the single test's behaviour for any k ≥ 10 in the open range, nor of the k = 12 extremal statement. Not checked: the authors' two unpublished preprints on S(3; 2, 2, k) and S(3; 2, k₁, k₂) listed as submitted, the EAMD 2020 abstract of Boza, Revuelta and Sanz (its link is dead and no copy was found), the paper's electronic supplement (not located), Google Scholar, MathOverflow and Math StackExchange.

## Credit

Claude Opus 5.5 (Anthropic) found the colorings (by SAT search with CaDiCaL), the uniform construction and its proof, wrote the encodings and the Lean, and produced the certificates, on December 19, 2026. Separate Claude Opus 5.5 agents reviewed the work: a statement review and hand check, an adversarial review of the construction, the encoding and the certificates (which reproduced the results with its own code), and a prior-work search. None found a mathematical error; they did find a planted control that tested nothing (recorded above), docstrings with the wrong k, and third-party source embedded in run scripts, all fixed or disclosed here. No human has checked this work, and it is not peer-reviewed. The question, the definitions and the value of S(3;2,2,k) are the paper's.

## Reproduce

```
python3 src/final_check.py                      # the gate: standard library only, under a minute
sh refs/fetch.sh && python3 src/regenerate.py   # rebuild the certificates: python-sat 1.9.dev17, drat-trim, a C compiler
cd ../../lean && lake exe cache get && lake build schur_single_test/SchurSingleTest
```
