# Selection, third tranche

Targets prepared on December 3, 2026 for review, in the same way as the second tranche ([selection-2.md](selection-2.md)). No amendment in [README.md](README.md) covers this tranche yet, and nothing here is queued: [queue-3.txt](queue-3.txt) lists the round-1 replicates for the reviewer.

Pool, from `triage.json`: triage status open or unknown, `one_object` true, `famous` at most 2, `promise` exactly 4 and `decidable_check` at least 2, not already a folder in `targets/` or `dropped/`, and not in [known-before-run.md](known-before-run.md). That filter gives 39 candidates; the same count of promise-4 rows with check at least 2 is in [shortlist.md](shortlist.md). None of the 39 has a `sweep_index` or `sweep_verdict`, so the first arXiv sweep searched none of them. The exclusions by hand follow the first two selections: famous problems (10), statements about non-finite objects (4), statements needing software the sandbox lacks (2), and no duplicates of existing targets. That left 23. Before any model call, the prior-work check below found three already settled by claimed proofs, which left 20 to prepare. Every target's `statement.md` and `probe.md` was read; no probe recalled an answer. Three targets were dropped after reading, leaving 17.

| Target | Citing paper | Label | Posed by |
|---|---|---|---|
| c0091 | 2611.16649v1 | Question 4.1 ([8, Problem 5.1]) | B. Lužar and R. Soták, “Homogeneous coloring of cubic graphs” [8], Problem 5.1 |
| c0115 | 2610.18409v1 | Unnumbered conjecture, cited in §9 | D. K. Bhunia, C. Fernández-Córdoba, C. Vela and M. Villanueva [6, §3] |
| c0138 | 2610.03212v2 | Introduction (Müller–Taktikos approximation-gain conjecture, unnumbered) | Müller and Taktikos [MT26] |
| c0274 | 2611.13050v1 | Remark 1.6, equation (1); Lam [Lam25, Conjecture 8.10], in the sign-corrected normalization of Remark 3.2 | Thomas Lam [Lam25, Conjecture 8.10] |
| c0275 | 2611.13050v1 | Remark 1.6, equation (2); [EM26, Conjecture 1.7]; Corollary 7.1 | Jens Niklas Eberhardt and Carl Mautner [EM26, Conjecture 1.7] |
| c0294 | 2611.06468v1 | Conjecture 1.2 | Volkmann and Winzen [19] |
| c0330 | 2610.34990v1 | Conjecture 1.1 | X. Zhang, L. You and X. Zhao [31] |
| c0430 | 2610.06906v1 | Unnumbered conjecture cited in §6.2 before Conjecture 26 | R. Erveš and J. Žerovnik [6] (2021) |
| c0460 | 2611.03879v1 | Fajtlowicz’s conjecture (unnumbered, following Conjecture 7) | Fajtlowicz |
| c0488 | 2611.01273v1 | Conjecture 1.2 ([21, Conjecture 1.6]) | Yuxin Lin and Deepesh Singhal [21] |
| c0576 | 2610.41631v1 | Conjecture 1.2 (Numerical matroid Kawamata–Viehweg) | Ronnie Cheng, On the tangent bundle and the divisor theory of a general matroid [Che26], Conjecture 5.16 |
| c0636 | 2610.19249v1 | Conjecture 1.1 ([4, Conjecture 7.4]) | V. J. W. Guo and C. Krattenthaler, Conjecture 7.4 of [4] |
| c0638 | 2610.18235v1 | Conjecture 1.1 (Chen) | W. Y. C. Chen [10, Conjecture 1.1] |
| c0667 | 2610.02913v1 | Conjecture 1.1 | I. Jovović, T. Koledin, and Z. Stanić, “Trees with small spectral gap” (2018), reference [4] |
| c0694 | 2610.01267v1 | Fang–Xia conjecture (unnumbered here) | T. Fang and B. Xia [3] |
| c0788 | 2611.19508v2 | Conjecture (Introduction; [10, Conjecture 1]) | W. D. Gao and R. Thangadurai [10] (2004) |
| c0789 | 2611.17855v1 | Payne’s Conjecture (unnumbered) | S. E. Payne [17] (1972) |

Dropped after reading the extracted statement (folders moved to `dropped/`):

- c0363 (2610.22838v1, Open Problem 15.4): the reader quoted the survey's Open Problem 15.4, which is the spectral threshold dominance conjecture (Conjecture 15.3), not its Laplacian-energy consequence. Helmberg and Trevisan's abstract (arXiv:1604.07867v1) says that conjecture "turns out to be equivalent to Brouwer’s conjecture", which is famous, and its other citation, c0362, was excluded on that ground. The energy form itself is only described as a consequence. If it is false, Brouwer's conjecture is false too.
- c0507 (2611.30684v1, [13, Conjecture 4.4]): the citing paper only mentions Rains' conjecture and does not give the normalization (the reader says so). The original, Corteel and Williams, arXiv:1505.00843v3, Conjecture 4.4 (rendered page 13), reads: "The Koornwinder moment Kλ(ξ) is a polynomial in α, β, γ, δ, q, ξ with positive coefficients (up to a normalizing factor)". The normalizing factor is not specified there, so no single object refutes it as stated. A precise form is in Cho, Kim, Kim, Lee, Liu and Song, arXiv:2606.14241 (June 15, 2026), which is not the original and was not read.
- c0603 (2610.32798v1, simultaneous-labeling proximity): the citing paper only mentions the conjecture. The original, Garamvölgyi, Mizutani, Oki, Schwarcz and Yamaguchi, arXiv:2411.06771v1, Conjecture 1.5 (rendered page 3), asserts only that "There is a computable function d: ℕ → ℕ" bounding the distance. A bound of 2^k − 1 appears there only as a lower bound on d(k). An existence statement of this kind is not refuted by one finite object. The triage's statement, with the bound |A \ B| ≤ 2^k − 1, is stronger than the original.

## Dropped as already settled

Found by the prior-work check before any model call; no folder was made.

- c0113 (2610.27175v2, Problem 15, Momihara–Suda–Xiang): claimed proof. J. Kline, “Sharp determinant bounds for three near-Hadamard families”, Zenodo [10.5281/zenodo.24265532](https://doi.org/10.5281/zenodo.24265532), November 15, 2026, with code at github.com/jeff-kline/near-hadamard-determinant-bound (v0.1.0). The record's abstract: “They asked whether each determinant is at least 0.8 times the Ehlich-Wojtas bound … for every n >= 30 … This paper proves that it is.” It is unrefereed, and its abstract says novelty is unconfirmed. The citing paper also does not define the three classes, so the target would have had to move to the original anyway.
- c0271 (2611.13580v1, Dean's conjecture, case k = 5): claimed proof. E. Botsford, “Cycles of length divisible by five in graphs of minimum degree five — The k=5 case of Dean's conjecture”, Zenodo [10.5281/zenodo.22168173](https://doi.org/10.5281/zenodo.22168173) (first created August 30, 2026; version 1.0.1, record 22182448). The record's abstract: “We prove that every finite simple graph of minimum degree at least five contains a cycle whose length is divisible by five, settling the remaining case k=5 of Dean’s conjecture.” Part of the proof is computer-assisted, with a supplement at 10.5281/zenodo.22167084. It is unrefereed and predates the citing paper (November 2026), which still calls the case open.
- c0525 (2611.22337v2, Zaks–Perles–Wills volume conjecture): claimed proof by the citing paper's own authors. F. Liu, J. Tang, S. Tao and Z. Zhang, “Proof of the Zaks–Perles–Wills volume conjecture”, `general_zpw7.pdf` in [github.com/Jinlong-Tang/Zaks-Perles-Wills-Volume-Conjecture](https://github.com/Jinlong-Tang/Zaks-Perles-Wills-Volume-Conjecture), dated November 20, 2026. Its rendered abstract, page 1: “We prove that for d ≥ 4 and k ≥ 1, a d-dimensional lattice polytope with k interior lattice points has normalized volume at most (k+1)(s_d−1)² … Together with the known results in dimension three, this settles the conjecture for all d ≥ 3.” The citing paper settles dimension three. Unrefereed and not on arXiv.

## Excluded by hand

Famous problems:

- c0233 (2611.32763v1): Vizing's 2-factor conjecture for edge-critical graphs (1968), a long-standing named problem.
- c0277 (2611.12172v1): Jørgensen's conjecture (6-connected K₆-minor-free graphs are apex), proved for large graphs by Kawarabayashi, Norine, Thomas and Wollan and tied to Hadwiger's conjecture for K₆. Borderline.
- c0362 (2610.22838v1): Helmberg–Trevisan spectral threshold dominance, which Helmberg and Trevisan show is equivalent to Brouwer's conjecture, excluded in the first selection.
- c0406 (2611.15156v2): Oliver's p-group conjecture, the same as c0410, which the first selection excluded; it also needs p-group software.
- c0407 (2611.15156v2): the strong form of Oliver's conjecture (Green, Héthelyi and Mazza), the same as c0411, which the second selection excluded.
- c0531 (2611.20197v1): the rank-three Davenport constant, the same conjecture as c0455 and c0379, which earlier selections excluded.
- c0532 (2611.20197v1): its equal-factor case D((ℤ/nℤ)³) = 3n − 2.
- c0533 (2611.19627v1): Mow's conjecture on perfect root-of-unity sequences; its K = 2 case is the circulant Hadamard conjecture.
- c0592 (2610.38819v1): Kantor's classification conjecture for flag-transitive generalized quadrangles; it also needs automorphism-group computations (GAP).
- c0643 (2610.15102v1): Gao and Geroldinger's Davenport constant of homocyclic groups, of the same family as c0455 and c0379.

Statements about non-finite objects or parameters:

- c0581 (2610.41125v1): the Betke–Henk–Wills lattice-point bound in its general form for convex bodies, the conjecture excluded earlier as c0106 and c0702.
- c0703 (2610.39026v1): Malikiosis' form of the same bound, from the same citing paper as c0702.
- c0649 (2610.09990v1): Makai's lower bound vol(P)·vol((P−P)°) ≥ (d+1)/d!, a volume-product inequality for convex bodies stated for polytopes. Excluded with c0106 and c0702 under one rule for volume inequalities on convex bodies. Borderline: unlike the arrangements and point sets kept in the second selection (c0325, c0751), the extremal configurations here form a continuum. A rational polytope would still be checked exactly.
- c0847 (2611.30144v1): Ivanov's lower bound for k-dimensional projections of the cross-polytope, a minimum over all real subspaces. Same rule; borderline for the same reason.

Statements needing software the sandbox lacks:

- c0099 (2611.10654v1): the Capparelli–Meurman–Primc–Primc conjecture in weight-multiplicity form, which needs weight multiplicities of affine Lie algebra modules. It comes from the same paper as c0100, which the second selection excluded on the same ground.
- c0290 (2611.06852v1): Lesnevich's double-h positivity for cohomology of Hessenberg varieties of type B and C, from the same paper as c0291, which was excluded in the second selection.

## Prior work before compute

Under the fourth amendment, checked on December 3, 2026 before any model call, for the 23 candidates left after the exclusions by hand.

- **Issues and pull requests.** GitHub's issue and pull-request search covered the-omega-institute/trureturing, 1337isnot1337/solved-conjectures, mxym/math, Javiops/conjeturas-resultados, kolinhuang0427/open-math-results, s66lem/conjectures and lefttosolve2/open-math-agents, in one query per arXiv identifier (citing paper and, where on arXiv, the original). The query form was first checked on a known hit: 2307.10852 returned lefttosolve2/open-math-agents #110931. A second pass searched each candidate by keyword. Every search returned without error. File trees were not searched.
- **DataCite.** DataCite was searched by title words, author surnames and conjecture names, first across all clients with arXiv records set aside (this pass found c0113's and c0271's records). It was then searched again with the Zenodo client only (`client-id=cern.zenodo`, 15 results by relevance, total hit count recorded) for every kept candidate. The Zenodo-only search was first checked on a known hit: the near-Hadamard query returned 10.5281/zenodo.24265532 (total 2). Totals ranged from 0 (c0294, c0576, and after narrowing c0138, c0330 and c0488) to a few hundred for broad terms (c0667, c0330's first query). For those, only the 15 most relevant records were read, so a record ranked lower could have been missed. One search failed and was rerun.
- **lefttosolve problem pages.** Opened where a pull request pointed to one.

Hits that do not settle the kept targets:

- c0091: trureturing #20235 (October 22, 2026) is a preregistration of the same question, with no result.
- c0138: lefttosolve's entry for arXiv:2601.11376 formalizes the paper's own cube-root theorem (lefttosolve #104357 lists it among entries whose target is a proved theorem).
- c0275: lefttosolve's entry for arXiv:2407.06008 formalizes the worked type-A example (review #181931), not the conjecture.
- c0488: lefttosolve lists arXiv:2507.05732 as unsolved. R. San-José, arXiv:2611.08203 (November 6, 2026), proves the Beelen–Datta–Ghorpade conjecture over finite fields, a different statement. Its abstract was read, not its full text.
- c0603: R. Barritz's Zenodo records 10.5281/zenodo.23248502 and 10.5281/zenodo.23289621 (October 2026) treat the single-labeling conjecture. c0603 was later dropped after reading.
- c0636: J. Peng (Zenodo 10.5281/zenodo.24340924) and an anonymous record (Zenodo 10.5281/zenodo.24723262) are about the Gatzweiler–Krattenthaler conjectures, not Guo–Krattenthaler Conjecture 7.4.
- c0638: D. Z. Liu's note (Zenodo 10.5281/zenodo.23448071) refutes Chen's infinite q-log-convexity conjectures, not Conjecture 1.1.
- c0694: lefttosolve has Lean reductions for arXiv:2506.00360 (#117135 settles n = 4; n ≥ 5 is open).
- c0788: P. Graham (Zenodo 10.5281/zenodo.23968471, November 5, 2026) claims the case of every odd prime p ≥ 11. Composite n and even n are not covered.
- c0789: lefttosolve has Lean reductions for arXiv:2611.17855, all open beyond s ≤ 3. Y. Shmalo (Zenodo 10.5281/zenodo.24493268, November 24, 2026) constructs three mutually orthogonal array-bic squares of order 10. That is not s squares of order s, which is what an antipodal plane needs.

## Corrected statements

Four targets get a `statement-corrected.md` in the format of c0598: the extracted statement unchanged, followed by a paragraph that quotes the original from its rendered pages. In each case `<cid>-r1/statement.md` is a byte-for-byte copy of the corrected file (checked with `cmp`). The paragraphs are marked "pending the reviewer's check", not "Added by a person": they were drafted for this review, and must be read against the rendered pages before any run. Each is human input beyond the paper and the label, and is reported as such.

- c0115: the extracted sentence names two conjectures. The one about rank and kernel together is [6, Section 3]. [6] is Bhunia, Fernández-Córdoba, Vela and Villanueva, arXiv:2203.15407v1, and on rendered pages 20–21 it states that conjecture for p = 3 only: “the Z_{3^s}-linear GH codes of length 3^t with t ≤ 10 having the same values (r, k) are the ones which are equivalent by Theorem 3.1. We conjecture that this is true for any t ≥ 11.” The extracted statement applies to any prime, which is stronger. The correction restricts the target to p = 3 and t ≥ 11.
- c0274: the extracted statement displays the citing paper's Theorem 1.3, which proves the identity for real arrangements, and states the conjecture only in Remark 1.6. Lam's Section 8 (arXiv:2412.06705v4, rendered pages 30 and 32) opens “In this section we consider an affine oriented matroid (M, 0)”, so Conjecture 8.10 is posed for affine oriented matroids in general. The correction makes the target the sign-corrected identity (1) for affine oriented matroids. A counterexample must therefore be non-realizable.
- c0275: same situation. The label names [EM26, Conjecture 1.7], but on rendered page 1 of arXiv:2407.06008v1 that conjecture is for generically translated real arrangements, and the citing paper proves it (Theorem 1.4). The open statement is the original's Conjecture 1.12 (page 5), for generic affine oriented matroids. The correction quotes 1.12 and its genericity hypothesis and makes the target formula (2) for non-realizable normal crossing affine oriented matroids. The citing paper's formula (2) writes the exponent as β(M_{0,K}) μ⁺((M_0^K)^*), while EM write β(M/K) μ⁺(K); these were not reconciled, and the correction says so.
- c0138: the original's Definition 2.6 (arXiv:2601.11376v2, rendered page 13) puts the logarithm of b, the smaller of the two terms other than |d|, in the numerator: ln(q^s k) when d > 0 and ln(p^s) when d < 0. Its own proof of Theorem 2.7 uses ln(p^3), the logarithm of c, and the citing paper uses log c. The conjecture (page 16) is the paper's last sentence: “We conjecture that the approximation gain is bounded by 3/2 and the power gain by 3.” The correction asks for a gain of at least 3/2 under both readings. The original claims proofs for cube roots (Theorems 2.7 and 2.8), so a witness with s = 3 would contradict a claimed theorem.

Checked against the original's rendered page and found faithful:

- c0091: arXiv:2511.02892v1, Problem 5.1. The original does not assume connectedness and the citing paper does, but the two are equivalent: a graph has a 2-homogeneous colouring with at most four colours exactly when each component does.
- c0330: arXiv:2511.20213, Conjecture 5.2. Same range k, s ≥ 3, n ≥ a_k + s.
- c0488: arXiv:2507.05732v2, Conjecture 1.6. Same definitions, over any algebraically closed field.
- c0576: arXiv:2510.06609v4, Conjecture 5.16 (rendered page 23). The original says “big and nef divisor”, and its Definition 5.7 (page 21) defines a combinatorially nef divisor ℓ as combinatorially big and nef if deg(ℓ^{r−1}) > 0, which matches the citing paper's bigness. The citing paper's own Definition 1.1 of combinatorial nefness was not compared with the original's.
- c0636: arXiv:1301.7651v3, Conjecture 7.4. Same statement.
- c0638: arXiv:0806.3392v2, Conjecture 1.1. P_n(x) is log-concave for n ≥ 1.
- c0694: arXiv:2506.00360v3, conjecture in the abstract and Conjecture 4.1. Neither T_n nor T_n* tiles S_n for n ≥ 4; the target is the T_n* part.

Originals not on arXiv, so not compared: c0294 (Volkmann–Winzen 2006), c0430 (Erveš–Žerovnik, Symmetry 2021), c0460 (Fajtlowicz, Graffiti), c0667 (Jovović–Koledin–Stanić 2018), c0788 (Gao–Thangadurai 2004), c0789 (Payne 1972).

## Flags for the reviewer

- c0274 and c0275: both are proved for real arrangements by the citing paper (Theorems 1.3 and 1.4), so a counterexample must be a non-realizable affine oriented matroid (normal crossing for c0275). Non-realizable oriented matroids must be generated from scratch, and the search space is large even in rank 3. By the citing paper's Corollary 7.1, for normal crossing oriented matroids (1) implies (2), so a counterexample to c0275 also refutes c0274.
- c0138: the conjecture sentence does not restrict the exponent s, and the original's §2.16 says its method gives no uniform bound for higher roots, so s ≥ 4 is where a counterexample would most plausibly be. See the correction above for the two readings of the gain.
- c0330: the citing paper (arXiv:2610.34990, by two of the original's three authors with a new coauthor) proves s = 3, so the open part is s ≥ 4. Refuting the equality from above needs one saturated graph with fewer edges; refuting it from below needs an exhaustive argument.
- c0430: the citing paper's own ILP computations give exact values for every 2 ≤ t ≤ 51: 22 at t = 3, and 6t + 6 for t ≡ 3 (mod 6) with t ≥ 9. All satisfy the conjecture, and the citing paper conjectures 6t + 6. A counterexample needs t ≥ 57, a graph on at least 684 vertices. Low promise; a candidate for dropping.
- c0460: R ≥ rad − 1 is weaker than existing target c0171 (R ≥ rad except for even paths, same citing paper), so any counterexample also refutes c0171. Kept by the precedent of c0627, a special case of c0626 that was kept with a flag. A web search reports proofs for trees (Caporossi–Hansen), unicyclic, bicyclic and chemical graphs with cyclomatic number at most 5 (Liu–Gutman), and maximum degree four (Cygan–Pilipczuk–Škrekovski), none checked against the papers.
- c0488: Lin's citing paper notes that Conjecture 1.2 follows from the Eisenbud–Green–Harris conjecture, so a counterexample refutes that famous conjecture as well. Proved for d = 1, m ≤ 2, r = m and binom(m+d, d) − d ≤ r (original, Theorem 1.8), and by the citing paper for r > binom(m+d, d) − binom(d+2, 2) (Theorem 1.5). The open range is m ≥ 3, d ≥ 2 and m < r ≤ binom(m+d, d) − binom(d+2, 2). It needs Gröbner bases in sympy. A judgment call to weigh against c0363: c0363 was dropped because, as read, it is equivalent to Brouwer's conjecture, while c0488 is kept although a counterexample would refute Eisenbud–Green–Harris. c0363's energy form could instead have been retargeted to Helmberg and Trevisan, arXiv:1604.07867, whose abstract states it as a conjecture.
- c0576: proved for rank three by the citing paper (Theorem A) and for matroids realizable over ℂ (original). A counterexample needs a non-realizable matroid of rank at least 4 and an implementation of matroid Chow and K-rings from scratch.
- c0636: verified for n ≤ 60 by the citing paper (Theorem 4.3, m = 5n ≤ 300) and proved for n ≥ 2·10²⁹ (Theorem 5.1). At n = 61 the polynomial has degree 463,604 and needs exact big-integer arithmetic.
- c0638: verified for n ≤ 50 (Bóna, Lackner and Sagan) and proved for n ≥ 10^(10^65) by the citing paper. Same paper and family as the first sweep's Chen result (../chen-infinite-q-log-convexity/).
- c0667: proved for n ≥ 200 by the citing paper and checked by computer for n ≤ 20 by the original authors; 21 ≤ n ≤ 199 is open.
- c0694: this is the transposition case of the Rothaus–Thompson problem (1966), which the citing paper calls long-standing. Borderline famous. n = 4 is settled in Lean on lefttosolve, and n = 6 is known (citing paper).
- c0788: the citing paper proves the conjecture for all sufficiently large n. Graham's Zenodo record claims every odd prime. The open cases are finitely many composite or even n below the citing paper's threshold.
- c0789: Payne's conjecture is excluded for 4 ≤ s ≤ 14 (citing paper), so a counterexample has at least 242 points. Lefttosolve is working on it.
- c0294: the citing paper proves it for all r ≥ r₀, an unspecified absolute constant (Theorem 1.4). Known before that: k = 1 and k = r − 1 (Volkmann and Winzen), and r − s for fixed s once r is large. c ≥ 5 is needed, because some regular four-partite tournaments have no balanced cycle.
- c0115: deciding it needs ranks over F₃ of codes of length 3^t with t ≥ 11 (length at least 177,147). Ranks have been computed only for t ≤ 10, with Magma.
