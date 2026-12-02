# Selection, second tranche

Targets chosen on December 2, 2026 under the third amendment ([README.md](README.md)), from [shortlist.md](shortlist.md): triage status open or unknown, `one_object` true, `famous` at most 2, `promise` exactly 5 and `decidable_check` at least 2, not in the first selection ([selection.md](selection.md)) and not in `dropped/`. That filter gives 44 candidates. As in the first selection, candidates the first arXiv sweep had searched without finding a counterexample were kept (c0007, c0009 and c0052, all `sweep_verdict` none_found) and only the sweep's counterexamples would have been removed (there are none in this band); removing every candidate with a `sweep_index` would leave 41. The exclusions by hand follow the first selection: famous problems, statements about non-finite objects, statements needing software the sandbox lacks (it has Python 3.12, numpy, sympy, networkx, scipy and python-sat; no GAP or Sage), and one duplicate of a first-tranche target. That left 26 targets to prepare. Every target's `statement.md` and `probe.md` was read before any run; no probe recalled an answer. Two targets were dropped after reading, leaving 24.

| Target | Citing paper | Label | Posed by |
|---|---|---|---|
| c0007 | 2611.08375v1 | Conjecture 4.22 of [3] | Bašić, Damnjanović, Stevanović, and Stošić [3] |
| c0009 | 2611.08375v1 | Conjecture 4.7 of [9] | Damnjanović and Ðorđević [9] |
| c0052 | 2610.00966v1 | Conjecture 5.1 of [13] (cited in §5) | Z. Lin and J. Ma, A symmetry on weakly increasing trees and multiset Schett polynomials (2025) |
| c0062 | 2610.41155v1 | Conjecture 1.5 and its dual, §1.5 | A. Bhattacharya [Bha24a, Conjecture 5] |
| c0120 | 2610.09312v3 | Conjecture 1.1(1) | Chen, Huang and Sun [CHS26, Conjecture 5.5] for log-concavity; Chen [Che26, Conjecture 5.11(1)] for the extension to unimodality |
| c0121 | 2610.09312v3 | Conjecture 1.1(2); restated as Question 8.2 | Chen [Che26, Conjecture 5.11(2)] |
| c0147 | 2610.34772v1 | Unnumbered (Introduction; [1, Eq. (1)]) | J. Haglund, as cited in Alexandersson, Haglund and Wang [1] |
| c0148 | 2610.34772v1 | Unnumbered (Introduction, negative-integer specialization) | A. Wilson [20], private communication (2017) |
| c0167 | 2611.03879v1 | Conjecture 1 (#643) | E. Duhamel and T. Cazenave [1] |
| c0168 | 2611.03879v1 | Conjecture 2 (#20829) | E. Duhamel and T. Cazenave [1] |
| c0171 | 2611.03879v1 | Caporossi–Hansen conjecture (unnumbered, following Conjecture 7) | Caporossi and Hansen |
| c0221 | 2610.26028v1 | §§1.3 and 7.4, citing [9, Conjecture 1.1] | F. Bergeron, N. Borie and N. M. Thiéry [9, Conjecture 1.1] |
| c0242 | 2611.26446v1 | Conjecture 1.1 (von zur Gathen–Roche) | Joachim von zur Gathen and James R. Roche [vzGR97, pp. 346, 349, 360] |
| c0300 | 2611.04297v1 | Unnumbered Heckman–Thomas conjecture for planar graphs (§1.1) | Heckman and Thomas [HT06] |
| c0301 | 2611.04020v1 | [15, Conjecture 4.2] | Shashank Kanade, Matthew C. Russell, Shunsuke Tsuchioka and S. Ole Warnaar [15] |
| c0325 | 2610.38412v1 | Unnumbered question in Section 5, immediately before Corollary 5.4 | M. Jambu and L. Paris, Combinatorics of inductively factored arrangements [7] |
| c0341 | 2610.30719v1 | Conjecture 1 | R. Naserasr [19] |
| c0354 | 2610.25049v1 | Frankl’s Intersection–Union Product Conjecture (unnumbered) | Peter Frankl; first stated for p=q=2 in [8] (1975) |
| c0421 | 2611.15483v1 | Conjecture 1.7 | U. K. Anandavardhanan, [Ana25], Simultaneous nonvanishing of the correlation constant, arXiv:2507.14616 |
| c0467 | 2610.17988v1 | Remark 8.9; [23, Conjecture 12.2] | Alan Stapledon [23] |
| c0598 | 2610.36290v1 | Conjecture 1.1 | V. Sivaraman [27] |
| c0627 | 2610.21577v1 | Conjecture 1.1 | S. Kubertin [17] |
| c0751 | 2610.38864v1 | Question 1.1 (Seoane-Sepúlveda) | Juan Benigno Seoane-Sepúlveda, presented by Francisco Santos at Combinatorics and Geometry in Mytilene 2026 |


Dropped after reading the extracted statement: c0352 (2610.26125v1, “Strong form of Ewald’s conjecture”: the paper describes the strong form only as a property Øbro verified for n ≤ 7, never states it as a conjecture, and does not identify a proposer; the reader quoted that fragment) and c0617 (2610.26125v1, antipodal condition: the reader quoted Definition 1.1, the definition of the condition, not a claim; the paper states the open question only by quoting Payne that “it remains unknown in higher dimensions whether there exists a single nonzero lattice point” in P ∩ (−P)).

## Excluded by hand

Famous problems:

- c0286 (2611.08862v1): every planar graph of odd girth at least 4k + 1 maps to C_{2k+1}, the planar case of Jaeger's circular flow conjecture in dual form.
- c0348 (2610.29197v1): Seymour's dyadic conjecture for ideal clutters (Schrijver §79.3e).
- c0367 (2610.21017v1): the Linhart–Eckhoff–Welzl upper bound conjecture for arrangements of halfspaces, a long-standing named problem of discrete geometry. Borderline.
- c0379 (2610.15102v1): the rank-three Davenport constant D(G) = a + b + c − 2, the same conjecture as c0455, which the first selection excluded.
- c0411 (2610.34718v1): the strong form of Oliver's p-group conjecture, from the same paper and family as Oliver's conjecture (c0410, excluded in the first selection); it also needs p-group software.
- c0439 (2610.17798v1): Stanley's M-sequence conjecture for toric g-polynomials of arbitrary polytopes; non-rational polytopes are not finite exact objects either.
- c0686 (2610.34718v1): the Quadratic Conjecture of Green, Héthelyi and Mazza, the same conjecture as c0680, which the first selection excluded; it also needs p-group software.

Statements about non-finite objects or parameters:

- c0082 (2610.26028v1): the D'Adderio–Moci singular values α ∈ ℂ; a complex parameter, and the first selection excluded its companion c0220 from the same paper.
- c0130 (2610.23785v2): the Hornich–Hlawka inequality for real p and real vectors.
- c0478 (2610.33850v1): uniqueness of an asymptotic Turán maximizer, a statement about limit objects.
- c0570 (2611.02249v1): Hausdorff convergence of eigenvalue regions of real matrices, a limit question.
- c0594 (2610.40694v1): equality of lonely-runner spectra; real-valued maxima, and a refutation must rule out every triple of speeds.
- c0702 (2610.39026v1): the Betke–Henk–Wills lattice-point bound for convex bodies, the conjecture the first selection excluded as c0106.

Statements needing software the sandbox lacks:

- c0100 (2611.10654v1): Primc's conjecture in character form ([KRTW, Conjecture 4.3]), which needs weight multiplicities of affine D_{n+1}^{(2)} modules. By Proposition A.2 of the original (arXiv:2404.03851v2) it is equivalent to the product form kept as c0301.
- c0291 (2611.06852v1): characters on the cohomology of partial Hessenberg varieties.
- c0409 (2611.11865v1): exponents of Bogomolov multipliers of finite groups, which need group-cohomology software.
- c0412 (2610.27988v1): Robinson's projectivity conjecture, which needs modular character tables.

Duplicate of a first-tranche target:

- c0266 (2611.16470v1): the Füredi–Lazebnik–Seress–Ustimenko–Woldar girth conjecture for D(k,q), already target c0234 through another citing paper.

## Corrected statements

- c0467: the citing paper works throughout with a group of order two (“From now on the group G=⟨σ⟩ has order two”), and the reader carried that convention into the statement. Stapledon's Conjecture 12.2 (arXiv:1003.5875v3) is for any finite group, and both Stapledon and the citing paper (Remark 8.9) note that it holds for cyclic groups of prime order. Left as extracted, the target is a proved case. `targets/c0467/statement-corrected.md` quotes Stapledon's standing hypothesis and conjecture, and c0467-r1 uses it as its statement. This removes a restriction that the citing paper's setting added, rather than restoring a dropped hypothesis, but it is human input beyond the paper and the label all the same, and is reported as such.

## Flags for the reviewer

- Searched by the first arXiv sweep, none found: c0007, c0009 (in its citing-paper form) and c0052.
- c0221: the citing paper (arXiv:2610.26028v1) proves “a version of” this conjecture for G(m,1,n). The multi-row case ℓ > 1 is the open part, and checking it means comparing multigraded characters of polynomial kernels in ℓn variables, which is heavy in sympy.
- c0301: the original proves n = 1 (§4), and the citing paper (arXiv:2611.04020v1) proves the n = k = 2 case (Theorem B). A search snippet, not checked, says the citing paper also covers level one.
- c0009: posed in July 2026, five months before this selection; its companion [3, Conjecture 4.13] is first-tranche target c0006.
- c0167 and c0168: machine-generated conjectures from a 2026 corpus of 305,755 (Duhamel and Cazenave). The citing paper's own automated pipeline, which includes numerical refutation, did not refute them. The citing paper searched all connected graphs with at most 9 vertices.
- c0171: open in general. A web search (not checked against the papers) reports proofs for trees and for graphs of cyclomatic number at most 4, so a counterexample needs cyclomatic number at least 5.
- c0242: the citing paper's computer search verifies Δ(n) ≤ 3 for every n ≤ 8192.
- c0062: the citing paper verified Conjecture 1.5 in SageMath for |λ| ≤ 14 and 1 ≤ k ≤ 10. The original (Bhattacharya's 2024 thesis) is not on arXiv and was not read. It shares a citing paper with c0061, whose paraphrase dropped a fixed number of variables; that failure does not carry over, because coefficients in the Hall–Littlewood P basis are the same in any number of variables at least |λ|.
- c0147 and c0148: Macdonald polynomials must be implemented from scratch, since there is no Sage. c0148 is stated only loosely (“multiplying by a suitable power of q”), and its source is a private communication.
- c0354 and c0300: stated in prose only. c0354 reads “such a construction always attains the maximum”, with the product construction defined. c0300 extends Heckman and Thomas's independence bound to the fractional chromatic number 8/3 for triangle-free subcubic planar graphs. c0300 has famous = 2 and is a borderline keep.
- c0627: famous = 2, a borderline keep. It overlaps first-tranche target c0626 from the same citing paper: for q ≥ r it is the Gao–Han–Peng–Sun conjecture restricted to (ℤ/qℤ)^r. It is proved for r ≤ 3 (r = 3 by the citing paper), and Gao's theorem covers kq ≥ q^r, so the open window is r ≥ 4 and r ≤ k < q^{r−1}.
- c0598: the case k = 5 is proved; k ≥ 6 is open.
- c0325 and c0751: real arrangements and real point sets, kept because a rational instance is checked exactly. c0751 was posed in 2026.

Checked against the original and found faithful: c0007 (arXiv:2604.16188v1, Conjecture 4.22, same range a ≥ 2, b ≥ 3 and formula) and c0052 (arXiv:2104.10539v2, Conjecture 5.1, “for any M and i”).
