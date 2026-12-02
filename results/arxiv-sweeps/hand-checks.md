# Hand checks of nine claimed counterexamples

State on December 2, 2026. These are nine items from the triage shortlist (triage.md), checked by hand in the manner of the "Verified by hand" entries in leads.md. For each item:

- The statement was read from the rendered page of the arXiv PDF, never from a text layer. Page numbers are the printed page numbers.
- The witness was recomputed by a new script written from the paper's definitions; the code in `kill/<n>/` was not reused.
- Every script ran on GitHub Actions (`sandbox.yml`, 300 s, network off) through `cited-open-conjectures/drive.py sandbox`; none ran on a local machine.
- Novelty was checked against the arXiv version history, lefttosolve.com/p/arxiv-<id>, the repository github.com/lefttosolve2/open-math-agents (statement and proof files, and pull requests) and a web search. On December 2, 2026 all nine papers have only version 1.

Verdicts: HOLDS = a genuine, non-degenerate refutation of the statement as printed, or a negative answer to it. HOLDS-WEAK = true as printed but degenerate or uninformative, or an answer to a tentative remark. FAILS = the witness is wrong or the statement was misread. KNOWN = already in the literature.

| # | Paper, label | Verdict |
|---:|---|---|
| 10 | 2610.29846v1, §7 item 8 | HOLDS (first half of the question) |
| 41 | 2611.01172v1, §9, remark on colored functional digraphs | HOLDS-WEAK (answers a remark; elementary) |
| 68 | 2610.02833v1, Question 9.3, second question | HOLDS |
| 115 | 2610.18409v1, rank conjecture of its reference [8, §7] | KNOWN (same pair, 2019) |
| 148 | 2610.09650v1, Hypothesis 3.2(2) | HOLDS-WEAK (literal wording only; fails as a refutation of the intended hypothesis) |
| 155 | 2611.21142v1, §6, explicit-ellipse question | HOLDS-WEAK (literal "on which"; the paper itself says "close to, and inside") |
| 196 | 2611.28727v1, §11.1(4) | HOLDS |
| 265 | 2611.02749v1, Conjecture 1.2 | HOLDS |
| 281 | 2610.22838v1, Conjecture 13.6 | HOLDS-WEAK (only the named example is wrong, probably an off-by-one) |

Four items hold outright (#10, #68, #196, #265). All checks were done by a non-specialist with exact computation, and none has been seen by the papers' authors or by a specialist. The scripts and their full outputs are kept outside the repository in a session scratch folder; the numbers below are copied from those outputs.

## Verified by hand

- **#10, arXiv:2610.29846v1 (posted October 21, 2026), §7 item 8.**
  - *Statement.* Read from the rendered page 48: "if two pattern-overlap combinations have different enumeration for 1-7 occurrences, for patterns of length up to 12, then they have different enumeration already for five occurrences. Is it possible that 5 is a cutoff for any pair of patterns, of arbitrary lengths, or that there is at least a small such bound that depends only on pattern length?"
  - *Definitions.* Definition 2.6 (page 7): for a K-pattern π, 1 ≤ m < K and d = K − m, a permutation σ of length n = K + (j − 1)d (m, j)-packs π if its windows starting at 1, 1 + d, …, 1 + (j − 1)d are order-isomorphic to π. N_π^m(j) counts these permutations. Footnote 2 says overlap K − 1 is ignored.
  - *Witness.* π₁ = 5 1 10 6 2 11 7 3 12 8 4 13 9 with overlap 10, and π₂ = 1 5 10 13 2 6 9 12 3 7 8 11 4 with overlap 9. Both have K = 13, so the overlaps are at most K − 2, and each pattern's prefix and suffix of length m have the same relative order.
  - *Recomputation.* Exact counts of linear extensions by dynamic programming over order ideals. The program was first checked against brute force on six small cases, and it reproduces the Catalan numbers for 1324 with overlap 2.
    - j = 1, …, 5: both give 1, 4, 25, 196, 1764.
    - j = 6: 19188 against 17424.
    - j = 7, 8, 9: 242829, 3444967, 53294948 against 184041, 2044900, 23639044.
    - The second sequence is C_j² (Catalan squared) throughout.
  - *Verdict: HOLDS* for the first half of the question: 5 is not a cutoff for patterns of arbitrary length. The pair has length 13, just past the paper's range of K ≤ 12, so it does not contradict the authors' data. The second half (some small bound depending only on the length) is untouched.
  - *Novelty.* Only version 1 exists. lefttosolve.com/p/arxiv-2610.29846 and the open-math-agents files `statements/arxiv-2610.29846.lean` (pull requests #57590, #62990 and the open #140758) formalize Conjecture 7.1 (the maximum packing), not item 8. A web search for the item and a counterexample found nothing (December 2, 2026).

- **#41, arXiv:2611.01172v1, §9 (page 76), colored functional digraphs.**
  - *Statement.* Read from the rendered page: "For colored functional digraphs, we keep the cycle weights q₁, …, q_m fixed and nonnegative. In Theorem 1.5, we obtain joint coefficientwise positivity in the component intensities y₁, …, y_m. It remains to establish joint coefficientwise positivity in both q and y."
  - *Definitions.* Definition 1.4 (page 5): each component of a functional digraph on [n] gets a color ℓ, with weight y_ℓ for the component and q_ℓ for each cyclic vertex; Ψ_n(q; y) is the sum of the weights. Theorem 1.5 is coefficientwise Hankel-total positivity in y for fixed q ≥ 0.
  - *Witness.* m = 2 and the 2 × 2 Hankel minor Ψ₁Ψ₃ − Ψ₂² (rows I = (0, 1), columns J = (1, 2)). Its coefficient of y₁y₂q₁²q₂² is −2.
  - *Proof by hand.* Ψ₁ = q₁y₁ + q₂y₂. A y₁y₂ term of Ψ₁Ψ₃ takes one color from Ψ₁ (one cyclic vertex) and a one-color term from Ψ₃, so it cannot produce q₁²q₂². In Ψ₂² the monomial arises twice, as (q₁²y₁)(q₂²y₂) from the 2-cycle on two vertices, which has coefficient 1. So the coefficient is 0 − 2 = −2.
  - *Recomputation.* Brute force over all maps [n] → [n], n ≤ 5, with exact polynomials. It reproduces equation (5.5), Ψ₀Ψ₂ − Ψ₁² = Σ_ℓ (q_ℓ² + 2q_ℓ) y_ℓ, and confirms −2 (and −8 for y₁y₂q₁³q₂³ in Ψ₂Ψ₄ − Ψ₃²). For m = 2, 19 of the 2 × 2 minors tested (row and column indices below 4, entries up to Ψ₅) have a negative coefficient. For m = 1 none does, so the one-color joint (q, y) statement survives this check.
  - *Verdict: HOLDS-WEAK.* The sentence is a remark ("it remains to establish") rather than a numbered conjecture, and the refutation is a 2 × 2 minor with n ≤ 3. That the authors missed something this small suggests they meant a narrower claim, such as one color.
  - *Novelty.* No lefttosolve page, no open-math-agents file or pull request, and nothing in a web search (December 2, 2026). A search summary attributes joint (q, y) positivity for one color to arXiv:2202.03793; I have not read it.

- **#68, arXiv:2610.02833v1 (posted October 2, 2026), Question 9.3, second question.**
  - *Statement.* Read from the rendered page 25: "Is f(n) = O(n)? Is f(n) = ⌈(n + 1)/2⌉ for every n?"
  - *Definitions.* Page 1: f(n) is the minimum, over 2-colourings of 2^[n], of the largest monochromatic sublattice, that is, a family closed under union and intersection. The lower bound ⌈(n + 1)/2⌉ comes from a maximal chain (equation (1.1)).
  - *Claim.* f(11) ≥ 7.
  - *Reduction, checked by hand.* Let n be odd, h = (n + 1)/2, and suppose a colouring has no monochromatic sublattice with more than h members.
    1. Every maximal chain has 2h sets, and a monochromatic subchain is a sublattice, so every maximal chain has exactly h sets of each colour.
    2. Two k-sets A and A′ with |A △ A′| = 2 lie on two maximal chains that differ only in that set (through A ∩ A′ and A ∪ A′), so A and A′ have the same colour.
    3. These swaps connect all k-sets, so the colouring depends only on the size of a set, with exactly h red ranks among 0, …, n.
  - *Recomputation.* By Birkhoff's theorem, a sublattice with bottom B is a poset on disjoint blocks, and its members are B together with the unions of down-sets of blocks, so the member sizes are |B| plus down-set weight sums.
    - I enumerated all posets on at most 5 blocks, all positive block weights and all bases.
    - For each of the C(12, 6) = 924 rank colourings with 6 red ranks among 0, …, 11, one colour contains a sublattice with at least 7 members.
    - All 924 families were then built as explicit set families and checked for closure under ∪ and ∩ and for being monochromatic.
    - For n = 3, 5, 7, 9 the same search leaves colourings with no such sublattice (6, 12, 18 and 12 of them), consistent with equality there.
  - *Verdict: HOLDS.* f(11) ≥ 7 > 6 = ⌈12/2⌉, so the answer to the second question is no.
  - *Novelty.* No lefttosolve page, and no open-math-agents statement or proof file. The erdosproblems.com/1183 page and its thread (read December 2, 2026) list the paper as partial progress and discuss only growth rates, not this equality. The web search found nothing.

- **#115, arXiv:2610.18409v1 (posted October 13, 2026), the rank conjecture cited in §§1 and 9.**
  - *Statement.* Read from page 3: "It is conjectured in [8, Section 7] that these bounds are always tight, and that the rank classifies the codes." §9 (page 25) restates it as "the rank classifies the codes H^{t₁,…,t_s} of a given length for a fixed s."
  - *Witness.* p = 2, s = 3, t = 17: H^{2,6,0} and H^{4,1,4}.
  - *Recomputation.*
    - I built the codes from the definition: equation (6) for the columns, Carlet's Gray map in the form (3).
    - The direct rank equals the paper's formula (10) for all 40 parameter triples with s = 3 and 3 ≤ t ≤ 10.
    - At t = 17 the rank was computed from the codewords whose coefficient vector has at most four 1-bits. This suffices because each Gray coordinate is a Boolean function of degree at most 4 in those bits, and it was checked to give the full rank for every t ≤ 10. Both codes have rank 47, as formula (10) also gives.
    - Their kernel dimensions are 9 and 10 (Theorem 2.5, m + 1), so they are not equivalent.
    - Formula (10) gives one such collision for each t = 17, 18, 19, 20 and none for t < 17.
  - *Verdict: KNOWN.* Fernández-Córdoba, Vela and Villanueva, "On Z₈-linear Hadamard codes: rank and classification", IEEE Trans. Inf. Theory 66(2) (2020), reference [18] of this paper, give exactly this pair as Example 5.1 (page 11 of the accepted manuscript, https://ddd.uab.cat/pub/artpub/2020/00d65f2088b4/RankZ8IEEE_Final.pdf): rank(H^{2,6,0}) = rank(H^{4,1,4}) = 47 with kernel dimensions 9 and 10, "the rank, by itself, is not enough".
  - *Scope.* The conjecture of [8] (Designs, Codes and Cryptography 90 (2022)) concerns odd primes, according to its repository abstract. I have not read its §7, and this binary pair says nothing about odd p.

- **#148, arXiv:2610.09650v1 (posted October 7, 2026), Hypothesis 3.2(2).**
  - *Statement.* Read from the rendered page 3: "If G is non-bipartite, then clear(G) is the least integer t ≥ 2 such that every almost stacked configuration in Conf_t(G) is clearable."
  - *Definitions.* Page 3: clear(G) is the least t ≥ 2 such that every configuration in Conf_t(G) is clearable. A configuration is almost stacked if at most one vertex has more than one pebble. A move removes two pebbles from a vertex and puts one on a neighbour.
  - *Witness.* The connected, non-bipartite 8-vertex graph in kill/148 (triangle 0-1-2). At t = 16 every almost stacked configuration is clearable, but (0,0,0,0,2,0,0,14) is not.
  - *Recomputation.* Exact level-by-level sets of unclearable configurations, from the definitions.
    - The code reproduces clear(C₃) = 4, clear(C₅) = 10 and clear(C₇) = 22 (3·2ⁿ − 2).
    - On the witness graph the numbers of almost stacked unclearable configurations at t = 15, …, 22 are 17, 0, 5, 5, 0, 1, 1, 0.
    - Unclearable configurations exist at every size up to 21, so clear(G) = 22.
  - *What this refutes.* The printed wording does fail, because all almost stacked configurations of size 16 are clearable. But it fails only because clearability of almost stacked configurations is not monotone in t. The same wording already fails on 145 of the 924 connected non-bipartite graphs with at most 7 vertices, the smallest being the 5-vertex bull graph (triangle with pendant vertices at two corners), where the almost stacked value is 12 and clear(G) = 15.
  - *Why that is not the intended statement.* The paper says its data [12] verify the clearing assertion for all such graphs. The code in that repository (`is_critical_clear_almost_stacked` in github.com/lajossoukup/pebbling, read, not run) tests something else: that some unclearable configuration of size clear(G) − 1 is almost stacked. Under that reading, or under the threshold reading (least t beyond which all almost stacked configurations are clearable), all 924 small graphs pass, and so does the witness graph: both values are 22, and some size-21 unclearable configuration is almost stacked.
  - *Verdict: HOLDS-WEAK.* The witness refutes only the literal wording, which the bull graph already refutes. It does not refute the hypothesis as the authors use and verified it. Worth telling the authors that the wording should be a threshold.
  - *Novelty.* lefttosolve.com/p/arxiv-2610.09650 and open-math-agents (`statements/arxiv-2610.09650.lean`, pull requests #19118 and #25110) cover the tree conjecture stack(T) = estim(T), not ASH. No counterexample to ASH was found by a web search (December 2, 2026).

- **#155, arXiv:2611.21142v1, §6, explicit-ellipse question.**
  - *Statement.* Read from the rendered pages 13–14: "for λ² − κ² = α² > 0 and |ω| = 1 is there an explicitly defined ellipse on which the zeros of U_n(z/α) − ωU_n(iκ/α) lie? Oyengo [18] conjectured that then lie close to the ellipse x²/λ² + y²/κ² ≤ 1."
  - *What the paper itself says.* Page 2 says the translates of U_n "have their zeros close to, and inside, such ellipses", not on them. Remark 4.6 (page 10) names the open problem as "proving an ellipse inclusion for the translates U_n(z/α) − ωU_n(iκ/α)".
  - *Witness.* α = 2, κ = 1, ω = 1, n = 7, so p(z) = z⁷ − 6z⁵ + 10z³ − 4z + 21i.
  - *Recomputation.* Exact polynomial, with zeros certified to radius 10⁻⁸⁰ in disjoint disks.
    - Interval determinants of the conic matrix (x², xy, y², x, y, 1) exclude 0 for the six 6-subsets that contain the zero z = i: −2.3428, −2.3428, 1.0743, 1.0743, −1.8809, −1.8809. So no conic, and in particular no ellipse, passes through all 7 zeros.
    - The remaining subset, the six zeros other than i, has determinant about 10⁻⁷⁷. It must be 0, because three pairs mirrored in the imaginary axis always lie on a symmetric conic.
    - So the obstruction is the trivial zero z = iκ, which is a zero for every n when ω = 1.
  - *Verdict: HOLDS-WEAK.* It answers the literal "on which", which the paper's own introduction already rules out, and not the inclusion problem it actually poses.
  - *Side remark, not a verdict.* For n = 2 and ω = (1 − i)/√2 the zeros satisfy z² = 1 − √2 + √2 i, and x²/5 + y² = (3√(5 − 2√2) + 2(√2 − 1))/5 ≈ 1.0499 > 1. So the inclusion in x²/λ² + y²/κ² ≤ 1 fails for general |ω| = 1 at n = 2. For n = 3 to 12 and 24 values of ω the maximum is exactly 1, attained at z = iκ. The paper does not state which ellipse it means for general ω, so this is only a pointer.
  - *Novelty.* No lefttosolve page. An open-math-agents pull request (#110538, closed) formalized Theorem 4.1 only. Nothing was found by a web search (December 2, 2026).

- **#196, arXiv:2611.28727v1, §11.1(4).**
  - *Statement.* Read from the rendered page 31: "For every m, find a learner for Int_m that makes at most Ldim(Int_m) mistakes against every adversary and, on a uniformly random target presented in uniformly random order, no more mistakes on average than the natural learner. Where N(m) = Ldim(Int_m) the natural learner itself qualifies, so the question concerns the remaining m."
  - *Definitions.* Page 2: Int_m = {∅} ∪ {[a, b]}. Page 21: the random target is uniform over Int_m including the empty interval, and the natural learner "predicts 0 until the first positive example. After it, the learner predicts 1 between the smallest and the largest positive seen and 0 where no remaining interval reaches; on either side of the positives it predicts 1 exactly when more than half of the remaining candidates for that endpoint put the point inside the interval."
  - *Witness.* m = 24, where Ldim = 7 and N(m) = 8.
  - *Recomputation.* An exact rational dynamic program written from these definitions. Before the first positive the state is the multiset of gap lengths; after it, the numbers of uncertain points on each side, plus the remaining mistake budget.
    - A learner meets the worst-case bound if and only if, at every history, the Littlestone dimension of the consistent set is at most the remaining budget. Every adversarial history has positive probability under random order, so the constrained minimum over deterministic learners is exact.
    - A randomized learner that meets the bound surely is a mixture of deterministic ones, so randomization does not help.
    - Ldim matches the paper's P-threshold formula for every m ≤ 30, and N(m) > Ldim exactly at m = 3, 5, 7, 8, 11, 12, 15–18 and 23–26, matching Remark 25's list.
    - At m = 24 the natural mean is 62525381384/20145286161 ≈ 3.10372, and the minimum over learners with at most 7 mistakes is 2506417370713/805811446440 ≈ 3.11043. These are the same rationals as kill/196.
    - The same failure occurs at m = 25 (3.15314 > 3.14019) and m = 26 (3.19512 > 3.17532). At every other m ≤ 30, some qualifying learner exists.
  - *Verdict: HOLDS.* For m = 24, 25 and 26 no learner meets both requirements, so the problem as posed ("for every m, find…") has a negative answer. The margin is small (about 0.0067 at m = 24) but exact.
  - *Novelty.* No lefttosolve page, no open-math-agents file, and nothing found by a web search (December 2, 2026).

- **#265, arXiv:2611.02749v1 (posted November 2, 2026), Conjecture 1.2.**
  - *Statement.* Read from the rendered page 3: "For every N there is a basis of ℂ[x₁, y₁, …, x_N, y_N], consisting of bihomogeneous polynomials, such that every Garsia–Haiman module GH_λ^S, λ ⊢ N, is spanned by a subset of this basis. Equivalently, the Garsia–Haiman modules GH_λ^S, λ ⊢ N, generate a distributive lattice of subspaces of ℂ[x₁, y₁, …, x_N, y_N]."
  - *Definitions.* GH_λ is the span of all partial derivatives of Δ_λ = det(x_i^{a_c} y_i^{b_c}), with cells (a, b), 0 ≤ a < λ_b (page 1, Notation 2.1 on page 4). Page 4 says the conjecture "was verified by computer for N ≤ 5".
  - *Recomputation.* The bidegree (2, 1) components for N = 6, by exact rational linear algebra. The dimensions are 40, 59, 40, 55, 59, 40, 35, 31 for (5,1), (4,2), (4,1,1), (3,3), (3,2,1), (3,1,1,1), (2,2,2), (2,2,1,1), and 0 for the others.
    - With X = GH_(5,1), Y = GH_(3,3) and Z = GH_(2,2,2) in that bidegree, dim X ∩ (Y + Z) = 40 but dim (X ∩ Y) + (X ∩ Z) = 31.
    - The sweep's triple, with X = GH_(5,1) ∩ GH_(4,2), gives the same 40 against 31.
    - In total, 30 triples fail, and every one involves the conjugate pair (3,3), (2,2,2).
    - A common basis would make every generated subspace a span of basis vectors and force equality, so no such basis exists for N = 6.
  - *Controls, all passing.*
    - Σ dim = N! for every λ ⊢ 3, 4.
    - No failing triple for N = 4 in any bidegree, or for N = 5 in bidegrees of total degree at most 3.
    - No failure among the two-row shapes (consistent with the paper's Theorem C) or among the hooks.
    - Dimensions are symmetric under conjugation and x ↔ y.
  - *Verdict: HOLDS.* This is the first N beyond the authors' verified range. It does not conflict with Theorem 6.2 of arXiv:2611.09638, which covers only modules of shapes obtained by removing corners from one diagram; (5,1), (3,3) and (2,2,2) do not all come from one 7-cell diagram.
  - *Novelty.* No lefttosolve page, no open-math-agents file, and nothing found by a web search (December 2, 2026).

- **#281, arXiv:2610.22838v1, Conjecture 13.6.**
  - *Statement.* Read from the rendered page 17: "For m = 2 connected threshold graphs, ε-integrality (equivalently, integrality of the 3 × 3 quotient matrix on blocks S₁, T₁, S₂ remaining after Theorem 13.5's reduction) is governed by a single cubic Diophantine condition on (s₁, t₁, s₂), satisfied by infinitely many triples — e.g., computationally, (s₁, t₁, s₂) = (7, 5, 6) is a verified solution, with t₂ ≥ 1 arbitrary."
  - *Definitions.* §2 (page 4): the creation sequence is 0^{s₁}1^{t₁}…0^{s_m}1^{t_m} with Σ(s_i + t_i) = n, so block sizes are vertex counts. The proofs of Theorems 13.4 and 13.5 use the convention that ε(u, v) = D(u, v) only when D(u, v) = max(ecc(u), ecc(v)).
  - *Recomputation.* The exact full ε spectrum of 0⁷1⁵0⁶1^d for d = 1, 2, 3. The quotient factor is x³ − 22x² − 168x + 1440, irreducible over ℚ, with p(26) = −224 and p(27) = 549. So (7, 5, 6) is not ε-integral. Under the more common min convention it is not integral either (an irreducible quartic factor).
  - *Probable source of the error.* (8, 5, 6) is integral, with quotient eigenvalues −10, 6 and 28. This is consistent with the authors counting the first vertex outside the creation sequence (Bapat's b₂⋯b_n convention).
  - *The conjecture itself stands.* "Infinitely many triples" is true: for (1, b, 1) the quotient eigenvalues are 0 and ±2√(b + 1), which are integers whenever b + 1 is a square. The phrase "a single cubic Diophantine condition" is too vague to refute.
  - *Verdict: HOLDS-WEAK.* This is an erratum to the named example, not a refutation of the conjecture.
  - *Novelty.* No lefttosolve page, no open-math-agents file, and nothing found by a web search (December 2, 2026).

## What this changes in leads.md

Leads.md was not edited. If it is updated:

- #10, #68, #196 and #265 can move to "Verified by hand".
- #115 should move to "Already known".
- #41, #155 and #281 are weak; they are errata or remarks rather than results.
- #148 should not be listed as a counterexample to ASH. At most it is a remark that the hypothesis is worded non-monotonically.

The automated screens passed all nine. Hand checks found that one is already published, one does not refute the intended statement, and three are weak.
