# Prior-work check 2: six targets flagged as possibly already settled

State on December 2, 2026. For each target, the flagged records (`targets/<cid>-p1/retrieval/SETTLES-FLAG.md` and `corpus.json`) were opened and their main statements read on the rendered pages, then compared with the target statement (`targets/<cid>/statement.md`).

- **Proofs were not checked.** A verdict says only what the record claims, and whether that claim covers the target statement exactly. None of the Zenodo records, and only some of the arXiv records, have been refereed.
- **Lean was not rerun.** Where a record says it includes Lean, I did not rerun it.
- **Dates.** "Before" or "after" compares the record's first public date with the first version of the citing paper named in `target.json`.

| cid | Verdict | Settling record | First posted | Citing paper (target.json) | Relation |
|---|---|---|---|---|---|
| c0254 | SETTLED-PROVED (claimed) | Mamleev–Shapko, Zenodo concept 10.5281/zenodo.24517535 (OpenAlex W7239397361) | November 24, 2026 (v1.0; latest version November 30) | 2611.23885v1, November 18, 2026 | after |
| c0256 | SETTLED-PROVED (claimed) | "Sisyphus-usiy", Zenodo concept 10.5281/zenodo.24491327 (W7239348905) | November 24, 2026 | 2611.23559v1, November 17, 2026 | after, and builds on the citing paper |
| c0260 | PARTLY | Liu–Santana–Short, arXiv:2206.15046; also Liu–Yu, arXiv:2402.18353 | June 30, 2022; February 28, 2024 | 2611.22254v1, November 17, 2026 | before; the citing paper itself reports both |
| c0335 | NOT SETTLED by the flagged record | Wang–Zhou, arXiv:2303.09742, proves a different conjecture | March 17, 2023 | 2610.34114v1, October 25, 2026 | — |
| c0397 | SETTLED-PROVED (claimed) | Tang–Ding, Zenodo concept 10.5281/zenodo.24627462 (versions 24627463, 24660096); Xie, Zenodo 10.5281/zenodo.24703805 | November 28, 2026 (Tang–Ding v1.0.0); December 1, 2026 (Xie) | 2610.03111v1, October 2, 2026 | after |
| c0526 | SETTLED-PROVED (claimed), part (c) | Shi–Wang, arXiv:2611.24720v1 | November 18, 2026 | 2611.22110v1, November 17, 2026 | after, by one day |

In short, stop spending compute on c0254, c0256, c0397 and c0526 (settled by claimed proofs). On c0260, only the small-graph case of (1²,2⁴) remains. c0335 is not settled by its flagged record; the citing paper itself settles only part of it.

## c0254: every cubic graph admits a 2-quasi-bisection (Esperet–Mazzuoccolo–Tarsi)

- **Verdict: SETTLED-PROVED (claimed).**
- **Record.** Aleksandr Mamleev and Daniil Shapko, "Every Cubic Graph Admits a 2-Quasi-Bisection", Zenodo concept DOI 10.5281/zenodo.24517535. Version 1.0 (record 24517536) was created on November 24, 2026; the current version (record 24676986, November 30, 2026) has `main-subcubic.pdf`, `formal.zip` and `AI_WORKFLOW.md`.
- **What it states.** Read from rendered pages 1–2 of `main-subcubic.pdf`:
  - "Theorem 1 (Main theorem). Every finite simple cubic graph G admits a colouring h : V(G) → {−1, +1} such that |D_G(h)| ≤ 2 and d_h(v) ≤ 1 (v ∈ V(G)). No connectedness or bridgelessness assumption is required."
  - "Theorem 2. Every finite simple subcubic graph of even order admits a 2-quasi-bisection."
- **Match with the target.** The definitions agree with the target's: colour classes differ by at most two, and monochromatic components have at most two vertices. The paper shows that d_h(v) ≤ 1 is equivalent to the second condition in a simple graph.
- **Caveats.**
  - The paper calls it "[1, Conjecture 10]" of Esperet–Mazzuoccolo–Tarsi; the citing paper's label is Conjecture 1.2. The statement is the same.
  - The authors say the proof is independent of computer search and is formalized in Lean ("the even-order subcubic theorem and … the cubic case as a corollary").
  - `AI_WORKFLOW.md` says Kimi, Codex and Claude Opus assisted.
  - It is unrefereed, and the Lean was not rechecked here.
- **Date.** It came 6 days after the citing paper, which proved only special cases (tree plus even subgraph with at most two odd circuits).

## c0256: Long–Wagner, 3-cube-free subsets of Z_{2^n} have size at most (5/8)·2^n

- **Verdict: SETTLED-PROVED (claimed).**
- **Record.** "Sisyphus-usiy" (a pseudonym), "A Sharp Density Bound for Projective Cubes in Cyclic Groups", Zenodo concept 10.5281/zenodo.24491327 (version v1.0.1, records 24491328 and 24491340, November 24, 2026). It is an archive of the GitHub repository Sisyphus-usiy/longwagner-3cube-free, and the paper is dated "Version of 24 November 2026".
- **What it states.** Read from rendered pages 1–2 of `paper.pdf`:
  - "Theorem A. If 3 ∤ m, then every projective-cube-free A ⊆ ℤ/mℤ satisfies |A| ≤ 5m/8. Equality is attained for every such m divisible by 8."
  - "Since m = 2^n is never divisible by 3, Theorem A settles the Long–Wagner conjecture … at every power of two 2^n with n ≥ 3; at n = 1, 2 the maximum is 1 and 2, i.e. ⌊5·2^n/8⌋."
- **Convention.** B(x,y,z) is the set of the seven nonempty subset sums, "Repetitions among x, y, z are allowed". That is Long–Wagner's convention, and the same as the target's "a set of the form B_d(x_1, …, x_d)", which imposes no distinctness.
  - The record itself warns that under the stricter "seven distinct values" convention the 5/8 bound is false at order 8: (ℤ/8ℤ) \ {6} has seven elements. There it holds only asymptotically, and exactness at 512 and 1024 is open.
  - The target uses the non-distinct convention, so this caveat does not affect the verdict.
- **Caveats.** The paper says Theorem A is formalized in Lean 4.36.0 over Mathlib. It is unrefereed and pseudonymous, and the Lean was not rechecked here.
- **Date.** It came 7 days after the citing paper (Ranđelović, arXiv:2611.23559, November 17, 2026). It cites that paper, which proved a (2/3 − ε) bound and reduced the conjecture to odd density in (5/8, 2/3).

## c0260: Gastineau–Togni, (1²,2⁴) for subcubic graphs, and (1,2⁷) for cubic graphs

The target sentence has two parts: a conjecture (every subcubic graph is (1²,2⁴)-packing edge-colorable) and a question (is every cubic graph (1,2⁷)-packing edge-colorable?).

- **Verdict: PARTLY.**
  - The (1,2⁷) question is SETTLED-PROVED.
  - The (1²,2⁴) conjecture is SETTLED-PROVED for connected subcubic graphs with more than 70 vertices. It remains NOT SETTLED for graphs with a component on 70 or fewer vertices.
- **The flagged record, arXiv:2206.15046.** Liu, Santana and Short, "Every subcubic multigraph is (1,2⁷)-packing edge-colorable", only v1, June 30, 2022 (the citing paper cites a journal version). Rendered page 2: "Theorem 2. Every subcubic multigraph is (1,2⁷)-packing edge-colorable so that the 1-color only appears on edges whose endpoints are both 3-vertices."
  - This settles the question part positively, and more strongly: for subcubic multigraphs, not just cubic graphs.
  - It does not address (1²,2⁴). Its remark on page 2 restates that as Hocquard–Lajou–Lužar's conjecture.
- **For the (1²,2⁴) part: arXiv:2402.18353.** Xujun Liu and Gexin Yu, "On the (1²,2⁴)-packing edge-coloring of subcubic graphs", only v1, February 28, 2024. Rendered page 2:
  - "Theorem 3. Let G be a connected subcubic graph with more than 70 vertices. Then G has a (1²,2⁴)-edge-coloring."
  - "Remark 5. … We believe the proof can be extended to subcubic graphs with at most 70 vertices by adding a few more pages case analysis. However, we do not plan to include it here."
  - Since the coloring problem splits over components, the open remainder is exactly: every connected subcubic graph on at most 70 vertices is (1²,2⁴)-colorable. That is a finite but very large family.
- **Relation to the citing paper.** The citing paper (arXiv:2611.22254v2, rendered page 2) reports both results itself: "Liu, Santana, and Short [9] proved the sharp result that every subcubic multigraph is (1,2⁷)-packing edge-colorable. In the two-matching setting, Liu and Yu [10] established the conjectured (1²,2⁴) bound for every connected subcubic graph with more than 70 vertices." Both records predate it.
- **So the target sentence is historical.** Anything new here would have to be the ≤ 70-vertex case of (1²,2⁴), or a counterexample among those graphs.

## c0335: Stevanović–Ilić, the complete Δ-ary tree minimizes distance spectral radius among trees with maximum degree Δ

- **Verdict: NOT SETTLED by the flagged record.**
- **What the flagged record proves.** arXiv:2303.09742 (Yanna Wang and Bo Zhou, "A proof of a conjecture on the distance spectral radius", v1 March 17, 2023; Linear Algebra Appl. 2023) proves a different conjecture. Rendered pages 1 and 3:
  - "We determine the unique graph that maximizes the distance spectral radius over all cacti with fixed numbers of vertices and cycles, and thus prove a conjecture on the distance spectral radius of cacti in [S.S. Bose, M. Nath, S. Paul … (2012)]".
  - The conjecture is "Conjecture 1.1. [4, Conjecture 5.4] S(⌊k/2⌋, ⌈k/2⌉; n − 2k − 1) uniquely maximizes the distance spectral radius in C(n, k)".
  - It is about maximization over cacti. Stevanović–Ilić's paper appears only as reference [12] (for the path), and the text never mentions complete Δ-ary trees.
- **What the citing paper settles.** Li–Khan (arXiv:2610.34114, October 25, 2026) say in their abstract that they determine the unique minimizer only for 2Δ + 1 ≤ n ≤ Δ² + 1 with Δ ≥ 3, "a part proof of the conjecture". So the target remains open outside that range, as far as this check goes.
- **Not done here.** No further literature search was made for this target beyond the flagged record.

## c0397: Gessel–Lin–Zeng Conjecture 15, real-rootedness of A_{k,i}

- **Verdict: SETTLED-PROVED (claimed), by two independent records, both after the citing paper.**
- **Tang–Ding.** Ziyao Tang and Ming Ding, "A Computer-Assisted Proof of the Gessel–Lin–Zeng Conjecture", Zenodo concept 10.5281/zenodo.24627462.
  - Version 1.0.0 (record 24627463, Chinese manuscript and certificates) was created on November 28, 2026.
  - Version 1.2.0 (record 24660096, English preprint dated "29 November 2026", with Lean 4) was created on November 29–30, 2026.
  - Rendered page 1 of `GLZ-Preprint.pdf`: "Theorem 1.1. For every integer k ≥ 1 and 0 ≤ i ≤ k, the polynomial A^GLZ_{k,i} has a simple zero at the origin. All its remaining zeros are real and strictly negative."
  - Here A^GLZ_{k,i} = x·B_{k,i}(x), and B_{k,i} is the sum over |S| = i of the descent polynomials, which is the target's A_{k,i} (the citing paper removes the factor x). So it covers the target for every order and every i.
  - The method: analytic for N = 2k − i ≥ 400, plus certified interval and exact checks for the 40,199 polynomials with N < 400. The record says the Lean "verifies rational sign certificates in the finite range and establishes the spectral root counts used for higher orders". Unrefereed.
- **Xie.** Qihang Xie, "Resolution of the Gessel–Lin–Zeng Conjecture via a Master Sommerfeld–Watson Integral, Global Saddle-Point Geometry, and Rigorous Interval Certification", Zenodo 10.5281/zenodo.24703805 (record 24703806), created December 1, 2026.
  - Rendered page 1 claims more: for all k ≥ 1 and 0 ≤ i ≤ k, A_{k,i} has only simple, strictly negative real roots and strictly interlaces A_{k,i−1}.
  - It is analytic, with interval certification and no Lean. Unrefereed.
- **1337isnot1337/solved-conjectures issue #84** ("Gessel–Lin–Zeng conjecture", opened November 20, 2026, still open). It records research checkpoints and obstructions (a common-interlacer barrier and failure of naive bivariate stability). It says "the Gessel–Lin–Zeng conjecture remains open"; its last entry is November 24, 2026. It claims no solution.
- **Not the same conjecture.** Their `results/zhu-jacobi-stirling/` (committed November 21, 2026) disproves a different conjecture: Zhu's Hankel total positivity of generalized Jacobi–Stirling row polynomials, §5.2 of Zhu's paper. It does not bear on Conjecture 15.
- **Date.** The citing paper is Ma–Wang, arXiv:2610.03111v1 (October 2, 2026), which proved five infinite families. Both settling records came about two months later.

## c0526: Petersen–Zhuang Conjecture 6.1(c), γ-vector of the zig-zag Eulerian polynomial is the f-vector of a balanced complex

- **Verdict: SETTLED-PROVED (claimed), part (c).**
- **Record.** Wenle Shi and Lijie Wang, "Balanced Simplicial Complexes for the γ-Vectors of Zig-Zag Eulerian Polynomials", arXiv:2611.24720v1, November 18, 2026, 16:40 UTC (only version). Rendered pages 1–2:
  - "Theorem 1.2 ([5], Conjecture 6.1(c)). For every n ≥ 2, set m = ⌊(n − 2)/2⌋. There is an explicitly defined balanced simplicial complex Δ_n of dimension m − 1 such that f_{k−1}(Δ_n) = γ_{n,k} for 0 ≤ k ≤ m. Consequently, the γ-vector of U_n(t) satisfies the Frankl–Füredi–Kalai inequalities."
- **Match with the target.** Their U_n(t) = Z_n(t)/t with Z_n(t) = Σ t^{1+des(π)}. That is the target's h_D̃ = Z_D̃/t, with n = D̃. It is exactly part (c).
- **The other parts.**
  - The citing paper (arXiv:2611.22110v1, November 17, 2026, 02:51 UTC) itself settles parts (a) and (b), real-rootedness and log-concavity.
  - Shi–Wang also note that Alexandersson "has recently proved that U_n(t) has only simple negative roots".
- **Date.** About a day and a half after the citing paper. Unrefereed.

## Sources read, all on December 2, 2026

- **Zenodo.** Records were read through the Zenodo REST API (metadata and version lists). The files `main-subcubic.pdf`, `AI_WORKFLOW.md`, `GLZ-Preprint.pdf` and `xie-2026-glz-conjecture-resolution.pdf` were downloaded, and `paper.pdf` and `README.md` were extracted from the c0256 archive. Nothing from them was run.
- **arXiv.** PDFs of 2206.15046, 2402.18353, 2303.09742 and 2611.24720, abstract pages of all six citing papers, and the rendered page 2 of 2611.22254v2.
- **GitHub.** 1337isnot1337/solved-conjectures issue #84 and `results/zhu-jacobi-stirling/README.md`, read through the GitHub API.
