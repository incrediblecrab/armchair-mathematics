# A cluster monomial of type A₇ that is not log-concave

**Witness:** Type A₇: the decagon with initial triangulation (a, b, c, d, e, f, z) = (p₀₄, p₁₃, p₁₄, p₆₈, p₀₆, p₀₈, p₀₅), boundary edges 1, coefficient-free. The cluster monomial M = p₂₉ · p₃₇¹⁴ (the diagonals 29 and 37 do not cross) has the coordinate slice [a⁻⁶ b⁷ c⁻⁸ d⁻¹⁴ e¹³ f⁰] M = 189189 z⁻⁹ + 93522 z⁻⁸ + 48048 z⁻⁷. Since 93522² − 189189 · 48048 = −343,788,588 < 0, M is not log-concave in this initial seed.

**In plain words:** A cluster algebra is built from an initial list of variables by repeatedly replacing one variable with a ratio of two monomials. Every variable produced this way is a Laurent polynomial in the initial ones, with positive coefficients. In type A, the variables correspond to the diagonals of a polygon. A cluster monomial is a product of powers of variables that can appear together. Zhichao Chen conjectured that for type A_n with n ≥ 4, every cluster monomial is log-concave along each coordinate: in each row of its coefficients, the square of every entry is at least the product of its two neighbours. Unimodality was part of the same conjecture. In a decagon (type A₇), with a non-fan initial triangulation, the monomial p₂₉ · p₃₇¹⁴ has a row 189189, 93522, 48048, and 93522² is smaller than 189189 · 48048. Lean checks this in full, from the definition of a cluster algebra by mutation.

## The statement

**Zhichao Chen,** *Log-concavity and unimodality of cluster monomials of type A₃*, [arXiv:2601.21496](https://arxiv.org/abs/2601.21496) (version 1, January 29, 2026; version 4, May 13, 2026). Read from the rendered pages of version 1:

- Page 4, §2.1: a seed is (x, B), with x an n-tuple of algebraically independent generators of the rational function field ℱ in n variables over ℚ. Mutation μ_k is (2.1): x′_k = x_k⁻¹(∏_j x_j^{[b_jk]₊} + ∏_j x_j^{[−b_jk]₊}), x′_i = x_i (i ≠ k), together with (2.2) for B.
  - The printed (2.2) reads b′_ij = ½(b_ik|b_kj| + |b_ik|b_kj) for i, j ≠ k, without the term b_ij.
  - That is a misprint in version 1 only: the same page states that μ_k is an involution, citing Nakanishi [Nak23], and that fails without the term. Versions 2 to 4 print the correct rule, with the term b_ij.
  - We use the Fomin–Zelevinsky rule b′_ij = b_ij + ½(|b_ik| b_kj + b_ik |b_kj|).
- Page 5: "for an arbitrary fixed vertex t₀ ∈ 𝕋_n, we call the seed (x_{t₀}, B_{t₀}) initial seed". Definition 2.4: "A cluster monomial is a product of nonnegative powers of cluster variables which all belong to a same cluster."
- Page 7, Definition 3.1: a nonzero Laurent polynomial with nonnegative coefficients a_{i₁…i_m} is log-concave if a²_{…,i_j,…} ⩾ a_{…,i_j−1,…} a_{…,i_j+1,…} for every j, with zeros outside the support.
- Page 9, Definition 3.5: "For a coefficient-free cluster algebra 𝒜, a cluster monomial is called log-concave (unimodal) if it is log-concave (unimodal) as a Laurent polynomial with respect to the initial cluster x."
- Page 22: "**Conjecture 5.11.** *We conjecture that the following two statements hold. (1) The cluster monomials of type A_n with n ⩾ 4 are log-concave and unimodal. (2) The strongly isomorphism of cluster algebras keeps the log-concavity and unimodality of cluster monomials of type A_n with n ⩾ 4. Namely, the log-concavity and the unimodality of cluster monomials are independent of the choice of the initial seed.*"

**The citing paper.** Zhichao Chen, *Log-concavity and unimodality of cluster monomials in fan coordinates of type A_n*, [arXiv:2610.09312v3](https://arxiv.org/abs/2610.09312v3).
- It restates the conjecture as Conjecture 1.1(1), with the same coefficientwise convention.
- §2.2 defines type A_n as mutation-equivalence to the exchange matrix of a path.
- Its Theorem 1.3 proves log-concavity in fan coordinates.
- On rendered page 23 it says "A positive answer to Question 8.2, together with Theorem 1.3, would prove part (1) of Conjecture 1.1 for every initial seed". So the conjecture is meant for every initial seed.
- Conjecture 3.10 of 2601.21496, credited to Chen, Huang and Sun ([CHS24], Conjecture 5.5), is the earlier log-concavity conjecture for n ≥ 3.
- Version 1 of 2610.09312 (October 7, 2026, page 3) said "Thus, Theorem 1.3 proves the conjecture in [CHS26, Conjecture 5.5] and part (1) of Conjecture 1.1 for fan initial triangulations". Version 3 (November 11, 2026) drops the claim about [CHS26, Conjecture 5.5] and keeps only part (1) for fan initial triangulations.

## The counterexample

- **The algebra.** A decagon with boundary edges set to 1 gives the coefficient-free cluster algebra of type A₇. The initial triangulation (a, b, c, d, e, f, z) = (p₀₄, p₁₃, p₁₄, p₆₈, p₀₆, p₀₈, p₀₅) is not a fan: 06, 68 and 08 bound an internal triangle.
- **The seed.** In Chen's terms, the initial seed is (x, B₀), with B₀ the exchange matrix of this triangulation. One mutation, at d, takes B₀ to the exchange matrix of a path, so the algebra is of type A₇.
- **The cluster monomial.** Mutating at c, a, b, z, e, c, d, f (directions 2, 0, 1, 6, 4, 2, 3, 5) reaches the cluster (p₃₅, p₀₂, p₂₈, p₃₇, p₃₈, p₂₉, p₃₆). So M = p₂₉ · p₃₇¹⁴ is a cluster monomial. Its Laurent polynomials:
  - p₃₇ has 12 terms and p₂₉ has 14, all with coefficient 1;
  - M has 342,804 terms;
  - in the slice above, a² < (left)(right) at z⁻⁸.
- **Further violations.** M has 127 coordinate violations in all.
- **The same M in a fan seed.** In the fan triangulation at vertex 0, M is log-concave. As Chen's Theorem 1.3 predicts, its expansion there has only 2,856 terms, and every coordinate slice has at most two nonzero terms.
- **Seed independence.** Log-concavity of a cluster monomial depends on the initial seed, so Conjecture 5.11(2) also fails, and the citing paper's Question 8.2 has a negative answer.
- **Unimodality is not refuted.** The exhibited slice 189189, 93522, 48048 is unimodal.

## How it was checked

`src/final_check.py` uses only the Python standard library. It runs in about 8 seconds within the 300-second sandbox on GitHub Actions.

- **Route A (polygon model).** It computes all 35 diagonals from the initial triangulation by Ptolemy flips with exact Laurent division, and the full product M. That gives the slice, 342,804 terms and 127 violations.
- **Route B (seed mutation, no polygon).** It mutates (x, B₀) at 2, 0, 1, 6, 4, 2, 3, 5 with the Fomin–Zelevinsky formulas, and checks at every step that new × old equals the exchange binomial. The results agree with route A. The three slice coefficients are recomputed by enumerating the multiplicities of the 12 terms of p₃₇ (multinomial counts), without forming the product.
- **Controls.**
  - B₀ is skew-symmetric, and one mutation gives a path.
  - Every cluster variable is log-concave in this seed, as CHS24, Theorem 4.2, says.
  - M is log-concave in the fan seed, as Theorem 1.3 of the citing paper says.
  - The slice is unimodal.
- **Planted defects.**
  - A perturbed p₃₇ fails its exchange relation.
  - Deleting one interior coefficient of M adds a violation that the checker reports.
  - With the middle value raised to 95343 (above √(189189 · 48048) ≈ 95342.3), the slice would be log-concave.

Gate output on GitHub Actions (December 2, 2026): 19 of 19 checks passed.

## Lean

`lean/` is a Lake project on the repository's pin (Lean v4.33.1, Mathlib 0df444a360ea). It is a full disproof from the definition of a cluster algebra by seed mutation. Mathlib has no cluster algebras, so they are defined here. The polygon model is not used anywhere.

**The statement.** `ChenCluster/Statement.lean`:
- `Fn n` is the rational function field ℚ(x₁, …, xₙ).
- `matMut` and `varMut` are matrix and cluster mutation, (2.1) with the Fomin–Zelevinsky rule for B.
- `mutSeq` applies mutations along a sequence. The initial cluster is (x₁, …, xₙ).
- `IsTypeA B` says some mutation sequence takes B to the exchange matrix of a path, under some labelling.
- `clusterMonomial B l a` is ∏ y_i^{a_i} for the cluster y reached along l.
- `IsLaurentExpansion` says M = Σ_α c_α x^α, with c finitely supported on ℤⁿ.
- `LogConcave` is Definition 3.1.
- `Conjecture511 U` says: for every n ≥ 4, every skew-symmetric B of type A_n, and every cluster monomial, the monomial is log-concave and satisfies `U`. Here `U` is any predicate standing for unimodality.

**The proof.**
- `ChenCluster/Laurent.lean` is a library of Laurent polynomials as lists, with exponents as lists of seven integers. It proves that `ev` into ℱ respects products and powers, and that lists with equal coefficients have equal value. A list with positive coefficients is nonzero in ℱ, by clearing denominators and evaluating at 1. The coefficient of a product is a convolution, and the truncated power `truncPow` is exact inside its boxes (`truncPow_spec`).
- `ChenCluster/Unique.lean` proves that Laurent expansions are unique (`expansion_unique`, drafted with GPT-6.2 Astra and checked here). So log-concavity over all expansions is log-concavity of *the* expansion (`laurentLogConcave_iff`).
- `ChenCluster/Disproof.lean` carries the certificate:
  - B₀, and for each of the eight mutations the new cluster variable as a Laurent list. The kernel checks new × old = the exchange binomial (`allOK0`, `run_spec`). So the mutated cluster has p₃₇ and p₂₉ in positions 3 and 5.
  - `M0_eq`: x₃¹⁴ x₅ is `ev` of the formal product L29 · L37¹⁴, which is never expanded.
  - `c0_at`: three coefficients of that product are computed through boxes. At most 108 terms per level are kept, out of 87,788 in L37¹⁴.
  - `not_laurentLogConcave_M0`: since 189189 · 48048 > 93522², the expansion is not log-concave.
  - `typeA_B0`: one mutation of B₀, at 3, gives a path.
  - `not_conjecture511`: `¬ Conjecture511 U` for every `U`.

No `native_decide`, `sorry` or new axiom is used. `ChenCluster/Audit.lean` fails the build otherwise. Its output on GitHub Actions (December 2, 2026), compiling the five modules as one file in the repository's Lean sandbox:

```
ChenCluster.run_spec depends on: [propext, Classical.choice, Quot.sound]
ChenCluster.allOK0 depends on: [propext, Quot.sound]
ChenCluster.M0_eq depends on: [propext, Classical.choice, Quot.sound]
ChenCluster.truncPow_spec depends on: [propext, Classical.choice, Quot.sound]
ChenCluster.c0_at depends on: [propext, Classical.choice, Quot.sound]
ChenCluster.expansion_unique depends on: [propext, Classical.choice, Quot.sound]
ChenCluster.not_laurentLogConcave_M0 depends on: [propext, Classical.choice, Quot.sound]
ChenCluster.typeA_B0 depends on: [propext, Classical.choice, Quot.sound]
ChenCluster.not_conjecture511 depends on: [propext, Classical.choice, Quot.sound]
```

Planted defects: the same file with the middle coefficient claimed as 95343 fails in the kernel, and a `sorry` theorem fails the audit (exit 1).

**What the formal statement fixes.**
- The initial cluster is the coordinate variables of ℱ. Any initial seed of a cluster algebra is of this form after an isomorphism of fields.
- B ranges over all skew-symmetric matrices of type A_n.
- The conjecture's (2) and its unimodality clause are not formalised.

## What is not claimed

- **Unimodality is not refuted.** The exhibited slice is unimodal. The formal statement treats unimodality as an arbitrary predicate, so a log-concavity failure refutes the conjunction however unimodality is defined.
- **Cluster variables.** In this seed every cluster variable, as opposed to cluster monomial, is log-concave, consistent with Chen–Huang–Sun's theorem.
- **Smaller witnesses.** An exploratory search found no failing monomial u^a v^b in type A₄ up to total degree 12, or in type A₅ up to degree 10, over every initial triangulation up to symmetry. That search is not part of the gate. The least degree, type and seed of a failure are not known. A₆ and the other seeds of A₇ were not searched to completion.
- This is unrefereed, and has not been seen by the author or by a specialist.

## Provenance

Found autonomously by the frozen version-2 pipeline (run `targets/c0120-r1/` in `results/cited-open-conjectures/` on the `cited-open-conjectures` branch), given only the citing paper (arXiv:2610.09312v3) and the label "Conjecture 1.1(1)". There was no human correction. The run's `statement.md` is byte-identical to the base `targets/c0120/statement.md`, the statement extracted from the citing paper, and no `statement-corrected.md` exists for c0120. The result was then checked by hand.

## Prior work checked (December 2, 2026)

- **arXiv.** 2601.21496 is at version 4, and 2610.09312 at version 3. Both state the conjecture as open.
- **GitHub.**
  - Issue [the-omega-institute/trureturing#34246](https://github.com/the-omega-institute/trureturing/issues/34246) ("Preregister: Chen Question 8.2 on seed independence in type A", November 25, 2026) is open. It reports probing types A₄, A₅ and A₆ up to total monomial degree 4, with "no seed disagreement". Our witness is in type A₇ at degree 15.
  - The hand check searched issues and code in open-math-agents, 1337isnot1337/solved-conjectures, sparklesviii23, kolinhuang0427, s66lem, Javiops/conjeturas-resultados and mxym/math, and found nothing.
- **lefttosolve.** lefttosolve.com returns 404 for both papers.
- **Zenodo and DataCite** list only the two papers.
- **A related but different notion.** Kang, Lee and Lim ([arXiv:2508.04396](https://arxiv.org/abs/2508.04396)) and Tilèpe ([arXiv:2611.14506](https://arxiv.org/abs/2611.14506)) study log-concavity and unimodality of one-variable specialisations of cluster expansions for surfaces. Tilèpe gives annular counterexamples. That is not Chen's coordinatewise multivariate log-concavity of type A cluster monomials. Neither paper's text contains the arXiv ids 2408.03792 or 2601.21496.
- **The earlier conjecture.** Chen–Huang–Sun, [arXiv:2408.03792](https://arxiv.org/abs/2408.03792) (version 2), states the n ≥ 3 version (their Conjecture 5.5). It is published as Zhichao Chen, Guanhua Huang and Zhe Sun, *Log-concavity of cluster algebras of type A_n*, Nagoya Math. J. 261 (2026) e28 ([doi:10.1017/nmj.2026.10110](https://doi.org/10.1017/nmj.2026.10110)); the published text was not read. An arXiv abstract search on log-concavity and cluster algebras found no refutation.

## Credit

Conjecture 5.11 and the definitions are due to Zhichao Chen; the earlier conjecture for n ≥ 3 is Chen, Huang and Sun's. The witness was found by an automated search and checked by hand; not refereed.
