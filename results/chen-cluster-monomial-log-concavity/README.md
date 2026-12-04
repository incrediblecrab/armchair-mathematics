# Cluster monomials of type A₇ that are not log-concave and not unimodal

**Witness:** Type A₇: a decagon, boundary edges 1, coefficient-free.
- **Not log-concave.** In the initial triangulation (a, b, c, d, e, f, z) = (p₀₄, p₁₃, p₁₄, p₆₈, p₀₆, p₀₈, p₀₅), the cluster monomial M = p₂₉ · p₃₇¹⁴ has the coordinate slice [a⁻⁶ b⁷ c⁻⁸ d⁻¹⁴ e¹³ f⁰] M = 189189 z⁻⁹ + 93522 z⁻⁸ + 48048 z⁻⁷. Since 93522² − 189189 · 48048 = −343,788,588 < 0, M is not log-concave in this initial seed.
- **Not unimodal, and seed-dependent.** In the initial triangulation (a, b, c, z, d, e, f) = (p₀₂, p₂₄, p₀₄, p₀₅, p₅₇, p₇₉, p₅₉), the cluster monomial M₂ = p₃₆ · p₁₈¹⁹ has the slice [a⁻¹¹ b⁸ c⁻⁹ d⁴ e⁻¹⁹ f³] M₂ = C(27 z⁻⁹ + 26 z⁻⁸ + 27 z⁻⁷), with C = 5,370,856,920 and zeros on both sides (Lean proves the three coefficients; the zeros at z⁻¹⁰ and z⁻⁶ are from the gate and an independent hand derivation). It falls and then rises, so it is neither unimodal nor log-concave.
  - The seed {13, 36, 68, 18, 16, 35, 08} belongs to the same cluster algebra.
  - In it, M₂ is the single monomial x₃₆ x₁₈¹⁹, which is log-concave and unimodal.

**Not unimodal already in type A₅:** an octagon, boundary edges 1, coefficient-free. In the initial triangulation (a, b, c, d, e) = (p₀₄, p₁₃, p₁₄, p₄₆, p₀₆), the cluster monomial M₃ = p₂₇² · p₃₅²⁰⁰⁰ has the slice [a⁻¹⁸²⁰ b⁹⁸ d⁻¹⁹⁰⁰ e¹⁸¹⁸] M₃ = K(1377/1334 · c⁻¹⁰² + c⁻¹⁰¹ + 17084441/16572282 · c⁻¹⁰⁰ + …), with K = 202 · C(2001, 100) · C(1901, 1820), a number of 318 digits. It falls by about 3% and then rises, so it is not unimodal.

**In plain words:** A cluster algebra is built from an initial list of variables by repeatedly replacing one variable with a ratio of two monomials. Every variable produced this way is a Laurent polynomial in the initial ones, with positive coefficients. In type A, the variables correspond to the diagonals of a polygon. A cluster monomial is a product of powers of variables that can appear together.

Zhichao Chen conjectured that for type A_n with n ≥ 4, every cluster monomial is log-concave and unimodal along each coordinate, whichever cluster is chosen as initial cluster. Log-concave means the square of every coefficient is at least the product of its two neighbours; unimodal means each row rises and then falls. He also conjectured that these properties do not depend on the initial cluster. In a decagon (type A₇) all three claims fail:
- p₂₉ · p₃₇¹⁴ has a row 189189, 93522, 48048, which is not log-concave.
- p₃₆ · p₁₈¹⁹ has a row proportional to 27, 26, 27, which dips in the middle, so it is not unimodal.
- That same monomial is a single term, hence log-concave and unimodal, when another cluster of the same algebra is chosen as initial cluster.

Unimodality fails already in an octagon (type A₅): p₂₇² · p₃₅²⁰⁰⁰ has a row with three consecutive entries proportional to 1.032, 1, 1.031.

Lean checks all of this in full, from the definition of a cluster algebra by mutation.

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
- Rendered page 3: "Conjecture 1.1 ([CHS26, Conjecture 5.5], [Che26, Conjecture 5.11]). Let n ≥ 4. (1) Cluster monomials of type A_n are log-concave and unimodal. (2) For each cluster monomial of type A_n, these properties are independent of the choice of the initial seed."
- Rendered page 23, Question 8.2: "Let n ≥ 4 and M be an arbitrary cluster monomial of type A_n. Are log-concavity and unimodality of its Laurent expansion independent of the choice of initial seed?" The same page explains what is compared: "we fix a cluster monomial M and compare its Laurent expansions in different initial clusters of the same algebra."
- Rendered page 9, Definition 3.7: "We call f unimodal if, for every nonzero coordinate slice a = {a_q}_{q∈ℤ}, we can choose an integer q₀ such that a_q ≤ a_{q+1} (q < q₀), a_q ≥ a_{q+1} (q ≥ q₀). Note that we choose q₀ after fixing the other exponents. Thus, different slices may have different modes."
- In 2601.21496v4, (3.3) on page 8 states unimodality with the quantifier "there exists l_j ⩽ k_j ⩽ n_j" placed before "for any i₁, …, i_{j−1}, i_{j+1}, …, i_m". That could be read as one mode per direction, which is stronger. The slice of M₂ has no mode at all, so it fails under either reading.
- Conjecture 3.10 of 2601.21496, credited to Chen, Huang and Sun ([CHS24], Conjecture 5.5), is the earlier log-concavity conjecture for n ≥ 3.
- Just before it, Remark 3.9 of 2601.21496 (version 1, pages 9 and 10) notes that "the product of two log-concave Laurent polynomials is not necessarily log-concave", with an example of two log-concave Laurent polynomials in two variables whose product is not log-concave, and concludes that "it seems not enough to directly get the log-concavity of cluster monomials of type A_n by Theorem 3.7" (log-concavity of the cluster variables of type A_n). The first witness is this effect inside one cluster: p₂₉ and p₃₇ are log-concave in that seed, and p₂₉ · p₃₇¹⁴ is not.
- Version history of 2610.09312:
  - Version 1 (October 7, 2026) is by Zhichao Chen and Zhe Sun. Page 3 said "Thus, Theorem 1.3 proves the conjecture in [CHS26, Conjecture 5.5] and part (1) of Conjecture 1.1 for fan initial triangulations". Page 25 stated seed independence as "Conjecture 8.2 ([Che26, Conjecture 5.11(2)])".
  - Version 2 (November 5, 2026) is by Chen alone. It drops the claim that Theorem 1.3 proves [CHS26, Conjecture 5.5] and keeps only part (1) of Conjecture 1.1 for fan initial triangulations; Conjecture 1.1 is still headed "[CHS26, Conjecture 5.5]". Seed independence becomes Question 8.2 (page 23).
  - Version 3 (November 11, 2026) keeps the wording of version 2 on both points.

## The counterexample

- **The algebra.** A decagon with boundary edges set to 1 gives the coefficient-free cluster algebra of type A₇. The initial triangulation (a, b, c, d, e, f, z) = (p₀₄, p₁₃, p₁₄, p₆₈, p₀₆, p₀₈, p₀₅) is not a fan: 06, 68 and 08 bound an internal triangle.
- **The seed.** In Chen's terms, the initial seed is (x, B₀), with B₀ the exchange matrix of this triangulation. One mutation, at d, takes B₀ to the exchange matrix of a path, so the algebra is of type A₇.
- **The cluster monomial.** Mutating at c, a, b, z, e, c, d, f (directions 2, 0, 1, 6, 4, 2, 3, 5) reaches the cluster (p₃₅, p₀₂, p₂₈, p₃₇, p₃₈, p₂₉, p₃₆). So M = p₂₉ · p₃₇¹⁴ is a cluster monomial. Its Laurent polynomials:
  - p₃₇ has 12 terms and p₂₉ has 14, all with coefficient 1;
  - M has 342,804 terms;
  - in the slice above, a² < (left)(right) at z⁻⁸.
- **Further violations.** M has 127 coordinate violations in all.
- **The same M in a fan seed.** In the fan triangulation at vertex 0, M is log-concave. As Chen's Theorem 1.3 predicts, its expansion there has only 2,856 terms, and every coordinate slice has at most two nonzero terms.
- **The slice of M is unimodal.** 189189, 93522, 48048 is decreasing, so this witness refutes only log-concavity.

**The second witness, M₂ = p₃₆ · p₁₈¹⁹ (run c0121-r2).**
- **The failing seed.** Take the triangulation (a, b, c, z, d, e, f) = (p₀₂, p₂₄, p₀₄, p₀₅, p₅₇, p₇₉, p₅₉), with exchange matrix B_fail. It is not a fan: no vertex lies on all seven diagonals. Two mutations, at a and d, take B_fail to the exchange matrix of a path.
- **The comparison seed.** Mutating at 0, 1, 2, 0, 5, 4, 6, 3, 5, 2 reaches (p₃₅, p₁₃, p₃₆, p₁₈, p₆₈, p₁₆, p₀₈), with exchange matrix B_comp, so M₂ = x₂ x₃¹⁹ is a cluster monomial. Mutating back along the reversed sequence returns to the failing seed. So both seeds belong to one cluster algebra.
- **The failing slice.** In the failing seed, p₁₈ and p₃₆ have 11 terms each, and M₂ has 1,050,198 terms. The slice in z at a⁻¹¹ b⁸ c⁻⁹ d⁴ e⁻¹⁹ f³ is 0, 27C, 26C, 27C, 0 (C = 5,370,856,920).
  - At z⁻⁸, (26C)² − (27C)(27C) = −53C² < 0.
  - The slice strictly falls and then strictly rises, so no q₀ satisfies Definition 3.7.
  - Exactly 3 of M₂'s coordinate slices in this seed are not unimodal, all in direction z.
- **The comparison slice.** In the comparison seed, M₂ is the single monomial x₂ x₃¹⁹. Every nonzero slice has one term, so it is log-concave and unimodal.
- **What this refutes.**
  - The unimodality half of Conjecture 5.11(1) (Conjecture 1.1(1)), which the first witness leaves open.
  - Conjecture 5.11(2) (Conjecture 1.1(2), Question 8.2), for log-concavity and for unimodality separately.
  - The first witness already showed seed dependence for log-concavity, but only by computation in a fan seed. Here it is proved in Lean.

## Unimodality fails already in type A₅ (run f019-r1, December 4, 2026)

The third witness was found by GPT-6.2 Astra in run f019-r1, and checked by hand in hand check E16.

- **The seed.** An octagon (vertices 0 to 7, boundary edges 1, coefficient-free) with the initial triangulation (a, b, c, d, e) = (p₀₄, p₁₃, p₁₄, p₄₆, p₀₆). It is not a fan: 04, 46 and 06 bound an internal triangle. One mutation, at d, gives the exchange matrix of the path b – c – a – d – e, so the algebra is of type A₅.
- **The cluster monomial.** Mutating at a, c, d, b, e, a (the flips 04 → 16, 14 → 36, 46 → 35, 13 → 26, 06 → 17, 16 → 27) reaches the cluster (p₂₇, p₂₆, p₃₆, p₃₅, p₁₇), so M₃ = p₂₇² · p₃₅²⁰⁰⁰ is a cluster monomial. In the initial cluster:
  - p₃₅ = b/c + 1/d + e/(ad) + 1/(ac);
  - p₂₇ = ((a + d)(1 + ab + c) + ce(1 + c))/(abce), which has eight terms, each with coefficient 1.
- **The slice.** Fix the exponents of (a, b, d, e) at (−1820, 98, −1900, 1818). The coefficients of M₃ at c⁻¹⁰², c⁻¹⁰¹ and c⁻¹⁰⁰ are K · 1377/1334, K and K · 17084441/16572282, with K = 202 · C(2001, 100) · C(1901, 1820), a number of 318 digits.
  - The row falls by about 3% and then rises by about 3%, so no q₀ satisfies Definition 3.7, and M₃ is not unimodal.
  - At c⁻¹⁰¹ the square of the middle entry is below the product of its neighbours, so M₃ is not log-concave either.
- **How the coefficients are computed.** The four exponent vectors of p₃₅ are linearly independent. So, for each of the 64 ordered pairs of terms of p₂₇, at most one term of the multinomial expansion of p₃₅²⁰⁰⁰ reaches a given exponent. Each coefficient is therefore a sum of at most 64 multinomial coefficients (4, 14 and 15 of them are nonzero at c⁻¹⁰², c⁻¹⁰¹ and c⁻¹⁰⁰, by our recomputation).
- **The rest of the row.** The row has five nonzero entries, at c⁻¹⁰² to c⁻⁹⁸; the last two are K · 910/4141 and K · 827645/8286141. Lean proves the first three. The other two, and the zeros outside, are from the run, from hand check E16 and from our own recomputation on GitHub Actions, which also matched the formula against the full expansion of p₂₇² · p₃₅^m for m = 3 and m = 6. That recomputation is not part of the gate and not in Lean.
- **What this changes.**
  - Unimodality fails in rank 5, not only in rank 7. Rank 3 is proved (Theorem 5.1 of arXiv:2601.21496), so the least rank where unimodality fails is now 4 or 5.
  - Rank 4 is open. Our search in type A₄ (hand check E7: all four seed classes up to symmetry, pure powers and products of up to three compatible non-initial diagonals, the powered one with exponent up to 60 and the others up to 3) found no failure, which is evidence and not a proof.
  - The least exponent is not known. By full expansion, p₂₇² · p₃₅^m has no non-unimodal slice for m ≤ 144, and p₂₇ · p₃₅^m none for m ≤ 173; both scans stopped at their time budget. For this pair the least exponent lies between 145 and 2000.
  - The margin is small: the dip is about 3% (1377/1334 ≈ 1.032 and 17084441/16572282 ≈ 1.031).
  - In the same seed, log-concavity already fails at p₂₇ · p₃₅²⁴ (hand check E6), but that row is decreasing, hence unimodal. That witness is not in Lean.

## How it was checked

`src/final_check.py` uses only the Python standard library. It runs in about 50 seconds within the 300-second sandbox on GitHub Actions.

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

- **The second witness.**
  - *Route A.* It computes all 35 diagonals from the failing seed by Ptolemy flips. Then it forms the full product M₂ (1,050,198 terms), which gives the slice 0, 27C, 26C, 27C, 0. Of the coordinate slices, exactly 3 are not unimodal, all in direction z.
  - *Route B.* Seed mutation from the failing seed along 0, 1, 2, 0, 5, 4, 6, 3, 5, 2 reaches the comparison seed, with x₂ = p₃₆ and x₃ = p₁₈. From the comparison seed the reversed sequence returns to the failing seed, with the same matrix. The three slice values are recomputed by multinomial enumeration over the terms of p₁₈.
  - *The comparison seed.* There M₂ is the single monomial x₂ x₃¹⁹.
  - *Planted sequences.* The unimodality test rejects (2, 1, 2) and (1, 0, 1), and accepts (1, 3, 3, 2) and (5).

Gate output on GitHub Actions: 19 of 19 checks passed on December 2, 2026, and 30 of 30 with the second witness on December 3, 2026.

## Lean

`lean/` is a Lake project on the repository's pin (Lean v4.36.0, Mathlib fc4f59e577fe). It is a full disproof from the definition of a cluster algebra by seed mutation. Mathlib has no cluster algebras, so they are defined here. The polygon model is not used anywhere.

**The statement.** `ChenCluster/Statement.lean`:
- `Fn n` is the rational function field ℚ(x₁, …, xₙ).
- `matMut` and `varMut` are matrix and cluster mutation, (2.1) with the Fomin–Zelevinsky rule for B.
- `mutSeq` applies mutations along a sequence. The initial cluster is (x₁, …, xₙ).
- `IsTypeA B` says some mutation sequence takes B to the exchange matrix of a path, under some labelling.
- `clusterMonomial B l a` is ∏ y_i^{a_i} for the cluster y reached along l.
- `IsLaurentExpansion` says M = Σ_α c_α x^α, with c finitely supported on ℤⁿ.
- `LogConcave` is Definition 3.1.
- `Conjecture511 U` says: for every n ≥ 4, every skew-symmetric B of type A_n, and every cluster monomial, the monomial is log-concave and satisfies `U`. `not_conjecture511` refutes it for every `U`. `Conjecture511U` is the instance with `U` = unimodality (Definition 3.7), which `not_conjecture511U` refutes through unimodality alone.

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

**The second witness and seed dependence (December 3, 2026).**
- `ChenCluster/Unimodal.lean` defines `Unimodal` (Definition 3.7: every nonzero coordinate slice has a mode q₀, chosen per slice) and `LaurentUnimodal`. It sets `Conjecture511U := Conjecture511 (fun _ M => LaurentUnimodal M)`, so unimodality is no longer an arbitrary predicate. It also proves that a slice that falls and then rises has no mode (`not_unimodal_of_dip`), and that a single Laurent monomial is log-concave and unimodal.
- `ChenCluster/SeedStatement.lean` defines Laurent expansions in an arbitrary cluster y (`IsExpansionIn`), with `LogConcaveIn` and `UnimodalIn`. For the initial cluster these are `LaurentLogConcave` and `LaurentUnimodal` (`logConcaveIn_initCluster`, by `Iff.rfl`). `SeedIndependence` is Conjecture 5.11(2): for every n ≥ 4, every skew-symmetric B of type A_n, every cluster monomial and every seed reached from (x, B) by mutation, the property holds in x exactly when it holds in that seed's cluster.
- `ChenCluster/LaurentAt.lean` evaluates Laurent lists at a cluster of nonzero elements. Its `back_step` reads an exchange relation backwards: if σ′ = μ_k(σ) and the variables of σ′ are known in y-coordinates, a certified list gives σ_k in y-coordinates.
- `ChenCluster/TruncW.lean` is a faster exact truncation, `truncFrom`. It merges sorted lists linearly (`mergeAdd`), and keeps, at each level, only exponents within bounds on 11 linear functionals (the coordinates, b+c, a+b, a−z and a+c). It can resume from a stored list for an intermediate level, so a long power is checked in stages. `truncFrom_spec` carries exactness within the bounds from one stage to the next.
- `ChenCluster/Witness2.lean` holds the data and proofs.
  - *The failing seed as initial seed.* The kernel checks the ten mutations to the comparison seed (`allOKU`). It computes the truncated power p₁₈¹⁹ in five stages, against stored levels 4, 8, 12, 16 and 19 (`st1` to `st5`; at most 324 terms per level, 7 at the top), and checks that the bounds of each level follow from the one below (`pc1` to `pc5`). `ex19` makes the top level exact. It never forms the full product.
    - `cU_at` gives the slice coefficients 27C, 26C, 27C.
    - `not_unimodal_cU` and `not_logConcave_cU` show the slice is neither unimodal nor log-concave.
    - `not_conjecture511U` refutes the unimodality half of Conjecture 5.11(1).
  - *The comparison seed as initial seed.*
    - `MS = clusterMonomial Bcomp [] aU` is x₂ x₃¹⁹. By `expansion_unique` its only Laurent expansion is the single monomial, so it is log-concave and unimodal (`logConcaveIn_comp`, `unimodalIn_comp`).
    - The kernel checks the ten mutations to the failing seed y (`allOKS`) and that every variable along the way is a positive Laurent list, hence nonzero (`posAll_ok`).
    - `back_chain` then reads the same exchange relations backwards. That gives x₂ and x₃ as Laurent lists in y (`L_comp`), so the expansion of MS in y is the product above (`MS_expansion_y`), and it is neither log-concave nor unimodal.
  - `not_seedIndependence` concludes `¬ SeedIndependence`; `seed_dependence_logConcave` and `seed_dependence_unimodal` state the two properties separately.

**Type A₅ (December 4, 2026).** `ChenCluster/RankFive.lean` uses the same definitions (`Statement.lean`, `Unimodal.lean`), in ℱ = ℚ(x₀, …, x₄). The Laurent lists of `Laurent.lean` are for seven variables, so this module works in ℱ directly.
- *The seed and the mutations.* `B5` is the exchange matrix of (p₀₄, p₁₃, p₁₄, p₄₆, p₀₆); `skew_B5` and `typeA_B5` (one mutation, at 3, gives a path) are checked by the kernel. The six mutations 0, 2, 3, 1, 4, 0 are certified one at a time (`step1` to `step6`). Each step checks that the new variable times the old one is the exchange binomial of the current matrix, as an identity in ℱ, and the kernel checks each new matrix against `matMut` (`mB1` to `mB6`). So `run5` gives the cluster (p₂₇, p₂₆, p₃₆, p₃₅, p₁₇), and `M5_eq` says x₀² x₃²⁰⁰⁰ = p₂₇² p₃₅²⁰⁰⁰.
- *The expansion.* `p35_eq` and `p27_eq` write p₃₅ and p₂₇ as sums of Laurent monomials. By Mathlib's multinomial theorem (`Finset.sum_pow_eq_sum_piAntidiag`), `c5` is the sum, over the 64 ordered pairs of terms of p₂₇ and over all exponent vectors k of the four terms of p₃₅ with total 2000, of the single Laurent monomials with coefficient the multinomial coefficient of k. `c5_expansion` proves that it is a Laurent expansion of M. It is never multiplied out.
- *One coefficient.* `collapse` and `inner_apply` show, for every m and every shift, that at most one k reaches a given exponent: it is forced by a linear solve. So `c5_apply` writes each coefficient as a computable sum of 64 terms, each a multinomial coefficient or 0.
- *The three values.* The kernel evaluates them exactly (`value102`, `value101`, `value100`): with K = `K5` (= 202 · C(2001, 100) · C(1901, 1820), `K5_eq`), 1334 · c(−102) = 1377 · K, c(−101) = K and 16572282 · c(−100) = 17084441 · K. The exponent 2000 enters only through `c5 := cM 2000`; the lemmas about the expansion are proved for every m, so the kernel is never asked to unfold the 1.3 · 10⁹ terms of the multinomial expansion.
- *The conclusion.* `not_unimodal_c5` and `not_logConcave_c5` show the slice has no mode and is not log-concave at c⁻¹⁰¹. By `laurentUnimodal_iff` (which uses `expansion_unique`), `not_laurentUnimodal_M5` and `not_laurentLogConcave_M5` hold for M itself.
- *The statement in rank 5.* `Conjecture511U_rank n` is Conjecture 5.11(1) in rank n with unimodality as in Definition 3.7, and `conjecture511U_iff_rank : Conjecture511U ↔ ∀ n, 4 ≤ n → Conjecture511U_rank n` holds by `Iff.rfl`. `not_conjecture511U_rank5 : ¬ Conjecture511U_rank 5` refutes it through unimodality alone. `unimodality_fails_rank5` exhibits B, the mutation sequence and the exponents, with M neither unimodal nor log-concave. `not_conjecture511U_of_rank5` derives `¬ Conjecture511U` from rank 5 alone.

No `native_decide`, `sorry` or new axiom is used. `ChenCluster/Audit.lean` fails the build otherwise. Its output on GitHub Actions (December 4, 2026), compiling all eleven modules as one file in the repository's Lean sandbox (6 minutes 38 seconds):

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
ChenCluster.back_step depends on: [propext, Classical.choice, Quot.sound]
ChenCluster.truncFrom_spec depends on: [propext, Classical.choice, Quot.sound]
ChenCluster.ex19 depends on: [propext, Classical.choice, Quot.sound]
ChenCluster.cU_at depends on: [propext, Classical.choice, Quot.sound]
ChenCluster.not_unimodal_cU depends on: [propext, Classical.choice, Quot.sound]
ChenCluster.not_conjecture511U depends on: [propext, Classical.choice, Quot.sound]
ChenCluster.back_chain depends on: [propext, Classical.choice, Quot.sound]
ChenCluster.unimodalIn_comp depends on: [propext, Classical.choice, Quot.sound]
ChenCluster.seed_dependence_logConcave depends on: [propext, Classical.choice, Quot.sound]
ChenCluster.seed_dependence_unimodal depends on: [propext, Classical.choice, Quot.sound]
ChenCluster.not_seedIndependence depends on: [propext, Classical.choice, Quot.sound]
ChenCluster.A5.typeA_B5 depends on: [propext, Classical.choice, Quot.sound]
ChenCluster.A5.run5 depends on: [propext, Classical.choice, Quot.sound]
ChenCluster.A5.c5_expansion depends on: [propext, Classical.choice, Quot.sound]
ChenCluster.A5.collapse depends on: [propext, Classical.choice, Quot.sound]
ChenCluster.A5.c5_apply depends on: [propext, Classical.choice, Quot.sound]
ChenCluster.A5.value102 depends on: [propext, Classical.choice, Quot.sound]
ChenCluster.A5.value101 depends on: [propext, Classical.choice, Quot.sound]
ChenCluster.A5.value100 depends on: [propext, Classical.choice, Quot.sound]
ChenCluster.A5.K5_eq depends on: [propext, Classical.choice, Quot.sound]
ChenCluster.A5.not_laurentUnimodal_M5 depends on: [propext, Classical.choice, Quot.sound]
ChenCluster.A5.not_laurentLogConcave_M5 depends on: [propext, Classical.choice, Quot.sound]
ChenCluster.not_conjecture511U_rank5 depends on: [propext, Classical.choice, Quot.sound]
ChenCluster.unimodality_fails_rank5 depends on: [propext, Classical.choice, Quot.sound]
ChenCluster.not_conjecture511U_of_rank5 depends on: [propext, Classical.choice, Quot.sound]
```

Planted defects: the first five modules with the middle coefficient claimed as 95343 fail in the kernel, and a `sorry` theorem fails the audit (exit 1, December 2). On December 3, 2026 the full file was run again with two defects planted: `value2_8` claimed as 139642279921 is rejected by the kernel, and a `sorry` inside `truncFrom_spec` makes the audit fail for it and for every theorem that uses it (exit 1). On December 4, 2026 the eleven-module file was run twice more, each time with one defect planted. With `value101` claimed as K + 1, the kernel rejects it (exit 1). With `sorry` in place of the proof of `collapse`, the audit fails for `collapse`, `c5_apply` and every rank-5 theorem built on them (exit 1).

**What the formal statement fixes.**
- The initial cluster is the coordinate variables of ℱ. Any initial seed of a cluster algebra is of this form after an isomorphism of fields.
- B ranges over all skew-symmetric matrices of type A_n.
- `Conjecture511 U` takes unimodality as a parameter `U`; `Conjecture511U` fixes `U` to Definition 3.7.
- `Conjecture511U_rank 5` is the n = 5 instance of `Conjecture511U` (`conjecture511U_iff_rank`, by `Iff.rfl`): the same definitions, with n fixed. So `not_conjecture511U_rank5` says that Conjecture 5.11(1) fails in type A₅.
- `SeedIndependence` compares the initial seed with every seed reached from it by mutation. That is a special case of comparing two arbitrary seeds of the same algebra, so its refutation refutes (2).

## What is not claimed

- **Cluster variables.** In this seed every cluster variable, as opposed to cluster monomial, is log-concave, consistent with Chen–Huang–Sun's theorem.
- **Smaller witnesses.** An exploratory search found no failing monomial u^a v^b in type A₄ up to total degree 12, or in type A₅ up to degree 10, over every initial triangulation up to symmetry. That search is not part of the gate. Failures in type A₅ are now known: of unimodality at degree 2002 (p₂₇² · p₃₅²⁰⁰⁰, above, in Lean), and of log-concavity at degree 25 (p₂₇ · p₃₅²⁴, hand check E6, not in Lean). Whether either property fails in type A₄ is open, and the least degree of a failure in each type is not known. A₆ and the other seeds of A₅ and A₇ were not searched to completion.
- This is unrefereed, and has not been seen by the author or by a specialist.

## Provenance

The first two witnesses were found autonomously by the frozen version-2 pipeline, with no human correction, and then checked by hand. The A₅ witness came from a follow-up target that a person wrote.

- **The A₅ witness** comes from run `targets/f019-r1/` (GPT-6.2 Astra), in `results/cited-open-conjectures/` on the `cited-open-conjectures` branch. Its statement is Conjecture 5.11(1) of arXiv:2601.21496v4, with a paragraph added by a person. The paragraph restricts the target to the unimodality half in ranks 4 to 6, and names the octagon seed of hand check E6 and its log-concavity failure p₂₇ · p₃₅²⁴. So the seed and the pair p₂₇, p₃₅ came from the person; the run chose the exponents 2 and 2000 and the slice. Its hand check is E16 of `hand-checks.md`.

- **The second witness** comes from run `targets/c0121-r2/`, given only the citing paper (arXiv:2610.09312v3) and the label "Conjecture 1.1(2); restated as Question 8.2". Its `statement.md` is byte-identical to the base `targets/c0121/statement.md`, and no `statement-corrected.md` exists for c0121. Its hand check is the c0121-r2 section of `hand-checks.md`.
- **The first witness:** found autonomously by the frozen version-2 pipeline (run `targets/c0120-r1/` in `results/cited-open-conjectures/` on the `cited-open-conjectures` branch), given only the citing paper (arXiv:2610.09312v3) and the label "Conjecture 1.1(1)". There was no human correction. The run's `statement.md` is byte-identical to the base `targets/c0120/statement.md`, the statement extracted from the citing paper, and no `statement-corrected.md` exists for c0120. The result was then checked by hand.

## Prior work checked (December 2, 3 and 4, 2026)

- **arXiv.** 2601.21496 is at version 4, and 2610.09312 at version 3 (unchanged on December 4, 2026). Both state the conjecture as open.
- **GitHub.**
  - Issue [the-omega-institute/trureturing#34246](https://github.com/the-omega-institute/trureturing/issues/34246) ("Preregister: Chen Question 8.2 on seed independence in type A", November 25, 2026) is open. It reports probing types A₄, A₅ and A₆ up to total monomial degree 4, with "no seed disagreement". Our first two witnesses are in type A₇, at degrees 15 and 20; the A₅ witness has degree 2002. On December 4, 2026 it was still open, with three comments, the last on November 25. GitHub issue and code searches for the arXiv id and for the conjecture on December 4 found nothing beyond this repository and an arXiv feed mirror.
  - The hand check searched issues and code in open-math-agents, 1337isnot1337/solved-conjectures, sparklesviii23, kolinhuang0427, s66lem, Javiops/conjeturas-resultados and mxym/math, and found nothing.
- **lefttosolve.** On December 3, 2026 lefttosolve.com returned 404 for both papers. It lists the earlier paper, arXiv:2408.03792, as a known result, with a Lean proof (November 30, 2026) of a binomial-coefficient inequality and of log-concavity for one family of type A₂ cluster monomials, not of Conjecture 5.5.
- **Zenodo and DataCite.** On December 3, 2026 DataCite searches for cluster monomials together with log-concavity or unimodality returned only the two Chen papers. The nearest Zenodo records are the two notes under the next item.
- **A related but different notion.** Kang, Lee and Lim, *Unimodality and cluster algebras from surfaces*, European Journal of Combinatorics 136 (2026) 104392 ([doi:10.1016/j.ejc.2026.104392](https://doi.org/10.1016/j.ejc.2026.104392); [arXiv:2508.04396](https://arxiv.org/abs/2508.04396)), and Tilèpe, *Annular Obstructions and Skew-Shape Block Identities* ([arXiv:2611.14506](https://arxiv.org/abs/2611.14506), version 2, November 12, 2026; version 1 was titled *Annular Counterexamples and Skew-Shape Block Identities*), study log-concavity and unimodality of one-variable specialisations of cluster expansions for surfaces. Tilèpe's version 2 gives annular polynomials that are not unimodal or not log-concave, and says that reading them as counterexamples to Kang, Lee and Lim depends on a geometric identification that its calculation does not establish. That is not Chen's coordinatewise multivariate log-concavity of type A cluster monomials. Neither paper's text contains the arXiv ids 2408.03792 or 2601.21496.
  - Scott Schubr, *Simple negative zeros of cluster polynomials for a single lamination in a disk* (Zenodo preprint, November 30, 2026, [doi:10.5281/zenodo.24705934](https://doi.org/10.5281/zenodo.24705934)), states a proof of Kang, Lee and Lim's log-concavity conjecture for a single lamination in a disk. It cites Chen, Huang and Sun only for a related result on F-polynomials.
  - Carptopus, *Interlacing for Singly Notched Radii in Punctured Polygons* (Zenodo preprint, November 29, 2026, [doi:10.5281/zenodo.24644523](https://doi.org/10.5281/zenodo.24644523)), states a counterexample to the almost-interlacing assertion for tagged arcs in Kang, Lee and Lim's Theorem 13.
  - Neither note mentions cluster monomials or Chen's conjectures.
- **The earlier conjecture.** Chen–Huang–Sun, [arXiv:2408.03792](https://arxiv.org/abs/2408.03792) (version 2), states the n ≥ 3 version (their Conjecture 5.5). It is published as Zhichao Chen, Guanhua Huang and Zhe Sun, *Log-concavity of cluster algebras of type A_n*, Nagoya Math. J. 261 (2026) e28 ([doi:10.1017/nmj.2026.10110](https://doi.org/10.1017/nmj.2026.10110)). Page 16 of the published text states Conjecture 5.5 in the same words as arXiv version 2 (the cluster monomials of type A_n, n ≥ 3, are log-concave). An arXiv abstract search on log-concavity and cluster algebras found no refutation.
  - A survey by the same three authors, *Introduction to log-concave cluster algebras and theta functions*, is posted as the full text of the ResearchGate entry for arXiv:2408.03792 ([publication 382944461](https://www.researchgate.net/publication/382944461)). It is dated February 4, 2025, and its Conjecture 6.3 (page 19) states the conjecture again, without the bound n ≥ 3: "The cluster monomials (theta functions) of type A_n are log-concave with respect to the initial cluster variables x_i."

## Credit

Conjecture 5.11 and the definitions are due to Zhichao Chen; the earlier conjecture for n ≥ 3 is Chen, Huang and Sun's. The witnesses were found by an automated search and checked by hand; not refereed. The A₅ witness was found by GPT-6.2 Astra (run f019-r1) and checked in hand check E16. The modules added on December 3 and 4, 2026 were written with Claude Opus 5.5; GPT-6.2 Astra reviewed the faithfulness of the rank-5 statement.
