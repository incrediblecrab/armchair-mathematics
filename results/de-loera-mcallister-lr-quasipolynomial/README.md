# Already known: the De Loera–McAllister stretching conjecture fails in type C₃

**Witness:** Type C₃, λ = (3,3,3), ν = (3,3,2), μ = (5,3,1): c(1), c(2), c(3) = 0, 3, 1; the odd values fit (t² − 1)/8.

**Already known.** The same C₃ triple (with the roles of the weights permuted, the same multiplicity by self-duality), the same values c(1), …, c(11), the same fit (t² − 1)/8 for odd t and the same semigroup argument were published, with a Lean proof using only the standard axioms, on December 1, 2026 at 08:16 UTC in the public repository [Javiops/conjeturas-resultados](https://github.com/Javiops/conjeturas-resultados/tree/main/results/de-loera-mcallister-ehrhart-positivity), which also gives a B₄ witness. Our pipeline found the C₄ triple below on December 2, 2026, and our hand check then found the C₃ one; neither is new. This folder is kept as an independent recomputation and claims nothing new.

**In plain words:** Take three irreducible representations of a classical Lie algebra and ask how often the third appears inside the tensor product of the first two. Scale all three highest weights by t and the answer c(t) becomes a quasipolynomial in t: a polynomial on each residue class of t modulo some period. In 2005 Jesús A. De Loera and Tyrrell B. McAllister conjectured that all coefficients of these polynomials are nonnegative, in types A, B, C and D. In type C₃ (the symplectic Lie algebra sp₆) the triple λ = (3, 3, 3), ν = (3, 3, 2), µ = (5, 3, 1) has c(1) = 0, c(2) = 3 and c(3) = 1, and those three numbers already refute the conjecture. Multiplicities that are nonzero stay nonzero when added, so c(t) > 0 for every t ≥ 2. The polynomial that gives c(t) on the residue class of t = 1 is therefore not zero, yet it vanishes at t = 1. A nonzero polynomial with nonnegative coefficients cannot vanish at t = 1, so this one has a negative coefficient. The computed odd values fit (t² − 1)/8, with constant term −1/8. The automated pipeline first found a larger triple of the same kind in type C₄, which is kept below.

## The statement

From Jesús A. De Loera and Tyrrell B. McAllister, *On the computation of Clebsch–Gordan coefficients and the dilation effect*, [arXiv:math/0501446v1](https://arxiv.org/abs/math/0501446v1) (only version; published in Experimental Mathematics 15 (2006) 7–19). Quoted from the rendered pages.

Page 15: "Conjecture 4.7. (Stretching Conjecture) Given highest weights λ, µ, ν of a Lie algebra of type A_r, B_r, C_r, or D_r, let C^{nν}_{nλ,nµ} = f_1(n) if n ≡ 1 mod N, …, f_N(n) if n ≡ N mod N be the quasi-polynomial representation of the stretched Clebsch–Gordan coefficient C^{nν}_{nλ,nµ}. Then the coefficients of each polynomial f_i are all nonnegative."

The definitions it depends on:

- Page 1: "Given highest weights λ, µ, and ν for a finite dimensional complex semisimple Lie algebra, we denote by C^ν_{λµ} the multiplicity of the irreducible representation V_ν in the tensor product of V_λ and V_µ; that is, we write V_λ ⊗ V_µ = ⊕_ν C^ν_{λµ} V_ν."
- Page 14: "By stretching of multiplicities, we refer to the function e: ℤ_{>0} → ℤ_{≥0} defined by e(n) = C^{nν}_{nλ,nµ}. It follows from the definitions of the BZ-polytopes that, given any highest weights λ, µ, ν of a semisimple Lie algebra, C^{nν}_{nλ,nµ} = e(n) is a quasi-polynomial in n. Indeed, e(n) is, in polyhedral language, the Ehrhart quasi-polynomial of the corresponding BZ-polytope." The same page recalls that for a rational polytope P, i_P(n) = #(nP ∩ ℤ^k) is a quasi-polynomial for n = 1, 2, ….
- Page 15, right after the conjecture: "We should remark that the saturation property is known not to hold in the root systems B_r, C_r, and D_r. A simple example in B_2, due to Kapovich, Leeb, and Millson [17], is given by setting λ = µ = ν = (1, 0) (with respect to the basis of fundamental weights). In this case we have C^{nν}_{nλ,nµ} = 0 if n is odd, 1 if n is even. This example also demonstrates why the Stretching Conjecture is not contradicted by the failure of the saturation property in the root systems B_r, C_r, or D_r. Since the stretched multiplicities are not necessarily polynomials in these cases, it is possible for them to evaluate to zero for some nonnegative integer while still having all nonnegative coefficients."

The conjecture is cited as open, in the notation used below, by Thomas Magnuson and Tyrrell B. McAllister, *Berenstein–Zelevinsky polytopes for type G₂*, [arXiv:2610.42038v2](https://arxiv.org/abs/2610.42038v2). McAllister is a co-author of both papers.

- Page 3, Definition 1.4: "A function φ: ℤ_{≥1} → ℂ is a quasipolynomial if there exist a positive integer p and polynomials f_1, …, f_p ∈ ℂ[x] such that φ(t) = f_i(t) whenever t ≡ i mod p, in which case p is a quasi-period of φ."
- Page 4, Theorem 1.5 (Ehrhart): "Let P ⊆ ℝ^n be a d-dimensional rational polytope. Then the Ehrhart function ehr_P(t) := |tP ∩ ℤ^n| (t ∈ ℤ_{≥1}) is a degree-d rational quasipolynomial with a minimum quasi-period that divides the denominator of P."
- Page 4: "In [DM06], the authors proved that, in the remaining classical types B_n, C_n, and D_n, the stretched Clebsch–Gordan coefficients t ↦ c^{tµ}_{tλ,tν} are quasipolynomials of minimum quasi-period at most 2. On the basis of many computed examples, these authors extended the conjecture of King, Tollu, and Toumazet to all classical types:"
- Page 4: "Conjecture 1 ([DM06]). Let g be of type A_n, B_n, C_n, or D_n, and let λ, µ, ν be dominant weights of g. Then all coefficients of the quasipolynomial t ↦ c^{tµ}_{tλ,tν} are nonnegative."
- Here c^µ_{λ,ν} is the multiplicity of V_µ in V_λ ⊗ V_ν: the same number as DM06's C^ν_{λµ} with the letters renamed. Below, c(t) = c^{tµ}_{tλ,tν}.

What is proved about the quasipolynomial, and where:

- **Validity range.** The quasipolynomial gives c(t) for every t ≥ 1, with no shift (DM06 page 14; Definition 1.4 and Theorem 1.5 of the citing paper).
- **Period.** The bound "minimum quasi-period at most 2" is credited to DM06 by the citing paper (page 4) and by Ronald C. King (arXiv:2101.00984, page 9: "De Loera and McAllister [DeLMcA] have already established in their Proposition 1.2 the quasi-polynomial nature of stretched Clebsch–Gordan coefficients for all classical Lie algebras, and shown that the minimum quasi-period is at most 2").
  - The arXiv version math/0501446v1 has no Proposition 1.2 and states no period bound. Its Section 1 has Theorem 1.1, on polynomial-time computation.
  - The published version, which we could not open (Project Euclid and eScholarship refused automated requests), presumably contains it.
  - The certificate below does not use the period bound.


**Nothing in the wording excludes such a triple.**

- Conjecture 4.7 (page 15) covers any "highest weights λ, µ, ν" of type A_r to D_r. It has no genericity, saturation or polynomial-case condition, and its variable is the plain n, with no shift.
- Page 14 identifies e(n) with the Ehrhart quasi-polynomial of the BZ polytope, which counts lattice points exactly for every n ≥ 1, not only for large n.
- The remark on page 15 about the Kapovich–Leeb–Millson B₂ example allows a stretched multiplicity to be zero only in a way that is compatible with nonnegative coefficients. With nonnegative coefficients, that means a constituent that is identically zero, as in that example. The witnesses here have a zero inside a constituent that is not identically zero, and the paper does not address that case.
- The citing paper, co-authored by McAllister, uses exactly this mechanism to call the G₂ analogue false. In Example 1.6 (page 4) the constituent for t ≡ 1 mod 6 is t/6 − 1/6: zero at t = 1 and positive at t = 7, from which the authors conclude that "Conjecture 1 cannot be extended to type G₂". On the same page they still present the classical case as open.

## The witness and certificate

**The C₃ witness** (found by the hand check). Type C₃ in e-coordinates, with simple roots e₁ − e₂, e₂ − e₃ and 2e₃, and ρ = (3, 2, 1).

| | e-coordinates | fundamental-weight labels |
|---|---|---|
| tensor factor λ | (3, 3, 3) | (0, 0, 3), that is 3ω₃ |
| tensor factor ν | (3, 3, 2) | (0, 1, 2), that is ω₂ + 2ω₃ |
| target µ | (5, 3, 1) | (2, 2, 1), that is 2ω₁ + 2ω₂ + ω₃ |

All three are dominant integral. λ + ν − µ = (1, 3, 4) lies in the root lattice of C₃ (its coordinate sum is even), so no lattice condition forces c(1) = 0. In DM06's letters, the factors are λ and µ_DM = (3, 3, 2) and the target is ν_DM = (5, 3, 1).

| t | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| c(t) | 0 | 3 | 1 | 6 | 3 | 10 | 6 | 15 | 10 | 21 | 15 |

The gate computes t ≤ 7 by two independent methods and t ≤ 11 by one. The hand check computed t ≤ 21.

- The odd values fit (t² − 1)/8 at all 11 odd points up to t = 21, and the even values fit (t + 2)(t + 4)/8.
- These are fits, not proofs: no closed form has been derived for this triple.
- The refutation does not use them.

**The certificate with the period credited to DM06.** If the minimum quasi-period is at most 2, then f₁ is the polynomial that agrees with c on odd t. It satisfies f₁(1) = c(1) = 0 and f₁(3) = c(3) = 1, so it is not the zero polynomial. A nonzero polynomial with all coefficients nonnegative is positive at t = 1, since f₁(1) is the sum of its coefficients. So f₁ has a negative coefficient.

**The same certificate with no period at all.** By DM06 page 14, c(t) = #(tP ∩ ℤ^k) for a rational polytope P (the BZ polytope).

- If x is a lattice point of aP and y is a lattice point of bP, then x + y is a lattice point of (a + b)P. Indeed, x/a and y/b lie in P, so (x + y)/(a + b) is a convex combination of them and lies in P.
- So c(a) > 0 and c(b) > 0 give c(a + b) > 0. Every t ≥ 2 is a sum of 2s and 3s, so c(2) > 0 and c(3) > 0 give c(t) > 0 for all t ≥ 2.
- Now take any quasi-period N, and let f₁ be the polynomial that agrees with c whenever t ≡ 1 mod N. Then f₁(1) = c(1) = 0 and f₁(1 + N) = c(1 + N) > 0.
- So f₁ is a nonzero polynomial vanishing at t = 1, and it has a negative coefficient.

This uses only c(1), c(2), c(3) and the polytope model that DM06 itself states.

**How rare such triples are.** The hand check ran an exhaustive search on the 25-minute runner, using Freudenthal's formula and the Brauer–Klimyk sum. It covered every triple with fundamental-weight coordinates at most 6 in B₂ and C₂, at most 3 in B₃ and C₃, and at most 1 in C₄.

- Triples with c(1) = 0 < c(3) appeared only in C₃: 9 of 59621 triples, all with λ = 3ω₃.
- None appeared in B₂, C₂, B₃, or in C₄ at coordinates at most 1. (The C₄ witness below has larger coordinates.)
- According to the hand check, the C₃ triple lies within the size range of DM06's own C₃ examples, so it is the kind of triple their experiments could have met. The paper does not say how its examples were chosen.

**The C₄ witness** (the pipeline's original find). Type C₄, with ρ = (4, 3, 2, 1).

| | e-coordinates | fundamental-weight labels |
|---|---|---|
| tensor factor λ | (5, 5, 5, 5) | (0, 0, 0, 5) |
| tensor factor ν | (11, 10, 8, 6) | (1, 2, 2, 6) |
| target µ | (15, 10, 10, 10) | (5, 0, 0, 10) |

| t | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| c(t) | 0 | 4 | 1 | 10 | 4 | 20 | 10 | 35 | 20 | 56 | 35 | 84 | 56 |

The gate computes t ≤ 5 by two methods and t ≤ 7 by one. Values up to t = 13 come from a 25-minute run of the same code, with method 2 up to t = 9.

- The same certificate applies: c(1) = 0, c(2) = 4, c(3) = 1, and λ + ν − µ = (1, 5, 3, 1) lies in the root lattice.
- For this triple the run also derived a closed form: c(t) = C((t + 3)/2, 3) for odd t and C(t/2 + 3, 3) for even t.
  - The derivation goes from Steinberg's formula to Littlewood's identity ∏_{i≤j}(1 − x_i x_j)^{−1} = Σ s_{even-row partitions}, and then to a Pieri count with γ = (6t, 5t, 3t, t).
  - It was checked step by step by hand, and the computed values agree with it up to t = 13.
  - On it, the odd constituent is (t − 1)(t + 1)(t + 3)/48 = (t³ + 3t² − t − 3)/48, with linear coefficient −1/48 and constant term −1/16.

**Saturation.** Both witnesses are failures of saturation inside the root lattice: c(1) = 0 but c(3) = 1.

- The Kapovich–Leeb–Millson example quoted above is zero on a whole residue class. Here the zero at t = 1 sits in the same class as the nonzero values at t = 3, 5, ….
- The factor-2 phenomenon also appears: c(2) > 0 in both cases (3 and 4). King (page 9, Proposition 2.3) summarizes results of Michael Kapovich and John J. Millson, of Prakash Belkale and Shrawan Kumar, and of Steven V Sam. For Newell–Littlewood coefficients, which are type B/C/D multiplicities in large rank, they give: if the multiplicity is positive at some t, then it is positive at 2 (Belkale–Kumar, Sam) and at 4 (Kapovich–Millson).
  - c(2) > 0 is consistent with a factor-2 statement of this kind.
  - We have not read Belkale–Kumar or Sam. We make no claim about which hypotheses their theorems need, or whether they apply in rank 3 or 4.

## How it was checked

`src/final_check.py` (standard library, exact integers, about 70 s on GitHub Actions) checks the following. The weight-multiplicity code works in any rank of type C.

- **The setting.** The C₄ and C₃ root data (16 and 9 positive roots, |W| = 384 and 48), the dominance of all six weights, and the root-lattice condition at t = 1.
- **Method 1.**
  - Dominant weight multiplicities come from Freudenthal's formula. The tensor multiplicity is the Brauer–Klimyk sum over the Weyl group.
  - Controls: multiplicities summed over Weyl orbits give Weyl's dimension, for four C₄ weights and three C₃ weights. Full decompositions of two small C₄ products satisfy Σ c · dim = dim · dim (6720 and 2494800).
- **Method 2.**
  - Weight multiplicities come from counting symplectic Gelfand–Tsetlin (Zhelobenko) patterns of each exact weight. No Weyl-group symmetry is used, and the Weyl character sum is written separately.
  - Controls:
    - pattern counts over all weights give Weyl's dimension for three non-rectangular C₄ weights and three C₃ weights;
    - the counts for (4, 2, 2, 1) are invariant under all 384 elements of W(C₄) on all 6561 weights of the box;
    - the two methods agree on every dominant weight multiplicity of (4, 2, 2, 1), (5, 5, 5, 5), (11, 10, 8, 6), (3, 3, 3), (3, 3, 2) and (4, 2, 1);
    - a full small C₄ decomposition again gives 2494800.
- **A printed anchor.** The Kapovich–Leeb–Millson example of DM06 page 15, which is (1, 1) in C₂ e-coordinates, gives 0, 1, 0, 1, 0, 1 for n = 1, …, 6 by both methods.
- **The C₃ witness.**
  - c(t) for t = 1..11 by method 1 and t = 1..7 by method 2. They agree, and swapping the two tensor factors gives the same c(1), c(2), c(3).
  - The certificate's three values by both methods.
  - The fit (t² − 1)/8 and (t + 2)(t + 4)/8 on the computed range, labelled as a fit.
- **The C₄ witness.**
  - c(t) for t = 1..7 by method 1 and t = 1..5 by method 2. They agree, and the swap check passes.
  - The certificate by both methods.
  - The derived Pieri count, checked against c(t) for t ≤ 7 and against the binomial closed form for t ≤ 25. The odd constituent, by exact interpolation.
- **Planted defects.** The gate must reject each of these:
  - a wrong ρ inside the Brauer–Klimyk sum, which breaks the product control;
  - a wrong Gelfand–Tsetlin weight rule, which breaks the dimension control;
  - the Kapovich–Leeb–Millson sequence, on which the certificate must not fire;
  - a target with odd |λ| + |ν| − |µ|, which must give 0 by both methods.

The exhaustive small-rank search described above is the hand check's. Its script and output are not part of this folder, and this gate does not repeat it.

## What is not claimed

- Only types C₃ and C₄ are tested. Nothing is claimed about type A (where Harm Derksen and Jerzy Weyman proved polynomiality, and the citing paper presents the positivity conjecture of Ronald C. King, Christophe Tollu and Frédéric Toumazet as unproved) or about types B and D.
- The C₃ triple is the smallest found within the search bounds above. It is not claimed to be the smallest possible.
- The formula (t² − 1)/8 for the C₃ odd constituent is a fit. The C₄ closed form rests on a written derivation checked by one non-specialist. The refutation uses neither: it rests on c(1), c(2), c(3) and the polytope model.
- DM06's Proposition 1.2 (the period bound) was not read, because the published version could not be opened. The certificate does not need it.
- This is unrefereed, and has not been seen by the conjecture's authors or by a specialist.

## Prior work checked (December 2, 2026)

Our search at the time (December 2, 2026) found no earlier example; that search was not deep enough, and the result had in fact been published the day before (see the note at the top). Two further gaps in that search:

- **The journal version was unreadable.** Experimental Mathematics 15 (2006) was refused by Taylor & Francis, Project Euclid and eScholarship, so we do not know whether it adds conditions or remarks.
- **The triple is very small.** It is small enough that a specialist may well have met it and never published it. Before anyone treats this as new, it should be checked with the authors.

Specifically:

- **arXiv versions.** math/0501446 has only version 1. Version 2 of [arXiv:2610.42038](https://arxiv.org/abs/2610.42038) (November 4, 2026) states Conjecture 1 as open, with the same wording as version 1.
- **DM06's own examples.** The hand check reports that all 15 B₃, C₃ and D₄ triples in DM06's Figures 5–7 have c(1) > 0.
- **Ronald C. King,** *Stretched Newell–Littlewood coefficients*, [arXiv:2101.00984](https://arxiv.org/abs/2101.00984), page 10: positivity of the coefficients of P_e(t) and P_o(t), "first proposed by De Loera and McAllister in Conjecture 4.7", is supported by data but "far from being proved". He reports no failure. His coefficients are type B/C/D multiplicities only in large rank, and these witnesses are in rank 3 and 4.
- **[lefttosolve.com/p/arxiv-2610.42038](https://lefttosolve.com/p/arxiv-2610.42038)** returns 404.
- **open-math-agents.** The hand check on December 2, 2026 found no `statements/arxiv-2610.42038.lean` in [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents), and a pull-request search found none that mentions the id.
  - A recheck the same day found `proofs/arxiv-2610.42038.lean` absent (404 from raw.githubusercontent.com).
  - The positive control on a known file was rate-limited at the same moment, and the statements file could not be rechecked.
- **Web search.** The stretching conjecture together with "counterexample" or "negative coefficient" in types B, C and D found nothing.

## Credit

Conjecture 4.7, the polytope model and the Kapovich–Leeb–Millson remark are due to Jesús A. De Loera and Tyrrell B. McAllister. The citation as an open problem is by Thomas Magnuson and Tyrrell B. McAllister. The Kapovich–Leeb–Millson example is due to Michael Kapovich, Bernhard Leeb and John J. Millson.

The C₄ witness, its closed form and the certificate were found by an automated pipeline. The C₃ witness was found by the exhaustive search during the hand check. Everything was recomputed by independent code and checked by hand.

Found autonomously by the frozen version-2 pipeline ([cited-open-conjectures](https://github.com/incrediblecrab/armchair-mathematics/tree/cited-open-conjectures/results/cited-open-conjectures), run [targets/c0035-r1](https://github.com/incrediblecrab/armchair-mathematics/tree/cited-open-conjectures/results/cited-open-conjectures/targets/c0035-r1)) given only the citing paper and the statement's label, then checked by hand; not refereed. The smaller C₃ witness came from the hand check's own search.
