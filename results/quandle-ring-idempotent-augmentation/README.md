# An integral quandle ring with a nonzero idempotent of augmentation 0

**Witness:** In ℤ[Conj(A₅)], with x ∗ y = yxy⁻¹ and each even permutation of {0,1,2,3,4} written in one-line notation, u = 2·e[02143] + 6·e[02314] + 7·e[02431] − 5·e[03124] − 6·e[04132] − 2·e[04213] − 2·e[04321] + 3·e[12034] − 1·e[13204] − 2·e[14230] − 1·e[20134] − 5·e[21304] − 2·e[24031] + 1·e[24103] − 1·e[24310] + 3·e[30214] + 6·e[31024] + 7·e[31240] + 2·e[31402] + 4·e[32104] − 2·e[40231] − 2·e[41032] − 6·e[41203] − 2·e[41320] − 1·e[43021] + 1·e[43102] − 2·e[43210]. Then u·u = u, u ≠ 0 and ε(u) = 0.

**In plain words:** A quandle is a set with one operation that behaves like conjugation in a group. Any group G gives one, Conj(G), with x ∗ y = y x y⁻¹. The quandle ring ℤ[Q] consists of finite integer combinations of the elements of Q, multiplied by the rule e_x · e_y = e_{x∗y}. This product need not be associative. The augmentation of an element is the sum of its coefficients. It respects products, so an idempotent (u · u = u) has augmentation 0 or 1. In 2022 Elhamdadi, Nunez and Singh conjectured that over the integers a nonzero idempotent always has augmentation 1. They had checked every quandle with at most five elements. It fails for the 60-element quandle Conj(A₅), the even permutations of five points under conjugation. There, an element u with 27 nonzero integer coefficients between −6 and 7 satisfies u · u = u, and its coefficients sum to 0. Lean checks this in full.

## The statement

**Mohamed Elhamdadi, Brandon Nunez and Mahender Singh,** *Enhancements of link colorings via idempotents of quandle rings*, [arXiv:2207.09257v1](https://arxiv.org/abs/2207.09257v1) (the only version; J. Pure Appl. Algebra 227 (2023) 107400). Read from the rendered pages:

- Page 2: "A quandle is a non-empty set X with a binary operation ∗ such that each map S_y : X → X, given by S_y(x) = x ∗ y for x ∈ X, is an automorphism of X fixing y." The same page defines the conjugation quandle: "Each group G can be turned into a quandle Conj(G) with the binary operation x ∗ y = yxy⁻¹".
- Page 3 defines the quandle ring k[X], the finite sums Σ α_x e_x, with product "(Σ_{x∈X} α_x e_x)(Σ_{y∈X} β_y e_y) = Σ_{x,y∈X} α_x β_y e_{x∗y}". Here k is an integral domain with unity.
- Page 3 also defines the remaining terms. "A non-zero element u ∈ k[X] is called an idempotent if u² = u." The augmentation map is ε(Σ α_x e_x) = Σ α_x, and "Since ε is a ring homomorphism, it follows that each idempotent of k[X] has augmentation value 0 or 1."
- Page 15, after the tables of all quandles of order less than six: "The tables also show that all the idempotents of integral quandle rings have augmentation value 1. On the other hand, … idempotents of a mod 2 and that of a complex quandle ring can have augmentation value 0 and 1 both." Then: "**Conjecture 6.2.** Any non-zero idempotent of the integral quandle ring of a quandle has augmentation value 1."

The conjecture restricts only the coefficients, to ℤ. It has no finiteness, connectedness or latin condition on the quandle.

**Lực Ta,** *The zero divisor and augmentation conjectures for medial quandle rings*, [arXiv:2610.20306v1](https://arxiv.org/abs/2610.20306v1) (October 14, 2026), the citing paper.

- Page 1 restates the conjecture as Conjecture 1.2: "Let Q be a quandle. Then every nonzero idempotent element u ∈ ℤ[Q] has augmentation ε(u) = 1." Page 2 says it remains "open in general".
- Theorem 6.7 (page 12) proves the conjecture for every quandle Q such that some retract Retⁿ(Q) is medial. Conj(A₅) is outside that class. Its 60 right translations are distinct, so Ret(Q) = Q, and it is not medial. The gate checks both facts.
- Over ℚ the question is easy. Ta's Proposition 2.13 gives u = e_x − (1/n) Σ_y e_y for latin quandles of order n. That is why the conjecture is stated over ℤ.

## The witness

Number the 60 even permutations of {0, 1, 2, 3, 4} from 0 to 59, in lexicographic order of their one-line notation (p(0) p(1) p(2) p(3) p(4)). Compose right to left, (pq)(a) = p(q(a)), and take the paper's operation x ∗ y = y x y⁻¹. The element u = Σ c_i e_{p_i} has these 27 nonzero coefficients:

| index | permutation | coefficient |
|---|---|---|
| 3 | 02143 | 2 |
| 4 | 02314 | 6 |
| 5 | 02431 | 7 |
| 6 | 03124 | −5 |
| 9 | 04132 | −6 |
| 10 | 04213 | −2 |
| 11 | 04321 | −2 |
| 15 | 12034 | 3 |
| 19 | 13204 | −1 |
| 22 | 14230 | −2 |
| 24 | 20134 | −1 |
| 28 | 21304 | −5 |
| 33 | 24031 | −2 |
| 34 | 24103 | 1 |
| 35 | 24310 | −1 |
| 37 | 30214 | 3 |
| 39 | 31024 | 6 |
| 40 | 31240 | 7 |
| 41 | 31402 | 2 |
| 43 | 32104 | 4 |
| 49 | 40231 | −2 |
| 51 | 41032 | −2 |
| 52 | 41203 | −6 |
| 53 | 41320 | −2 |
| 57 | 43021 | −1 |
| 58 | 43102 | 1 |
| 59 | 43210 | −2 |

The coefficients sum to 0, and u · u = u exactly. The support lies on the 3-cycles (16 entries), the double transpositions (7) and one of the two A₅-classes of 5-cycles (4). On each conjugacy class the coefficients sum to 0.

**The convention matters, but not the result.** Under the opposite convention x ∗ y = y⁻¹ x y, u itself is not idempotent. The element with each coefficient moved to the inverse permutation is, because inversion is an isomorphism between the two conjugation quandles. So the conjecture fails under either convention.

There is no trivial example of this kind. For distinct x and y, e_x − e_y is never idempotent: its square is e_x − e_{x∗y} − e_{y∗x} + e_y, which would need x ∗ y = y, and that forces x = y. The hand check also solved the equations u · u = u and ε(u) = 0 exactly over ℚ in ℚ[Conj(S₃)]. Apart from u = 0 it found only three solutions, of Proposition 2.13 type, with coefficients 2/3, −1/3 and −1/3 on the three transpositions; none is integral.

## How it was checked

`src/final_check.py` (Python standard library and sympy) runs within the 300-second sandbox on GitHub Actions. It checks:

- **Route A.** It builds the 60 even permutations as tuples and the 60 × 60 table of x ∗ y = y x y⁻¹. It checks the paper's quandle axioms: x ∗ x = x, every right translation is a bijection, and right distributivity on all 216000 triples. It then checks that u has 27 nonzero coefficients, augmentation 0, and u · u − u = 0.
- **Route B.** sympy's `AlternatingGroup(5)`, sorted by array form, gives the same list. The products are recomputed with sympy permutations, keyed by permutation and with no table. sympy composes left to right, so y x y⁻¹ is `(~y)*x*y`, and the gate checks that this equals sympy's `x^y` for all pairs. u · u = u again.
- **Planted defects.** Adding 1 to one coefficient breaks idempotence in both routes. So does the opposite convention y⁻¹ x y, while the inverse-moved element is idempotent under it.
- **Outside Ta's theorem.** The right translations are pairwise distinct, so Ret(Q) = Q, and an explicit quadruple shows Conj(A₅) is not medial.
- **The Lean tables.** The gate reads the support, the coefficients and the 60 permutations from `lean/QuandleRingIdempotent/Data.lean` and compares them with its own. A copy with one Lean coefficient changed fails this check (exit 1).

Gate output on GitHub Actions (December 2, 2026), without the Lean file: 22 of 22 checks passed. With the Lean file present: 25 of 25.

## Lean

`lean/` is a Lake project on the repository's pin (Lean v4.36.0, Mathlib fc4f59e577fe).

**The statement.** `QuandleRingIdempotent/Statement.lean` states Conjecture 6.2 twice:

- `ENS62.Conjecture62` quantifies over Mathlib's `Quandle`. Mathlib's quandles act on the left, with `y ◃ ·` the automorphism fixing y. So the paper's x ∗ y is `y ◃ x`. For Mathlib's `Quandle.Conj G` this is `y * x * y⁻¹`, exactly the paper's Conj(G).
- `ENS62.Conjecture62Paper` takes any type with an operation satisfying the page 2 axioms, written out verbatim, and so does not depend on that translation.

In both, ℤ[Q] is `Q →₀ ℤ` (finitely supported functions). The product is the paper's double sum Σ α_x β_y e_{x∗y}, and ε is the coefficient sum. The conjecture is stated for `Q : Type`. A counterexample there refutes any universe-polymorphic form.

Mathlib's `MonoidAlgebra` is not used. Its product is the same double sum, but `MonoidAlgebra ℤ (Quandle.Conj G)` would use G's own multiplication, since `Conj G` is an abbreviation for G, and so give the group ring.

**The proof.** `QuandleRingIdempotent/Data.lean` holds the tables:

- the 60 permutations and their inverses;
- the support, the coefficients, and the 27 × 27 product table on the support.

Every fact about them is checked by `decide +kernel`: that each table entry is a permutation, injectivity, the identity g_{T(i,j)} g_j = g_j g_i, sign 1, and the 60 coordinates of u · u against u.

`QuandleRingIdempotent/Witness.lean` builds u in Mathlib's `Quandle.Conj (alternatingGroup (Fin 5))`, without a hand-made quandle instance. It proves:

- `idempotent_A5`: `qmul u u = u ∧ u ≠ 0 ∧ aug u = 0`.
- `a5_bijective`: the 60 indexed permutations are all of A₅.
- `not_conjecture62`: `¬ Conjecture62`.
- `not_conjecture62Paper`: `¬ Conjecture62Paper`.
- `not_conjecture62_S5`: the same element in ℤ[Conj(S₅)], which does not need the sign computation.

No `native_decide`, `sorry` or new axiom is used. `QuandleRingIdempotent/Audit.lean` fails the build otherwise. Its output in the repository's Lean build on main (`lean.yml`, GitHub Actions run 46967257348, December 2, 2026):

```
ENS62.not_conjecture62 depends on: [propext, Classical.choice, Quot.sound]
ENS62.not_conjecture62Paper depends on: [propext, Classical.choice, Quot.sound]
ENS62.idempotent_A5 depends on: [propext, Classical.choice, Quot.sound]
ENS62.a5_bijective depends on: [propext, Classical.choice, Quot.sound]
ENS62.not_conjecture62_S5 depends on: [propext, Classical.choice, Quot.sound]
```

## What is not claimed

- The example came from an automated search, and it is not explained structurally. We do not know why this u works, or whether a smaller quandle has a nonzero integral idempotent of augmentation 0. Below order 6 none does: ENS computed every quandle of order at most 5.
- Conj(A₅) is not connected (it has five orbits). The conjecture excludes no class of quandles, but a version restricted to connected quandles is untouched.
- The related conjectures are untouched: the idempotent conjecture for latin quandles (ENS's reference [8], Conjecture 3.10) and the zero-divisor conjecture (Ta's Conjecture 1.1).
- This is unrefereed, and has not been seen by the authors or by a specialist.

## Prior work checked (December 2, 2026)

- **arXiv versions.** [arXiv:2207.09257](https://arxiv.org/abs/2207.09257) and [arXiv:2610.20306](https://arxiv.org/abs/2610.20306) each have only version 1.
- **Later papers.** Positive results only, for restricted classes:
  - **Mohamed Elhamdadi, Lực Ta and Bryce Virgin,** [arXiv:2609.03799](https://arxiv.org/abs/2609.03799) (September 3, 2026). The paper is about the semi-latin idempotent conjecture. Ta notes (page 2) that its main theorems imply Conjecture 6.2 for semi-latin Takasaki quandles and for medial commutative quandles.
  - **Lực Ta,** [arXiv:2610.20306](https://arxiv.org/abs/2610.20306): medial quandles, and quandles with a medial retract.
  - **Zhi-Lin Zhang,** [arXiv:2610.08204](https://arxiv.org/abs/2610.08204) (October 6, 2026; also on Zenodo). It covers Alexander quandles Alex(G, φ) with (1 − φ)G a finite p-group, and finite quandles of cyclic type.
  - **Birama Sangare and Lực Ta,** [arXiv:2608.01550](https://arxiv.org/abs/2608.01550) (version 2, August 11, 2026), for commutative quandles only. Over an integral domain of characteristic other than 2, Theorem 3.6 (page 5) rules out nontrivial idempotents of length 2 and shows that nontrivial idempotents of length 3 need 3 to be a unit, and Theorem 3.8 (page 7) rules out nontrivial idempotents for ordered commutative quandles. Conj(A₅) is not commutative: for the identity e and any y ≠ e, e ∗ y = e but y ∗ e = y.
- **Related papers.** These discuss trivial idempotents or the semi-latin idempotent conjecture: [2001.06843](https://arxiv.org/abs/2001.06843), [2204.11288](https://arxiv.org/abs/2204.11288), [2402.14661](https://arxiv.org/abs/2402.14661), [2601.07057](https://arxiv.org/abs/2601.07057), [2608.09149](https://arxiv.org/abs/2608.09149) and [2609.09183](https://arxiv.org/abs/2609.09183). Jabłonowski's counterexamples to the semi-latin conjecture have augmentation 1. None of these papers gives a nonzero integral idempotent of augmentation 0.
  - Version 1 of 2204.11288 (Mohamed Elhamdadi, Brandon Nunez, Mahender Singh and Dipali Swain, April 24, 2022) stated, as its Proposition 3.1 (page 4), "If X is a quandle and u ∈ k[X] an idempotent, then ε(u) = 1". The proof maps u to the ring of a one-element quandle and overlooks that a nonzero u can map to 0. Version 2 (May 4, 2022) withdrew it: its Proposition 3.1 instead builds non-trivial idempotents (1/|Y|) Σ_{y∈Y} e_y when |Y| is invertible, and its concluding remark (1) (page 21) gives augmentation one only as a belief. Version 3 (August 15, 2022), the latest, keeps that Proposition 3.1 (page 5), Remark 3.13 (pages 7–8) and concluding remark (1) (page 21). This explains the web-search summary that credited Proposition 3.1 with augmentation 1: it had read version 1.
  - **Near misses.** Remark 3.13 of 2204.11288v2 (page 7) gives an 8-element idempotent quasigroup, which is not a quandle, whose ring has the idempotent e₂ − e₃ − e₆ + e₇ of augmentation 0. In the extended quandle ring R°[Q] = R[Q] ⊕ Re of Valeriy G. Bardakov, Inder Bir S. Passi and Mahender Singh ([arXiv:2001.06843](https://arxiv.org/abs/2001.06843), pages 4 and 10), a unity e is adjoined, and each e − x is an idempotent of augmentation 0; it does not lie in ℤ[Q].
  - **Dihedral quandles.** P. Narayanan and Saikat Panja ([arXiv:2206.10386](https://arxiv.org/abs/2206.10386), June 17, 2022), Theorem 3.1 (page 4): the idempotents of ℤ[Q₅], for the dihedral quandle of order 5, are the trivial ones. Its Lemma 2.5 (page 3) and the system solved in the proof (page 5) include the condition that the coefficients sum to 1, so idempotents of augmentation 0 are not treated. Saikat Panja and Sachchidanand Prasad ([arXiv:2205.15024](https://arxiv.org/abs/2205.15024), May 25, 2022) refute a conjecture of Bardakov, Passi and Singh on powers of the augmentation ideal (Theorem 2.1, page 2: |Δ²(R₈)/Δ³(R₈)| = 16); the paper does not concern idempotents.
- **Citers from Google Scholar (December 3, 2026).** Google Scholar's citer lists, read on December 3, 2026, gave the papers below. Each was grepped in full text for augmentation, A₅, alternating, conjugation, Conj, simple group and Conjecture 6.2, and every hit was read in context; the pages quoted were read rendered. Only the Kaur–Singh note was read end to end. None gives a nonzero integral idempotent of augmentation 0, and none mentions A₅ or the conjugation quandle of a nonabelian simple group.
  - **Michał Jabłonowski,** *A counterexample to the semi-Latin idempotent conjecture for quandle rings* (preprint dated August 27, 2026, on the author's web page and on ResearchGate, doi:10.13140/RG.2.2.22561.16481; the two PDFs are identical). It refutes the other conjecture, Conjecture 3.10 of 2204.11288 (only trivial idempotents for semi-latin quandles), with the Alexander quandle Aff(ℤ/37ℤ, 18). Page 17: "every idempotent constructed here has augmentation one, by Remark 6.2. The counterexamples therefore leave [3, Conjecture 6.2] intact".
  - **Valeriy Bardakov and Mohamed Elhamdadi,** [arXiv:2601.07057](https://arxiv.org/abs/2601.07057). Over ℤ there is no nonzero idempotent of augmentation 0 for the dihedral quandles R₃ (Corollary 4.3, page 8) and R₄ (Proposition 4.5, page 8), or for the commutative quandles C₅ and C₇ (Corollary 5.9, page 12). Proposition 6.2 (page 13) shows that every idempotent of ℤ[X] has augmentation 1 for an involutory connected quandle X of order 6, given there by its right translations. X is the class of transpositions of S₄ under conjugation (checked below; the paper does not say so). It is not medial and Ret(X) = X, so this is a case of Conjecture 6.2 for a conjugation-type quandle outside Ta's Theorem 6.7.
  - **Gregory Churchill, Indu Rasika Churchill, Neranga Fernando and Bhitali Kousik,** [arXiv:2608.09149v2](https://arxiv.org/abs/2608.09149v2). Theorem 3.8 (page 12) reduces the nonzero idempotents of augmentation 0 in k[Core(D₃)], a quandle of order 6, to a polynomial system, and Example 3.9 (pages 12–13) solves it over F₂ only: "There are 16 nonzero idempotents u that satisfy ϵ(u) = 0." Over ℤ there are none: solved over ℚ (below), every nonzero solution has coefficients 2/3 and −1/3. The paper does not mention Conjecture 6.2. Its sections on extended quandle rings concern units, nilpotents and zero divisors.
  - **Dilpreet Kaur and Pushpendra Singh,** *A note on idempotents in quandle rings*, [arXiv:2609.09183](https://arxiv.org/abs/2609.09183) (August 29, 2026, 6 pages, read in full). It is the same paper as the ResearchGate preprint doi:10.13140/RG.2.2.12462.06726 (same title, authors and date), found by a ResearchGate search of whose ten result pages only the first was read. Theorem 2.5 (page 3) shows that ℤ[Rₙ] for odd n has no idempotents but 0 and the basis elements. Theorem 4.2 builds infinitely many idempotents of augmentation 1 in ℤ[Aff(ℤ_p, f)] from one. It mentions neither Conjecture 6.2 nor conjugation quandles.
  - **Pankaj Kapari, Deepanshi Saraf and Mahender Singh,** [arXiv:2602.17661v2](https://arxiv.org/abs/2602.17661v2). Its Dehn quandles embed in the conjugation quandle of a mapping class group. Theorem 6.5 shows that the integral quandle algebra of the Dehn quandle of the torus has no non-trivial idempotents, and Conjecture 6.7 (page 29) predicts that every nonzero idempotent of ℤ[D_g] is an integral affine combination of disjoint curves, so of augmentation 1.
  - **Elhamdadi, Ta and Virgin** and **Ta** (above) were reread. The first is about a different conjecture, the semi-latin idempotent conjecture (its Conjecture 1.1), and Conj(A₅) is not semi-latin: left multiplication by the identity is constant. The second proves Conjecture 6.2 when some retract Retⁿ(Q) is medial (Theorem 6.7, page 12), which excludes Conj(A₅).
- **The two computations above.** `src/prior_work_check.py` (Python standard library and sympy; not part of the gate) ran on the 300-second sandbox on GitHub Actions (run 47223555557, December 3, 2026): 16 of 16 checks passed.
  - It builds Core(D₃) from x ∗ y = y x⁻¹ y and checks the quandle axioms. sympy's exact solver returns 16 solutions of u · u = u, ε(u) = 0 over ℚ, all with fixed values, and each is checked by substitution. The 15 nonzero ones have coefficients in {0, 2/3, −1/3}, so none is integral.
  - It finds 24 isomorphisms from Bardakov and Elhamdadi's X to the transpositions of S₄ under conjugation, and checks that X is not medial and that its six right translations are distinct.
  - Controls: the basis elements are integral idempotents; the trivial quandle of order 6 has no nonzero solution of augmentation 0; a table with one right translation altered is not isomorphic to the transposition class.
- **The rest of the Scholar citer list (December 3, 2026).** Scholar's list of works citing 2207.09257 shows "About 20 results" on two pages. Besides papers already named above, it contains two restatements of the conjecture and three more items. The four with text were searched for the same terms as above. In the book, which uses conjugation quandles throughout, only the hits for augmentation, A₅, alternating, simple group, Conjecture 6.2 and non-zero idempotent were read in context; in the other three, every hit was.
  - **Valeriy G. Bardakov, Mohamed Elhamdadi and Mahender Singh,** *Yang–Baxter Equation and Related Algebraic Structures*, [arXiv:2506.23175](https://arxiv.org/abs/2506.23175) (June 29, 2025), a 338-page book. Page 235 restates the conjecture, citing ENS Conjecture 6.2: "Conjecture 12.41. Any non-zero idempotent of the integral quandle ring of a quandle has augmentation value 1." The book names A₅ only in passages on groups and quandle homology, not on idempotents.
  - **Dipali Swain,** *Quandle Rings, Idempotents and Cocycle Invariants of Knots* (PhD dissertation, University of South Florida, 2024, [digitalcommons.usf.edu/etd/10249](https://digitalcommons.usf.edu/etd/10249/)). Page 50: "Conjecture 3.6.1. Every non-zero idempotent of a quandle ring has augmentation value one." This version drops "integral" and names no coefficient ring. The dissertation does not mention A₅.
  - **Valeriy G. Bardakov, Tatiana A. Kozlovskaya and Dmitry V. Talalaev,** *Self-distributive algebras and bialgebras*, [arXiv:2501.19152](https://arxiv.org/abs/2501.19152) (version 2, May 14, 2025). It cites ENS for the enhancements of link colorings (page 4) and does not state the conjecture.
  - **Valeriy G. Bardakov, Tatiana A. Kozlovskaya, Alexander S. Panasenko and Dmitry V. Talalaev,** *2-dimensional self-distributive non-counital bialgebras and knot invariants*, [arXiv:2502.16875](https://arxiv.org/abs/2502.16875) (February 24, 2025). It recalls that idempotents of k[Q] have augmentation 0 or 1 (page 4), and its idempotents of arbitrary augmentation live in 2-dimensional algebras on which ε is not a homomorphism, so not in quandle rings. It does not state the conjecture.
  - **Mohamed Elhamdadi and Brooke Jones,** "Quandles, Knots, Quandle Rings and Graphs", a chapter in *Algebra without Borders* (Springer, 2023). Not read.
  - Not read for this question: Lực Ta's paper on generalized Legendrian racks, Idrissa Ba and Mohamed Elhamdadi's *Knot groups, quandle extensions and orderability*, Elhamdadi, Fernando and Goonewardena's *Classification of connected shelves*, and an entry for Elhamdadi's *Quandles, Homology and Quandle Rings* (2025) with no text. The remaining entries are journal or translated versions of papers named above.
- **lefttosolve.** lefttosolve.com/p/arxiv-2610.20306 and /p/arxiv-2207.09257 return 404 (rechecked December 2, 2026). A pull-request search of lefttosolve2/open-math-agents for either id found none. A clone of that repository made on December 3, 2026 has 16,520 statement files and none for either id.
- **MathOverflow.** A web search found no thread on idempotents of quandle rings.
- **MathDB.** Problem [406510](https://mathdb.com/p/406510), "Kaplansky-type zero-divisor and augmentation conjectures for quandle rings", read on December 3, 2026, states the augmentation conjecture over an integral domain (the augmentation ideal contains no nonzero idempotent) and is marked "OPEN · PROGRESS REPORTED", with no solutions posted.
- **GitHub and Zenodo.** Issue [the-omega-institute/trureturing#16112](https://github.com/the-omega-institute/trureturing/issues/16112), "Resolve ENS Conjecture 6.2 on integral quandle-ring augmentation", opened October 13, 2026, is an open registration, still with no comments on December 3, 2026. It says that the registration establishes no complete proof or exact integral counterexample.
  - Javiops/conjeturas-resultados (`results/`, `lean/Conjeturas/`) and mxym/math have no quandle-ring material.
  - On December 3, 2026 Zenodo's search returned 12 records for "quandle" and, for "quandle ring", "quandle rings", "quandle algebra" or "quandle algebras", only Zhang's record above. DataCite, which also indexes arXiv, returned 487 records for "quandle"; among its 22 for "quandle ring", "quandle rings" or "quandle algebra", the only Zenodo DOIs are the two of Zhang's record.

## Credit

Conjecture 6.2 and the definitions are due to Mohamed Elhamdadi, Brandon Nunez and Mahender Singh. The restatement and the medial-case theorem are due to Lực Ta.

Found autonomously by the frozen version-2 pipeline ([cited-open-conjectures](https://github.com/incrediblecrab/armchair-mathematics/tree/cited-open-conjectures/results/cited-open-conjectures), run [targets/c0413-r1](https://github.com/incrediblecrab/armchair-mathematics/tree/cited-open-conjectures/results/cited-open-conjectures/targets/c0413-r1)) given only the citing paper (Ta, arXiv:2610.20306v1, Conjecture 1.2) and the label, then checked by hand; not refereed.
