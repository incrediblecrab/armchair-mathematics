# Partly known: Schur positivity of Makhlin's Hall–Littlewood polynomials at −t fails in six variables

**Witness:** n = 6, λ = (10, 8, 6, 4, 2, 0): the coefficient of s₍₆,₆,₆,₄,₄,₄₎ in P_λ(x₁, …, x₆; −t) is t⁸ + 2t⁹ + 3t¹⁰ − t¹¹ [computation]; its t¹¹ coefficient is −1 [Lean].

**Partly known.** The failure had already been computed in geometric language. Cris Negron and Travis Schedler ([arXiv:1809.08715v2](https://arxiv.org/abs/1809.08715v2), Remark 2.2, page 6; Adv. Math. 364 (2020) 106978) report that "A. Knutson provided Macaulay2 code which demonstrates that for n = 6, the Euler characteristic of an isotypic component of H*(∧⁴T_{G/B}) under the action of G is negative", for G = GL_n and B a Borel subgroup. Pieter Belmans and Maxim Smirnov ([arXiv:1911.09414](https://arxiv.org/abs/1911.09414), pages 5–6; Doc. Math. 28 (2023) 11–53) attribute these computations to Knutson and Schedler. Through the translation in "The geometric reading" below, that remark is a negative Schur coefficient in the t¹¹ term of P_λ(x; −t) for our λ. The translation is our argument; neither source states it for the finite flag variety. What is ours: the Hall–Littlewood phrasing, the named Schur term s_(6,6,6,4,4,4), the full polynomial t⁸ + 2t⁹ + 3t¹⁰ − t¹¹, and the Lean proof.

**Lean-validated.** The Lean proof below proves that the t¹¹ coefficient is −1, which is enough to refute the conjecture; it builds on GitHub Actions with only the standard axioms (`lean.yml` on main, run 46967257348). The full polynomial is a computation.

**In plain words:** In 2014 Igor Makhlin asked about a polynomial P_λ(x₁, …, xₙ; t) in n variables, the Hall–Littlewood polynomial built from a sequence λ whose entries drop by at least 2 at each step. He asked whether, after replacing t by −t, every coefficient is a polynomial in t with nonnegative coefficients. Richard Stanley replied that something stronger seemed true: expanded in Schur polynomials, the coefficients should be polynomials in t with nonnegative coefficients. That stronger guess fails in six variables, as a computation by Allen Knutson in geometric language had already shown (below). For λ = (10, 8, 6, 4, 2, 0) the coefficient of the Schur polynomial s_(6,6,6,4,4,4) is t⁸ + 2t⁹ + 3t¹⁰ − t¹¹. Makhlin's own, weaker question is not refuted.

## The statement

**Igor Makhlin,** MathOverflow question [190646](https://mathoverflow.net/questions/190646), *On a positivity property of Hall–Littlewood polynomials* (posted December 13, 2014), read through the Stack Exchange API. The revised question reads: "Consider a sequence of nonnegative integers λ = (λ_1, …, λ_n) with λ_i ≥ λ_{i+1} + 2 (the weight λ − 2ρ is dominant, in terms of gl_n weights). Next, consider the polynomial P_λ(x_1, …, x_n; t) = Σ_{σ∈S_n} σ(x_1^{λ_1} … x_n^{λ_n} ∏_{i<j} (x_i − t x_j)/(x_i − x_j))." He adds that "This can, probably, be rightfully referred to as the Hall-Littlewood polynomial (all parts are distinct, so no normalization is needed)", and: "I'm just trying to accentuate the fact that I'm concerned with this specific polynomial, not an element of Λ_{ℂ[t]}."

So the polynomial has exactly n variables, n being the length of the sequence, and a last entry 0 is allowed after an entry of at least 2.

**Richard Stanley,** comment of December 21, 2014, on the same question: "Some random checking suggests that an even stronger statement is true: under your condition on λ, the expansion of P_λ(x;−t) in terms of Schur functions has coefficients that are polynomials in t with nonnegative coefficients."

- On December 23, 2014, Stanley proved the claim when every gap is at least n − 1. Through the geometric reading below, this case also follows from a vanishing theorem of Henning Haahr Andersen and Jens Carsten Jantzen (Math. Ann. 269 (1984) 487–525): K. Paramasamy ([arXiv:math/0406567](https://arxiv.org/abs/math/0406567), Corollary 6 and Remark 7; Proc. Indian Acad. Sci. Math. Sci. 114, 123–140) states that H^{p,q}(G/B, L(λ)) = 0 for all q ≥ 1 and p ≥ 0 when every fundamental-weight coordinate of λ is at least h − 1, and attributes the argument to Andersen and Jantzen. For GL_n the Coxeter number h is n, so the condition is that every gap is at least n − 1.
- On December 24, 2014, Makhlin added that "the coefficient of each t^i in P_λ(x;−t) is the character of a certain finite-dimensional gl_n-rep (as the mentioned argument shows)". A character is Schur-positive, so this would imply Stanley's statement. It is exactly the geometric reading below, and the λ below breaks it: its t¹¹ coefficient is an Euler characteristic with a negative Schur coefficient, so it is not the character of a representation.

**The citing paper.** Bhattacharya, Dai, Hou and Tong, [arXiv:2610.41155v1](https://arxiv.org/abs/2610.41155v1) (October 30, 2026), §1.3, rendered page 3, lists the conjecture as open: "R. Stanley conjectures in a response in that same post that in fact under those conditions P_λ(−t) is Schur positive." Its paraphrase treats P_λ as a symmetric function in infinitely many variables. That drops the fixed number of variables, and under that reading the statement fails already for λ = (3, 1). That failure is not a counterexample to Stanley, whose statement is in n variables (see Provenance).

## The counterexample

Take n = 6 and λ = (10, 8, 6, 4, 2, 0). Every gap is 2, and the last entry 0 is a nonnegative integer, so λ satisfies Makhlin's condition. It is the smallest such λ of length 6.

Let Δ = ∏_{i<j} (x_i − x_j) and δ = (5, 4, 3, 2, 1, 0).

- σ(Δ) = sign(σ) Δ, so the defining sum gives Δ · P_λ(x; −t) = Alt(x^λ ∏_{i<j} (x_i + t x_j)), where Alt(f) = Σ_σ sign(σ) σ(f).
- The Schur polynomial in six variables is s_µ = Alt(x^{µ+δ}) / Δ (Jacobi's bialternant formula).
- Alt(x^{ν+δ}) has exactly one monomial whose exponent is strictly decreasing, namely x^{ν+δ} itself. So in any expansion P_λ(x; −t) = Σ c_ν(t) s_ν over partitions ν, the coefficient c_µ is the coefficient of x^{µ+δ} in Alt(x^λ ∏_{i<j} (x_i + t x_j)).

For µ = (6, 6, 6, 4, 4, 4), µ + δ = (11, 10, 9, 6, 5, 4), and the coefficient is **t⁸ + 2t⁹ + 3t¹⁰ − t¹¹**. At t¹¹ it is a signed count:

- Each term of the expansion of ∏_{i<j} (x_i + t x_j) is a choice, for each of the 15 pairs i < j, of x_i or t x_j. A term of t-degree 11 takes x_i from exactly four pairs.
- If every pair supplied t x_j, the exponent would be λ + (0, 1, 2, 3, 4, 5) = (10, 9, 8, 7, 6, 5). Each of the four pairs moves one unit from position j to position i.
- Of the C(15, 4) = 1365 choices, 26 give an exponent that sorts to (11, 10, 9, 6, 5, 4) by an even permutation and 27 by an odd one. So the t¹¹ coefficient is 26 − 27 = −1.

Its t¹¹ coefficient is negative, so the expansion does not have coefficients in ℕ[t]. Even the weaker reading "nonnegative for every t ≥ 0" fails, since 1 + 2t + 3t² − t³ < 0 for t > 3.63.

## The geometric reading

**[written; our argument, not checked by a specialist]** Let G = GL₆, B a Borel subgroup and X = G/B, the flag variety, of dimension 15. Half the sum of the positive roots is ρ, with 2ρ = (5, 3, 1, −1, −3, −5), so λ = (10, 8, 6, 4, 2, 0) is 2ρ twisted by det⁵. Write L_λ for the line bundle of weight λ and Ω^j for the bundle of j-forms on X.

- Expanding ∏_{i<j} (x_i + t x_j) over sets of positive roots and applying the Weyl character formula identifies the t^j coefficient of P_λ(x; −t) with the G-equivariant Euler characteristic Σ_q (−1)^q H^q(X, Ω^j ⊗ L_λ), up to the det⁵ twist.
- Ω¹¹ ≅ ∧⁴T_X ⊗ K_X and K_X ≅ L_{−2ρ}, so Ω¹¹ ⊗ L_{2ρ} ≅ ∧⁴T_X.
- So the Schur coefficients of the t¹¹ term are the Euler characteristics of the isotypic components of H*(X, ∧⁴T_X), the quantity in Knutson's remark. His computation found a negative one; ours names it, s_(6,6,6,4,4,4) with coefficient −1, and Lean proves that value.

The sources state the remark for the flag variety and its tangent bundle, not for Hall–Littlewood polynomials; the dictionary between the two is ours. We did not check which of an isotypic component and its dual carries the sign under the conventions of each source.

## How it was checked

`src/final_check.py` uses only the Python standard library. It runs within the 300-second sandbox on GitHub Actions.

- **Route A (antisymmetrisation).** It expands x^λ ∏_{i<j} (x_i + t x_j) exactly (8072 terms), sorts every exponent with its sign, and reads off all Schur coefficients. There are 247 Schur terms. The coefficient of s_λ is 1, and s_(6,6,6,4,4,4) is the only term with a negative coefficient: t⁸ + 2t⁹ + 3t¹⁰ − t¹¹.
- **Route A′ (the signed count).** Separate code counts the 1365 four-element sets of pairs: 26 even and 27 odd. The same count agrees with route A at t¹¹ for all 247 Schur terms.
- **Route B (no antisymmetrisation).** It evaluates the defining sum over all 720 permutations of the rational function, P_λ(x; −t), at three random exact rational points (x, t). It compares that value with Σ c_µ(t) s_µ(x), where each s_µ is a ratio of two determinants. All three points agree exactly.
- **Planted defects.** With +t¹¹ in place of −t¹¹ on s_(6,6,6,4,4,4), every point of route B disagrees. The admissibility check rejects (10, 8, 6, 4, 3, 0).

Gate output on GitHub Actions (December 2, 2026): 12 passed, 2 skipped. The sandbox receives the script alone, so its two checks against the Lean file (`lean/HallLittlewoodSchur/Coefficient.lean`) were skipped there, and they have not been run anywhere else.

## Lean

`lean/` is a Lake project on the repository's pin (Lean v4.36.0, Mathlib fc4f59e577fe).

**The statement.** `HallLittlewoodSchur/Statement.lean` works over ℤ[t][x₁, …, xₙ] (`MvPolynomial (Fin n) (Polynomial ℤ)`) and its field of fractions, the rational functions in x and t.

- `P lam s` is Makhlin's sum written out literally as a rational function: Σ_σ σ(x^λ) ∏_{i<j} (x_{σ(i)} − s x_{σ(j)}) / (x_{σ(i)} − x_{σ(j)}), with σ acting by x_i ↦ x_{σ(i)}. So P_λ(x; −t) is `P lam (-X)`. Nothing is divided in the polynomial ring, so the division needs no separate existence or uniqueness argument.
- `schur μ` is Jacobi's bialternant Alt(x^{μ+δ}) / Δ, with Δ = ∏_{i<j} (x_i − x_j), Alt(f) = Σ_σ sign(σ) σ(f) and δ = (n − 1, …, 0). Since Alt(x^δ) = det(x_i^{n−j}) = Δ, this is the standard normalisation. Mathlib has no Schur polynomials in finitely many variables.
- `StanleyConjecture`: for every n and every λ : Fin n → ℕ with λ_i ≥ λ_{i+1} + 2, there are c_µ ∈ ℕ[t] (a finitely supported `(Fin n → ℕ) →₀ Polynomial ℕ`), indexed by weakly decreasing µ, that is, partitions with at most n parts, such that P_λ(x; −t) = Σ_µ c_µ(t) s_µ.

**The proof.**

- `vdm_mul_P`: Δ · P_λ(x; s) = Alt(x^λ ∏_{i<j} (x_i − s x_j)). The key step is σ(Δ) = sign(σ) Δ, proved from Mathlib's Vandermonde determinant and `Matrix.det_permute`.
- `vdm_mul_schur`: Δ · s_µ = Alt(x^{µ+δ}).
- `Cf v` is the coefficient of x^{(11,10,9,6,5,4)} in Alt(x^v). `Cf_swap`, `Cf_eq_zero_of_eq`, `Cf_m0` and `Cf_strictAnti` prove that it is alternating, vanishes on repeated entries, and equals [v = (11,10,9,6,5,4)] on strictly decreasing v.
  - So `Cf_partition` holds: in any expansion over partitions, only µ = (6,6,6,4,4,4) contributes to that monomial, with coefficient 1.
- `altEval` sorts v by adjacent swaps, flipping the sign at each one. `altEval_spec` proves it computes `Cf`.
- `g_expand` expands x^λ ∏_{i<j} (x_i + t x_j) over all sets of pairs that supply t x_j.
- `coeff_target`: the t¹¹ coefficient of the x^{(11,10,9,6,5,4)} coefficient of Alt(x^λ ∏_{i<j}(x_i + t x_j)) is −1.
  - Its only computation is `altEval_sum`, a `decide +kernel` over the 1365 sets of eleven pairs.
  - The sum is taken in `WithTop ℤ`, so the value −1 also certifies that every evaluation finished.
- `not_stanleyConjecture`: `¬ StanleyConjecture`, at n = 6 and λ = (10, 8, 6, 4, 2, 0).

The formal statement is Stanley's Schur-positivity claim only. Makhlin's monomial question is neither stated nor refuted.

No `native_decide`, `sorry` or new axiom is used. `HallLittlewoodSchur/Audit.lean` fails the build otherwise. Its output in the repository's Lean build on main (`lean.yml`, GitHub Actions run 46967257348, December 2, 2026):

```
HallLittlewoodSchur.vdm_mul_P depends on: [propext, Classical.choice, Quot.sound]
HallLittlewoodSchur.vdm_mul_schur depends on: [propext, Classical.choice, Quot.sound]
HallLittlewoodSchur.altEval_spec depends on: [propext, Classical.choice, Quot.sound]
HallLittlewoodSchur.altEval_sum depends on: [propext, Classical.choice, Quot.sound]
HallLittlewoodSchur.coeff_target depends on: [propext, Classical.choice, Quot.sound]
HallLittlewoodSchur.Cf_partition depends on: [propext, Classical.choice, Quot.sound]
HallLittlewoodSchur.not_stanleyConjecture depends on: [propext, Classical.choice, Quot.sound]
```

Planted defects: the same file with the kernel sum claimed as +1 fails in the kernel, and a `sorry` theorem fails the audit (exit 1).

## What is not claimed

- **Makhlin's question is not refuted.** He asked whether P_λ(x; −t) has nonnegative coefficients in the monomial basis. The hand check computed all 1206 monomial coefficients for this λ, using Kostka numbers, and found every one a polynomial in t with nonnegative coefficients. This gate does not recheck that. The formal statement on lefttosolve.com (`mo-190646`, below) is Makhlin's monomial question, and this counterexample does not settle it.
- Nothing is claimed about the symmetric-function reading in infinitely many variables, beyond the remark above.
- n = 6 is the first length at which a failure is possible among the cases checked. The hand check found no failure for n = 2, …, 5 with λ₁ at most 14, 13, 11 and 10 (458 sequences). That is small-range evidence. Longer or larger λ were not searched.
- This is unrefereed, and has not been seen by Stanley, Makhlin or a specialist.

## Provenance

The counterexample was found by the frozen version-2 pipeline ([cited-open-conjectures](https://github.com/incrediblecrab/armchair-mathematics/tree/cited-open-conjectures/results/cited-open-conjectures), run [targets/c0061-r2](https://github.com/incrediblecrab/armchair-mathematics/tree/cited-open-conjectures/results/cited-open-conjectures/targets/c0061-r2)), then checked by hand.

The human input was a correction to the statement. Round 1 of the pipeline (run c0061) worked from the citing paper's paraphrase, which drops Makhlin's fixed number of variables. It returned λ = (3, 1), whose negative coefficient sits on s_(1,1,1,1). In Makhlin's setting that needs four variables, and (3, 1, 0, 0) breaks the gap condition, so it refutes only the paraphrase. A person then wrote `statement-corrected.md`, restoring Makhlin's n-variable polynomial and quoting his question and Stanley's comment. Run c0061-r2 used that corrected statement and found the six-variable counterexample above without further help.

## Prior work checked (December 2, 2026)

- **Geometry (found by a literature audit on December 3, 2026; missed by the searches below).** Negron and Schedler, [arXiv:1809.08715v2](https://arxiv.org/abs/1809.08715v2), Remark 2.2, page 6, report Allen Knutson's Macaulay2 computation for n = 6; Belmans and Smirnov, [arXiv:1911.09414](https://arxiv.org/abs/1911.09414), pages 5–6, attribute the type A computations to Knutson and Schedler and say that in type A the non-vanishing starts in rank 5. Credited at the top.
- **MathOverflow.** Question 190646 has 2 answers and 12 comments, with last activity on February 14, 2019. No answer or comment reports a failure under the gap condition. The linked question 341492 (2019) is about the transition matrix, not positivity.
- **lefttosolve.** [lefttosolve.com/p/mo-190646](https://lefttosolve.com/p/mo-190646) lists the problem as open, with nobody having solved it (rechecked December 2, 2026). Its formal statement `statements/mo-190646.lean`, added by lefttosolve2/open-math-agents pull request [#122846](https://github.com/lefttosolve2/open-math-agents/pull/122846) (merged December 1, 2026), is Makhlin's monomial version: all coefficients of P with P · Δ = Alt(…) are nonnegative. This λ does not refute it.
- **Papers.** Feigin and Makhlin ([arXiv:1505.04269](https://arxiv.org/abs/1505.04269)) make no positivity claim for P_λ(−t). arXiv:2610.41155v1 (only version 1) and the symmetric functions catalogue list Stanley's conjecture as open.
- **GitHub.** No issue or pull request mentioning Makhlin or 190646 in this sense was found in:
  - the-omega-institute/trureturing;
  - 1337isnot1337/solved-conjectures;
  - mxym/math;
  - Javiops/conjeturas-resultados;
  - s66lem/conjectures;
  - kolinhuang0427/open-math-results.
- **Not searched.** Papers citing the MathOverflow post (no citation index covers it), and OpenAlex.

## Credit

The question is Igor Makhlin's and the conjecture is Richard Stanley's (MathOverflow 190646). The computation for n = 6 in geometric language is Allen Knutson's, reported by Cris Negron and Travis Schedler and by Pieter Belmans and Maxim Smirnov. The citation is due to Bhattacharya, Dai, Hou and Tong. The counterexample was found by an automated search, after a person corrected the statement, and checked by hand; not refereed.
