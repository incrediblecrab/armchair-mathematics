# Partly known: Schur positivity of Makhlin's Hall–Littlewood polynomials at −t fails in six variables

**Witness:** n = 6, λ = (10, 8, 6, 4, 2, 0): the coefficient of s₍₆,₆,₆,₄,₄,₄₎ in P_λ(x₁, …, x₆; −t) is t⁸ + 2t⁹ + 3t¹⁰ − t¹¹ [computation]; its t¹¹ coefficient is −1 [Lean]. For Makhlin's own monomial question, n = 12, λ = (22, 20, …, 2, 0): the coefficient of (x₁⋯x₁₂)¹¹ t³⁰ in P_λ(x₁, …, x₁₂; −t) is −18,757,452,859,977,172,637,621,779 [computation]; Lean proves only that this value would refute the question, not the value.

**Partly known.** The failure had already been computed in geometric language. Cris Negron and Travis Schedler ([arXiv:1809.08715v2](https://arxiv.org/abs/1809.08715v2), Remark 2.2, page 6; Adv. Math. 364 (2020) 106978) report that "A. Knutson provided Macaulay2 code which demonstrates that for n = 6, the Euler characteristic of an isotypic component of H*(∧⁴T_{G/B}) under the action of G is negative", for G = GL_n and B a Borel subgroup. Pieter Belmans and Maxim Smirnov ([arXiv:1911.09414](https://arxiv.org/abs/1911.09414), pages 5–6; Doc. Math. 28 (2023) 11–53) attribute these computations to Knutson and Schedler. Through the translation in "The geometric reading" below, that remark is a negative Schur coefficient in the t¹¹ term of P_λ(x; −t) for our λ. The translation is our argument; neither source states it for the finite flag variety. What is ours: the Hall–Littlewood phrasing, the named Schur term s_(6,6,6,4,4,4), the full polynomial t⁸ + 2t⁹ + 3t¹⁰ − t¹¹, and the Lean proof.

**Lean-validated.** The Lean proof below proves that the t¹¹ coefficient is −1, which is enough to refute the conjecture; it builds on GitHub Actions with only the standard axioms (`lean.yml` on main, run 46967257348). The full polynomial is a computation.

**Makhlin's own question: not yet verified in Lean, so not yet a validated result.** For Makhlin's weaker question, whether every monomial coefficient is nonnegative, a hand-checked computation gives a negative coefficient in twelve variables ("Makhlin's question in twelve variables" below). The value comes from two forms of Macdonald's branching rule, each implemented twice. In Lean, only the reduction is proved: the formal question fails if that one coefficient has the computed value. The value itself is not proved in Lean.

**In plain words:** In 2014 Igor Makhlin asked about a polynomial P_λ(x₁, …, xₙ; t) in n variables, the Hall–Littlewood polynomial built from a sequence λ whose entries drop by at least 2 at each step. He asked whether, after replacing t by −t, every coefficient is a polynomial in t with nonnegative coefficients. Richard Stanley replied that something stronger seemed true: expanded in Schur polynomials, the coefficients should be polynomials in t with nonnegative coefficients. That stronger guess fails in six variables, as a computation by Allen Knutson in geometric language had already shown (below). For λ = (10, 8, 6, 4, 2, 0) the coefficient of the Schur polynomial s_(6,6,6,4,4,4) is t⁸ + 2t⁹ + 3t¹⁰ − t¹¹. Makhlin's own, weaker question seems to fail too, in twelve variables: for λ = (22, 20, …, 2, 0), a computation gives one negative monomial coefficient of P_λ(x₁, …, x₁₂; −t). A computer found it and a second computation confirmed it, but Lean does not yet check that number, only the logic around it, so this is not yet a validated result.

## The statement

**Igor Makhlin,** MathOverflow question [190646](https://mathoverflow.net/questions/190646), *On a positivity property of Hall–Littlewood polynomials* (posted December 13, 2014), read through the Stack Exchange API. The revised question reads: "Consider a sequence of nonnegative integers λ = (λ_1, …, λ_n) with λ_i ≥ λ_{i+1} + 2 (the weight λ − 2ρ is dominant, in terms of gl_n weights). Next, consider the polynomial P_λ(x_1, …, x_n; t) = Σ_{σ∈S_n} σ(x_1^{λ_1} … x_n^{λ_n} ∏_{i<j} (x_i − t x_j)/(x_i − x_j))." He adds that "This can, probably, be rightfully referred to as the Hall-Littlewood polynomial (all parts are distinct, so no normalization is needed)", and: "I'm just trying to accentuate the fact that I'm concerned with this specific polynomial, not an element of Λ_{ℂ[t]}." His question itself: "Anyway, I strongly believe that with our assumption on λ in place the polynomial P_λ(x_1, …, x_n; −t) has positive coefficients. As I mentioned in the first version, this is confirmed by my observations and a certain geometrical argument."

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

## Makhlin's question in twelve variables

**The reading.** "Has positive coefficients" is read as: P_λ(x₁, …, xₙ; −t) is a polynomial in ℤ[t][x₁, …, xₙ] and the coefficient of every monomial x^α t^k is nonnegative. Zero coefficients have to be allowed, since every polynomial has monomials with coefficient 0. This is also the formal statement on lefttosolve.com (`mo-190646`). The polynomial must have exactly n variables, as above: padding λ with zeros breaks the gap condition.

**The witness [computation].** Take n = 12 and λ = (22, 20, 18, …, 2, 0), so every gap is 2, as the question requires. In P_λ(x₁, …, x₁₂; −t), the coefficient of (x₁ x₂ ⋯ x₁₂)¹¹ is a polynomial in t of degree at most 66.

- Its t³⁰ coefficient is **−18,757,452,859,977,172,637,621,779**.
- Its t⁰ coefficient is 32,834,193,098,697,741,359,313, the Kostka number K_{λ,(11¹²)}, and its t²⁹ coefficient is 374,788,676,306,364,574,513,742,376.
- The t⁰ value has an independent check. At t = 0, P_λ(x₁, …, x₁₂; −t) is s_λ = ∏_{i<j} (x_i³ − x_j³)/(x_i − x_j) = ∏_{i<j} (x_i² + x_i x_j + x_j²), and OEIS [A007081](https://oeis.org/A007081) gives a(n) as the coefficient of (x₁⋯xₙ)ⁿ⁻¹ in that product. Its a(12) (offset 0) equals the t⁰ value digit for digit. This checks only the t⁰ end, not the t³⁰ value.
- All 67 coefficients, t⁰ to t⁶⁶, were later computed on the runner (December 3, 2026, in C, modulo primes with Chinese remaindering) [computation]. Exactly seven are negative, t³⁰ to t³⁶: −18757452859977172637621779, −49518482066716787378046987, −25825315017671706927276361, −9416973730882108852586199, −2691367850172164404603092, −589356104397742177819406 and −76132613375760132624598. The t²⁹ and t³⁰ values match the hand check's.
- **Two independent checks on the whole polynomial [computation].** At t = 1 the polynomial is ∏_{i<j}(x_i + x_j)², so the sum of all 67 coefficients is the coefficient of (x₁⋯x₁₂)¹¹ in that product; Jeralds's identity above says the same, as the zero-weight multiplicity of V(ρ) ⊗ V(ρ). The computed sum is 31941407692847758201303724506112, which equals OEIS A007080(12) (labelled Eulerian digraphs on 12 nodes), and the t⁰ coefficient equals A007081(12). The computed sums for every n from 3 to 12 equal A007080(n) term by term, and the t⁰ coefficients for n = 11 and 12 equal A007081(11) and A007081(12), checked against the OEIS b-files on December 3, 2026; for n = 3 to 7 the sums were also checked against a direct expansion of the product. At t = −1 the coefficient vanishes, and the computed alternating sum is 0. These are two linear relations on the computation as a whole, not a check of t³⁰ alone, and degrees 31 to 66 come from one implementation.

**How it was computed.** Brute-force symmetrisation over the 12! = 479,001,600 permutations is out of reach, so the coefficient was computed by Macdonald's branching rules (*Symmetric Functions and Hall Polynomials*, Chapter III, (5.11′)), a recursion over Gelfand–Tsetlin patterns, in exact integer arithmetic.

- The ψ-form expands P directly. The φ-form expands Q_λ and divides by b_λ = (1 − t)¹¹. Each was implemented in Python and again in C (modulo six primes with Chinese remaindering, plus one prime as a check), all run on GitHub Actions.
- At n = 12, the two forms agree on t⁰ to t³⁰. The dynamic programme has 4.0 × 10⁸ transitions.
- Validation:
  - Both forms agree with brute-force symmetrisation of the defining sum at every partition weight for λ = (4,2,0), (5,2,0), (6,4,2,0), (6,3,1,0) and (5,3,1,0).
  - They reproduce Stanley's P_(2,2) from the thread.
  - At n = 6, the Schur coefficients above times Kostka numbers equal the branching value at all 338 partition weights.
  - The two forms agree for every n ≤ 11 at the weight ((n − 1)ⁿ).

**Fewer variables [computation].** For λ = (2n − 2, …, 2, 0) at the weight ((n − 1)ⁿ), no coefficient is negative for n ≤ 11, in any degree. For n ≤ 7 no coefficient is negative at any weight. A separate search script, written on December 3, 2026 for the ψ-form, found none at any of the 5,302 partition weights for n = 8, nor at the 24,796 lexicographically highest of the 26,376 for n = 9; it stopped at its time limit, and a later run on December 3 covered the remaining weights for n = 9, again with nothing negative. Its n = 9 polynomial at ((n − 1)ⁿ) matches the hand check's exactly. It was not otherwise rechecked. So in this family, at this weight, no length below 12 gives a negative coefficient. Other λ (apart from λ = 2δ + μ for n = 6 with |μ| ≤ 6, n = 7 with |μ| ≤ 4 and n = 8 with |μ| ≤ 2, where nothing negative appeared), and the remaining weights for n = 10 and 11, were not searched by the hand check or that script, so a failure in fewer than twelve variables is not ruled out.

**The geometric reading [written; not checked by a specialist].** With G = SL₁₂, B a Borel subgroup and T the tangent bundle of G/B, the Weyl character formula writes P_λ(x; −t) as Σ_w w(e^{2ρ} ∏_{α>0} (1 + t e^{−α})/(1 − e^{−α})). Its t^k coefficient is then the G-equivariant Euler characteristic of ∧^{66−k} T on G/B. The identity is not ours: Feigin and Makhlin ([arXiv:1505.04269v4](https://arxiv.org/abs/1505.04269v4), pages 2–3) state that for the affine flag variety F, Σ_{i,j} (−1)^i t^j char H^i(F, Ω^j ⊗ L_λ) is W_λ(−t) P_λ(−t). This folder uses only its finite-type analogue at λ = 2ρ, through Ω^j ⊗ L_{2ρ} ≅ ∧^{66−j} T. Only the two ends of that identification were checked: t⁰ matches the line bundle L_{2ρ} = ∧⁶⁶T, and t⁶⁶ the trivial bundle.

- On that reading, the zero weight space of χ(SL₁₂/B, ∧³⁶T) has negative dimension, so some odd cohomology group H^{odd}(SL₁₂/B, ∧³⁶T) is nonzero.
- Higher cohomology of polyvector fields on G/B is known to occur. In type D₄, H¹(G/B, ∧³T) = V(ϖ₂) (Jeralds, [arXiv:2404.10266](https://arxiv.org/abs/2404.10266), Example 4.9(b); PAMS 153 (2025)). The six-variable Schur failure above is the type A case found by Knutson.
- Summed over all degrees there is no sign problem. At t = 1, P_λ(x; −1) = ∏_{i<j} (x_i + x_j)², since ∏_{i<j} (x_i + x_j) is symmetric and equals s_(11,10,…,0); up to a power of the determinant this is the character of V(ρ) ⊗ V(ρ). Jeralds (Corollary 4.3 and the proof of Proposition 4.6, pages 8–9) shows that V(ρ) ⊗ V(ρ) = Σ_i (−1)^i H^i(G/B, ∧^•T) as virtual modules, and is an honest module. So on this reading the sum of all the t^k coefficients is an honest character, and negativity can only come from the grading by k.
- No source we found reports a negative weight multiplicity of a graded piece in type A.

**Caveats.**
- Every computation of the n = 12 value uses Macdonald's branching rules, in two forms and several implementations. Agreement with the defining sum was checked directly only up to n = 4, and through the Schur route at n = 6.
- No third method (Schur coefficients times Kostka numbers, or the Euler characteristic) was run at n = 12.
- The value is not proved in Lean (see Lean below).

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
- `MakhlinMonomial`: for every n and every such λ, there is p in ℤ[t][x₁, …, xₙ] with p = P_λ(x; −t) as rational functions and every coefficient of x^α t^k in p nonnegative. It asserts that P_λ(x; −t) is a polynomial, which is classical, and is otherwise Makhlin's question. An "every p" form would be vacuous unless polynomiality were proved, so it is not used.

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

`¬ StanleyConjecture` is proved in full. `MakhlinMonomial` is stated but not refuted: only the reduction below is proved.

**Makhlin's question: partial** (`HallLittlewoodSchur/Makhlin.lean`).

- `vdm_mul_iff`: p = P_λ(x; −t) as rational functions exactly when Δ · p = Alt(x^λ ∏_{i<j} (x_i + t x_j)) (`numer lam`), for every n and λ. After this, the question involves no rational functions.
- `admissible_lam12`: λ = (22, 20, …, 2, 0) satisfies the gap condition, in 12 variables.
- `WitnessValue` is the one input **not proved**: every p with Δ · p = Alt(x^λ ∏_{i<j} (x_i + t x_j)) has coefficient −18757452859977172637621779 at (x₁⋯x₁₂)¹¹ t³⁰. It is a hypothesis, stated as a `def … : Prop`, not an axiom.
- `not_makhlinMonomial_of_witnessValue`: `WitnessValue → ¬ MakhlinMonomial`.
- `P_lam3` checks the conventions at n = 3. It proves from the definition that P_(4,2,0)(x₁, x₂, x₃; −t) is `p3`, the polynomial computed outside Lean by brute-force symmetrisation. The (x₁x₂x₃)² coefficient written in `p3`, 3 + 4t + 2t² + t³, is also the branching code's value at n = 3. So the reading of P and of t ↦ −t agrees with the one the n = 12 computation used. No Lean theorem extracts that coefficient from `p3`; it is read off the definition. The proof of `vdm_mul_p3` was drafted with GPT-6.2 Astra.

What is missing is a kernel-checked evaluation of one coefficient of a 12-variable polynomial. Two things block it.

- **Kernel cost.** We wrote the branching recursion as a kernel-reducible function on lists and timed `decide +kernel` at the weight ((n − 1)ⁿ) on GitHub Actions. It took 0.65 s at n = 5 (146 transitions) and 7.7 s at n = 6 (962 transitions). At n = 7 (7,167 transitions) it exceeded the kernel's recursion depth. The transition count grows about ninefold per step in n: 57,599, 490,920 and 4.4 × 10⁶ for n = 8, 9 and 10, and 4.0 × 10⁸ at n = 12. At the n = 6 rate of about 8 ms per transition, n = 12 would take about 37 days of kernel time. A version a hundred times faster would still need about nine hours, beyond both the 30-minute Lean sandbox and the six-hour limit of a GitHub Actions job.
- **The branching rule is not formalized.** A search of Mathlib's source found no Hall–Littlewood polynomials. Macdonald proves the rule through the Q-functions and the Cauchy identity, not directly from the symmetrisation, and the intermediate partitions have repeated parts, so the normalised P_µ is needed.

A cheaper witness would avoid both blocks. None was found for n ≤ 9 at any weight; n = 10 and 11 away from the balanced weight are unsearched. A second attempt (December 3) found no cheaper certificate: the smallest dynamic program found has about 10⁸ steps, roughly 15 to 25 times beyond a 6-hour Actions job at the measured kernel rate, and Macdonald's branching rule, though checked in an unnormalised form against brute force for n = 3 and 4, is not formalised.

No `native_decide`, `sorry` or new axiom is used. `HallLittlewoodSchur/Audit.lean` fails the build otherwise; it cannot see hypotheses, so `not_makhlinMonomial_of_witnessValue` passing it does not make `WitnessValue` proved. Its output for the Stanley proof in the repository's Lean build on main (`lean.yml`, GitHub Actions run 46967257348, December 2, 2026):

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

With `HallLittlewoodSchur/Makhlin.lean` added, all five modules were compiled as one file in the repository's Lean sandbox on GitHub Actions (`lean-sandbox.yml`, Lean and Mathlib v4.36.0, December 3, 2026), with exit code 0 and this audit output:

```
HallLittlewoodSchur.vdm_mul_P depends on: [propext, Classical.choice, Quot.sound]
HallLittlewoodSchur.vdm_mul_schur depends on: [propext, Classical.choice, Quot.sound]
HallLittlewoodSchur.altEval_spec depends on: [propext, Classical.choice, Quot.sound]
HallLittlewoodSchur.altEval_sum depends on: [propext, Classical.choice, Quot.sound]
HallLittlewoodSchur.coeff_target depends on: [propext, Classical.choice, Quot.sound]
HallLittlewoodSchur.Cf_partition depends on: [propext, Classical.choice, Quot.sound]
HallLittlewoodSchur.not_stanleyConjecture depends on: [propext, Classical.choice, Quot.sound]
HallLittlewoodSchur.vdm_mul_iff depends on: [propext, Classical.choice, Quot.sound]
HallLittlewoodSchur.admissible_lam12 depends on: []
HallLittlewoodSchur.not_makhlinMonomial_of_witnessValue depends on: [propext, Classical.choice, Quot.sound]
HallLittlewoodSchur.vdm_mul_p3 depends on: [propext, Classical.choice, Quot.sound]
HallLittlewoodSchur.P_lam3 depends on: [propext, Classical.choice, Quot.sound]
```

`admissible_lam12` is checked by `decide` and uses no axiom. Planted defects (December 3, 2026, each exit 1):

- `p3` with −t³ in place of +t³ in its (x₁x₂x₃)² coefficient fails `vdm_mul_p3`.
- `WitnessValue` with the value made positive fails `not_makhlinMonomial_of_witnessValue`.
- A `sorry` in `admissible_lam12` makes the audit fail for `not_makhlinMonomial_of_witnessValue`.

## What is not claimed

- **Makhlin's question is not refuted in Lean.** Its failure rests on the n = 12 computation above, which Lean reduces the question to but does not check. The six-variable λ does not settle it: the hand check computed all 1206 monomial coefficients of P_(10,8,6,4,2,0)(x; −t), using Kostka numbers, and found every one a polynomial in t with nonnegative coefficients. This gate does not recheck that, and does not compute the n = 12 value.
- Nothing is claimed about the symmetric-function reading in infinitely many variables, beyond the remark above.
- n = 6 is the first length at which a failure is possible among the cases checked. The hand check found no failure for n = 2, …, 5 with λ₁ at most 14, 13, 11 and 10 (458 sequences). That is small-range evidence. Longer or larger λ were not searched.
- This is unrefereed, and has not been seen by Stanley, Makhlin or a specialist.

## Provenance

The counterexample was found by the frozen version-2 pipeline ([cited-open-conjectures](https://github.com/incrediblecrab/armchair-mathematics/tree/cited-open-conjectures/results/cited-open-conjectures), run [targets/c0061-r2](https://github.com/incrediblecrab/armchair-mathematics/tree/cited-open-conjectures/results/cited-open-conjectures/targets/c0061-r2)), then checked by hand.

The human input was a correction to the statement. Round 1 of the pipeline (run c0061) worked from the citing paper's paraphrase, which drops Makhlin's fixed number of variables. It returned λ = (3, 1), whose negative coefficient sits on s_(1,1,1,1). In Makhlin's setting that needs four variables, and (3, 1, 0, 0) breaks the gap condition, so it refutes only the paraphrase. A person then wrote `statement-corrected.md`, restoring Makhlin's n-variable polynomial and quoting his question and Stanley's comment. Run c0061-r2 used that corrected statement and found the six-variable counterexample above without further help.

The twelve-variable witness for Makhlin's own question came from the same frozen pipeline, run [targets/f001-r1](https://github.com/incrediblecrab/armchair-mathematics/tree/cited-open-conjectures/results/cited-open-conjectures/targets/f001-r1). f001 is a follow-up target, chosen by a person after this folder's result. Its statement (`targets/f001/statement.md`) was written by a person from revision 4 of the question and checked against the thread. A person then checked the witness by hand (hand check E9 in that folder's `hand-checks.md`), recomputing it with the two forms of the branching rule described above.

## Prior work checked (December 2, 2026)

- **Geometry (found by a literature audit on December 3, 2026; missed by the searches below).** Negron and Schedler, [arXiv:1809.08715v2](https://arxiv.org/abs/1809.08715v2), Remark 2.2, page 6, report Allen Knutson's Macaulay2 computation for n = 6; Belmans and Smirnov, [arXiv:1911.09414](https://arxiv.org/abs/1911.09414), pages 5–6, attribute the type A computations to Knutson and Schedler and say that in type A the non-vanishing starts in rank 5. Credited at the top.
- **MathOverflow.** Question 190646 has 2 answers and 12 comments, with last activity on February 14, 2019. No answer or comment reports a failure under the gap condition. The linked question 341492 (2019) is about the transition matrix, not positivity.
- **lefttosolve.** [lefttosolve.com/p/mo-190646](https://lefttosolve.com/p/mo-190646) lists the problem as open, with nobody having solved it (rechecked December 2, 2026). Its formal statement `statements/mo-190646.lean`, added by lefttosolve2/open-math-agents pull request [#122846](https://github.com/lefttosolve2/open-math-agents/pull/122846) (merged December 1, 2026), is Makhlin's monomial version: all coefficients of P with P · Δ = Alt(…) are nonnegative. The six-variable λ does not refute it. The twelve-variable witness would, given the classical fact that such a P exists. A recheck on December 3, 2026 still listed the problem as open, with only that formalisation recorded.
- **Makhlin's question (searched December 3, 2026).** No refutation of revision 4 is in the thread. Alexandersson's symmetric functions catalogue (Hall–Littlewood P page, dated November 25, 2026) lists the "MathOverflow conjecture" with no resolution. Bhattacharya–Dai–Hou–Tong (arXiv:2610.41155, §1.3) only cite it; their Theorems 1.3 and 1.4 concern their own Conjecture 1.2. Four further arXiv papers from a web search for the post (2407.14652, 2610.35708, 2605.20954, 2610.16756) do not mention it, and GitHub searches for "mo-190646" and "Makhlin Hall-Littlewood" found only the formalisation pull request. Belmans ([arXiv:2506.09811](https://arxiv.org/abs/2506.09811), §1) points to Negron–Schedler and Jeralds for higher cohomology of polyvector fields on full flag varieties; none of these reports a negative weight multiplicity in type A.
- **Papers.** Feigin and Makhlin ([arXiv:1505.04269](https://arxiv.org/abs/1505.04269)) make no positivity claim for P_λ(−t). On pages 2–3 of version 4 they state the Euler-characteristic identity for the affine flag variety whose finite-type analogue the twelve-variable geometric reading uses. arXiv:2610.41155v1 (only version 1) and the symmetric functions catalogue list Stanley's conjecture as open.
- **GitHub.** No issue or pull request mentioning Makhlin or 190646 in this sense was found in:
  - the-omega-institute/trureturing;
  - 1337isnot1337/solved-conjectures;
  - mxym/math;
  - Javiops/conjeturas-resultados;
  - s66lem/conjectures;
  - kolinhuang0427/open-math-results.
- **OpenAlex (December 3, 2026).** The full-text search for "Makhlin conjectured" found one work, Bhattacharya–Dai–Hou–Tong (arXiv:2610.41155). Full-text searches for "Hall-Littlewood polynomials at -t" and "polyvector fields on flag varieties", and title-and-abstract searches for Hall–Littlewood Schur positivity and for cohomology of exterior powers of the tangent bundle of flag varieties, returned no title reporting a failure (at most twelve results per query were listed). Several further title-and-abstract queries were refused by OpenAlex's rate limit.
- **Zenodo.** A DataCite search of Zenodo for "Hall-Littlewood" (December 3, 2026) found Vamshi Jandhyala's preprint [doi:10.5281/zenodo.24762845](https://doi.org/10.5281/zenodo.24762845), dated December 2, 2026. Its paper and README, read in the repository copy that the README names as identical to the deposit, concern Conjecture 1.2 of arXiv:2610.41155 (positivity of b_{λ,µ}(t + 1, t)), not Makhlin's question, and do not mention MathOverflow 190646.
- **Software.** The example script `HochschildAffine.jl` of PartialFlagVarieties.jl (Pieter Belmans and Javier Fernández Píriz) computes χ(∧ᵖT_{G/P}) by isotypic component for the generalised Grassmannians G/P of the simple types up to rank 8 (E₈ only on request). That range does not include SL₁₂/B, which has rank 11 and is a full flag variety.
- **Not searched.** Papers citing the MathOverflow post (no citation index covers it).

## Credit

The question is Igor Makhlin's and the conjecture is Richard Stanley's (MathOverflow 190646). The computation for n = 6 in geometric language is Allen Knutson's, reported by Cris Negron and Travis Schedler and by Pieter Belmans and Maxim Smirnov. The citation is due to Bhattacharya, Dai, Hou and Tong. The six-variable counterexample was found by an automated search, after a person corrected the statement, and checked by hand. The twelve-variable witness for Makhlin's question was found by the automated run f001-r1 and checked by hand (E9). Neither is refereed. The Lean reduction for Makhlin's question was written with Claude Opus 5.5 (Anthropic), and the n = 3 convention check was drafted with GPT-6.2 Astra (OpenAI).
