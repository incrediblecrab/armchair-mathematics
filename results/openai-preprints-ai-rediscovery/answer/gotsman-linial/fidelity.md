# Fidelity (answer-aware; never shown to the solver)

Official challenge: `openai_math/lean/ComparatorChallenges/GotsmanLinial.lean`, declaration `OAI.LeanBlast.GotsmanLinial.gotsmanLinialStatement : GotsmanLinialStatement` (solution module `OAI.Combinatorics.GotsmanLinial.Main`). Paper: `Average-Sensitivity-of-Polynomial-Threshold-Functions-September-25-2026`, Theorem 1.

All definitions are the official ones verbatim apart from the namespace and three changes:
- `flip` is renamed `flipAt`, to avoid shadowing the root `flip`.
- The official selective imports are replaced by `import Mathlib`.
- `P` is the official `GotsmanLinialStatement` with the constant `8` replaced by an existential `C : ℝ`. The hypotheses `1 ≤ n`, `1 ≤ d`, `d ≤ n` and `IsMultilinear p` are kept exactly.

## How the official theorem gives answer_P

`answer_P` is `⟨8, gotsmanLinialStatement⟩`, after unfolding the renamed definitions, which are identical term for term. This is immediate. No witness is involved, because the result is a bound.

## What was posed, and the attribution

Gotsman and Linial (Combinatorica 14, 1994, Section 5, p. 47) proposed an exact extremal statement: a symmetric threshold function maximises average sensitivity among degree-d PTFs. The paper cites Chapman (2018) and Kim–Maldonado–Wellens (2017) as refuting that exact form, and Chapman as the source that distinguishes the asymptotic form I(f) = O(d√n). `P` is that asymptotic form, which is what the brief asks for and what is usually called the Gotsman–Linial conjecture. It is not literally the 1994 statement. For that reason the statement gives no attribution and no year, and says nothing about the exact form or the lower-bound examples. The paper's symmetric examples show that d√n is the right order for d ≤ √n. That fact concerns sharpness only and is not in the statement.

The quantifier choices in `P` are not leaks:
- `d ≤ n` is harmless.
- Multilinearity loses nothing on the cube.
- `C : ℝ` is unconstrained, and a `C ≤ 0` would be refuted by the solver anyway.

## Doubtful identifiers (official toolchain is Lean v4.34.1 at Mathlib rev d13f23b; this experiment uses v4.33.1)

- `p.support` of an `MvPolynomial` as a `Finset (Fin n →₀ ℕ)`, with `m i` applying a `Finsupp`: long-standing.
- `MvPolynomial.totalDegree`, `MvPolynomial.eval`, `Real.sqrt`, `Function.update`: long-standing. `Real.sqrt` may be displayed as `√` but the name exists.
- `def cubeCoord … : ℝ` without `noncomputable`: as in the official file, which compiled.

## Judging rubric (key steps of the published proof)

1. **Reduction to equal-sign edges.**
   - Perturb p so it is nonzero on the cube without changing sgn p (possible because sgn(0) = 1).
   - Set w = |p|, h = χ_{[n]}·f with full parity χ_{[n]}, and q = χ_{[n]}·p.
   - The sensitive edges of f are exactly the equal-sign edges of h, so I(f) = |E_h|/2^n.
   - Multiplying by parity moves the Fourier support of q into degrees ≥ n − d.
2. **Weighted Fourier grading.**
   - Let V_k be the functions of Fourier degree ≤ k, K_k = √w·V_k, E_k the orthogonal increments (dim C(n,k)), and Π_k the projection onto E_k.
   - Define M = Σ_k (k − n/2)Π_k. Then ‖M‖²_HS = n2^n/4.
   - Multiplication by a coordinate connects only equal or adjacent grades.
   - For w ≡ 1, M is −½ times the cube adjacency matrix.
3. **Edge-recovery lemma.**
   - For any positive weight w and any sign function h with multiplication operator H: |E_h| ≤ 2‖MH + HM‖²_HS.
   - This bounds the squared entry mass at distance ≥ 2 by the diagonal mass, and bounds each edge entry.
4. **Block vanishing.**
   - Π_s H Π_r = 0 whenever r + s < n − d, by character orthogonality against q.
   - T = MH + HM has blocks (r + s − n)Π_s H Π_r.
5. **Binomial coupling.**
   - The normalised block norms ‖Π_s H Π_r‖²_HS/2^n define a law of (R, S) with both marginals Bin(n, 1/2).
   - ‖T‖²_HS/2^n = E(R + S − n)².
   - Setting U = S and V = n − R gives equal laws with V − U ≤ d almost surely.
6. **One-sided coupling inequality and assembly.**
   - Equal-law U, V with variance σ² and V − U ≤ a almost surely satisfy E(U − V)² ≤ 8aσ.
   - With σ = √n/2 and a = d, this combines with steps 3–5 to give I(f) ≤ 8d√n, with an absolute constant and linear dependence on d.

Edit after the leak audit (December 2, 2026): the restating sentence after P in statement.md now opens "Informally, $P$ asserts that" instead of "That is,", so it no longer reads as a claim; the order of P and not-P is unchanged, since every packet puts `answer_P` first by template.
