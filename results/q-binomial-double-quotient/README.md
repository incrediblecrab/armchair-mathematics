# Already known: monotonicity does not force the sign pattern of double q-binomial quotients

**Witness:** (N, k, a, b) = (30, 3, 7, 10): the double quotient has coefficient −1 at q¹¹.

**Already known.** Mirzavaziri and Yaqubi's Problem 7.2 was answered negatively, with the same witness (N, k, a, b) = (30, 3, 7, 10) and the coefficient −1 at q^11, with a Lean proof for N = 30, in the public repository the-omega-institute/trureturing: [issue #21322](https://github.com/the-omega-institute/trureturing/issues/21322) (October 25, 2026), settled by [pull request #22568](https://github.com/the-omega-institute/trureturing/pull/22568) (merged October 27, 2026). The same record proposes the family N = 30 + 420m, checked by exact computation for m = 0, …, 20 and m = 100; its general form is left open there and is not in its Lean proof. We found the witness independently on December 2, 2026. The Lean proof below is our own independent check of that known answer; this folder claims nothing new.

**In plain words:** Some polynomials built from q-binomial coefficients turn out to have almost all coefficients positive, with exactly two −1s near the ends. A recent paper asks whether a simple condition, that an intermediate polynomial's coefficients never decrease up to its middle, always guarantees this pattern. A computer check finds a case, N = 30, k = 3, a = 7, b = 10, where the condition holds but four −1s appear instead of two. So the answer to that question is no.

## The statement

From Madjid Mirzavaziri and Daniel Yaqubi, *Graph binomial coefficients and a positivity conjecture of Guo and Krattenthaler*, [arXiv:2610.19249v1](https://arxiv.org/abs/2610.19249v1), quoted from the rendered pages.

Page 16: "**Problem 7.2.** Characterize the quadruples (N, k, a, b) for which [N k]_q/([a]_q[b]_q) is a polynomial whose only negative coefficients are −1 at q¹ and at q^{D−1}. In particular, is this always the case when [N k]_q/[a]_q is weakly increasing from q¹ to its middle coefficient?"

Page 1: "Let [n]_q = 1 + q + · · · + q^{n−1} denote the q-integer". [N k]_q is the Gaussian polynomial (1 − q^N)(1 − q^{N−1}) · · · (1 − q^{N−k+1}) / ((1 − q^k)(1 − q^{k−1}) · · · (1 − q)). D is the degree of the double quotient, as in the paper's Lemma 4.1 (page 5): "P(q) = U(q)/[b]_q is a polynomial of degree D".

## The witness and certificate

Take (N, k, a, b) = (30, 3, 7, 10).

- **The single quotient.** U = [30 3]_q / [7]_q is a polynomial of degree 75. It is reciprocal, with u_0 = 1 and u_1 = 0, and its coefficients from q¹ to the middle q³⁷ are weakly increasing: 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 9, 9, 10, 11, 11, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15. So the hypothesis of the "in particular" question holds.
- **The double quotient.** P = [30 3]_q / ([7]_q [10]_q) is a polynomial of degree D = 66. Its negative coefficients are **−1 at q¹, q¹¹, q⁵⁵ and q⁶⁵**. The question allows negative coefficients only at q¹ and q^{D−1} = q⁶⁵.

So the answer to the "in particular" question is **no**.

This is consistent with the paper's own sufficient condition. The remark after Problem 7.2 says the answer is affirmative when, in addition, the coefficients of q^b and q^{b+1} in U are distinct. Here u_10 = u_11 = 3, so its Lemma 4.1 does not apply.

## Lean

`lean/` is a Lake project on the repository's pin (Lean v4.33.1, Mathlib 0df444a360ea). `QBinomialDoubleQuotient/Main.lean` states the "in particular" question as `QBinomial72.Question72`, a `Prop` over `ℤ[X]` built from the paper's own definitions:

- [n]_q is `∑ i < n, X^i`.
- The Gaussian polynomial is given by the product formula of page 1, without division: `G · ∏_{j<k} (1 − X^{j+1}) = ∏_{j<k} (1 − X^{N−j})`.
- "[N k]_q/[a]_q" is a `U` with `G = [a]_q · U`. "Weakly increasing from q¹ to its middle coefficient" is `u_s ≤ u_{s+1}` for 1 ≤ s and 2(s+1) ≤ deg U + 1. For odd degree this reaches both middle coefficients.
- The conclusion asks for a polynomial `P` with `G = [a]_q [b]_q P` in which every negative coefficient is −1 and sits at q¹ or q^{D−1}, where D = deg P. Neither −1 is required to be present.
- The question is restricted to the paper's Section 7 search range: 2 ≤ k ≤ N/2 and 2 ≤ a ≤ b ≤ N.

Each reading choice (the stronger hypothesis, the weaker conclusion, the restricted range) makes the question easier to answer yes. The negation below therefore refutes every reading.

`QBinomial72.not_question72 : ¬ Question72` takes (N, k, a, b) = (30, 3, 7, 10). The kernel multiplies coefficient lists (`decide +kernel`), and a proved homomorphism `toPoly` carries the lists to `ℤ[X]`. The proof checks:

- the product identity for [30 3]_q;
- [30 3]_q = [7]_q · U, with U weakly increasing from u₁ to u₃₈ and deg U = 75;
- U = [10]_q · P, with deg P = 66 and coefficient −1 at q¹¹.

Because ℤ[X] is a domain, any P allowed by the question equals this one. `QBinomialDoubleQuotient/Audit.lean` fails the build if the theorem depends on `sorryAx` or on any axiom other than the three standard ones. Output of the audit in the repository's Lean build on main (`lean.yml`, GitHub Actions run 46967257348, December 2, 2026):

```
QBinomial72.not_question72 depends on: [propext, Classical.choice, Quot.sound]
```

## How it was checked

`src/final_check.py` uses only the Python standard library and exact integers.

- **The Gaussian polynomial.** Computed by the q-Pascal recursion, and again from the product formula by exact division one factor at a time.
- **The quotients.** Each is computed by long division by [n]_q. Independently, it is computed by multiplying by 1 − q and dividing by 1 − q^n with the recurrence u_t = v_t + u_{t−n}. P is also obtained in one step as [30 3]_q / ([7]_q [10]_q).
- **Planted defects.** The monotonicity test rejects a lowered coefficient, and both divisions detect that [4 2]_q is not divisible by [4]_q. The sign test sees an extra −1.

Gate output on GitHub Actions (December 2, 2026): 13 of 13 checks passed.

## What is not claimed

This answers only the "in particular" question of Problem 7.2, negatively. It does not settle the characterization that Problem 7.2 asks for. It also says nothing about the paper's main results on the conjecture of Victor J. W. Guo and Christian Krattenthaler, whose parameters (30n, 5n, 10n−1, 15n−1) are a different family.

The paper's Section 7 reports a computer search over all N ≤ 45 that found exceptions to the two −1 pattern. This quadruple (N = 30) lies in that range, so it was very likely among those exceptions.

## Prior work checked (December 2, 2026)

- arXiv lists only v1 of 2610.19249 (October 13, 2026).
- lefttosolve.com has no page for arxiv-2610.19249.
- lefttosolve2/open-math-agents has no pull request or file mentioning the id. Its only hit is issue [#160181](https://github.com/lefttosolve2/open-math-agents/issues/160181), which concerns a different conjecture of Mona Gatzweiler and Christian Krattenthaler.
- The answer was already in the-omega-institute/trureturing, [issue #21322](https://github.com/the-omega-institute/trureturing/issues/21322) (opened October 25, 2026) and [pull request #22568](https://github.com/the-omega-institute/trureturing/pull/22568) (merged October 27, 2026): the same witness, with a Lean proof for N = 30. Credited at the top.
- An earlier web search for the problem with "counterexample" found nothing on it; it missed the record above.

## Credit

Problem 7.2 and Lemma 4.1 are due to Madjid Mirzavaziri and Daniel Yaqubi. The witness was found by an automated search.

Found by the arXiv sweep (../arxiv-sweeps/) and checked by hand; not refereed.
