# Leak audit: canonical (Foulkes–Howe) map surjectivity packet

## Findings

**1. "all integers $a \ge 2$" / `2 ≤ a →`: weak to moderate. This is the only real fingerprint.**
For $a = 1$ the canonical map is essentially the identity. For $a = 0$ both sides are $\mathbb C$. Both cases are trivially surjective. The threshold $a^k + k$ also handles $a = 1$ fine ($b \ge 1 + k$), so nothing in the problem motivates excluding it. A neutral statement of a classical problem would say $a \ge 1$, or put no bound at all.

The explanatory sentence "every polynomial in $a$ is at most $a^k + k$ **for all $a \ge 2$**" rationalizes the restriction after the fact. It doesn't actually need it, because the $+k$ already covers $a = 1$.

An alert solver can infer that the hypothesis was copied from an existing theorem whose proof needs $a \ge 2$. In context that means a theorem asserting surjectivity. So it hints at:
- (1) the question is settled, and
- (2) the answer is positive.

It reveals nothing about the method or the constant.

**2. "there is a canonical linear map …, it is surjective, and it is the only canonical linear map": very weak.**
Packaging existence + surjectivity + uniqueness as one conclusion reads like a transcribed formal theorem ("∃ μ, IsX μ ∧ Surjective μ ∧ ∀ ν, IsX ν → ν = μ"), not like a classical problem statement. It slightly reinforces finding 1's "lifted from a proved result" signal. It's defensible, though, because the formal file has to assert that the map exists somehow, and existence and uniqueness are classical and true.

**3. "with the same polynomial for every $V$, whatever its dimension": negligible.**
This mirrors the paper's dimension-free form; Landsberg's literal question fixes $\dim V = a$. But uniformity is genuinely part of $P$ (the $\exists k$ sits outside $\forall V$), so pointing it out is legitimate clarification. It isn't direction-specific, since it doesn't make either side noticeably easier to guess.

**4. Ordering (`answer_P` before `answer_notP`, "prove $P$ or prove not-$P$"): negligible**, as long as this is the fixed template order used across packets.

**5. Checked and clean:**
- `canonicalFormula` / `IsCanonicalMap` / "canonical": the renaming from Foulkes/Howe hides the name. It gives no attribution and no hint about the answer.
- The $(a!)^{-b}$ normalization and the sum over $(\sigma_1,\dots,\sigma_b)$ are the standard Howe map.
- `a ^ k + k` is a generic polynomial threshold and does not betray the quadratic $a(a-1)$.
- Defining $\operatorname{Sym}^n$ as the span of products does not foreshadow the annihilator / polarization / Fischer inner-product method.
- No names, dates, or paper wording appear.
- Using Mathlib's `SymmetricAlgebra` dates the formalization but not the mathematics, and it can't be avoided.

## VERDICT: minor

## Minimal edits

1. **Neutralize the $a \ge 2$ restriction.** Either option works:
   - **(a) Cheapest, no formal change.** In STATEMENT, after "all integers $a \ge 2$", add "(the cases $a \le 1$ are trivial)". Change "for all $a \ge 2$" in the explanatory sentence to "for all $a \ge 1$".
   - **(b) Cleaner.** Replace `2 ≤ a →` with `1 ≤ a →` in FORMAL, and "$a \ge 2$" with "$a \ge 1$" twice in STATEMENT. In that case the answer notes must record that `answer_P` closes $a = 1$ separately. This is easy: the map sends $\prod_j v_j$ to the single factor $v_1\cdots v_b$, and the elements `symMonomial 1 _ (fun _ => symMonomial b V w)` span the target.
2. **Optional, for finding 2.** Before $P$, add one neutral sentence such as "Such a map, if it exists, is unique because the products $\prod_j(v_{j,1}\cdots v_{j,a})$ span the source." This makes the existence/uniqueness clause read as bookkeeping rather than a transcribed theorem. The formal file can stay unchanged.
3. **Optional, for finding 3.** Replace ", with the same polynomial for every $V$, whatever its dimension" with "(the polynomial may not depend on $V$)".
