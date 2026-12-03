# Leak audit: complex cancellation packet, n = 4

## Findings

**1. The fixed dimension: "$A[w] \cong \mathbb{C}^{[5]}$ … $A \cong \mathbb{C}^{[4]}$" (STATEMENT), `Fin 5` / `Fin 4` (FORMAL). Moderate.**

This is the only real leak. A neutral statement of the Zariski cancellation problem would quantify over all $n$, or pick $n = 3$, the first open case in characteristic 0. Jumping over 3 and fixing 4 tells an informed solver three things:

- Something specific is known in dimension 4, and only there. This hints that the question has been settled for that case, which is item (1) of the audit.
- The likely answer is negative. A positive cancellation theorem would more naturally be posed for $n = 3$ or for all $n$. A counterexample, by contrast, is usually found in one particular dimension. This hints at the direction, item (2).
- It narrows the search for a witness to 4-dimensional hypersurfaces in $\mathbb{C}^5$, which partly hints at the shape, item (3).

The ANSWER NOTES already flag this under "Doubtful points".

**2. The redundant hypothesis: "for every finitely generated commutative $\mathbb{C}$-algebra $A$" / `Algebra.FiniteType ℂ A →`. Very weak.**

This hypothesis is redundant, because $A \cong A[w]/(w)$ is a quotient of a finitely generated algebra. It mirrors the official conjunct and the paper's wording. However, "finitely generated" also appears in the textbook formulation of the problem. It reveals nothing about the direction or the method. At most it suggests that the statement was transcribed from a source.

**3. Working over $\mathbb{C}$ rather than a general field $k$ of characteristic 0. Negligible.**

The choice matches the paper's title ("complex affine space"). But it is a natural Lean choice, and it also sensibly avoids Gupta's positive-characteristic counterexamples. Taken alone, it does not hint at anything.

**4. Other features checked and found neutral:**

- The order of `answer_P` and `answer_notP`, and the fact that $P$ is stated as the positive implication. This is the classical form of the question.
- The names `Problem.P` and the variable $w$.
- The $\mathbb{C}^{[m]}$ notation, which is standard in the affine-algebra literature.
- "commutative with identity".
- The universe `Type`.
- The absence of any name, year, or "Zariski" attribution.

Nothing mentions localization, Danielewski surfaces, locally nilpotent derivations (LNDs), filtrations, residual coordinates, or any of the witness polynomials. Nothing reveals who settled the question or when.

VERDICT: minor

## Minimal edits

1. **Remove the dimension leak.** Replace the fixed $n = 4$ with a universally quantified $n$:
   - STATEMENT: "for every $n \ge 0$ and every finitely generated … $A$, if $A[w] \cong \mathbb{C}^{[n+1]}$ then $A \cong \mathbb{C}^{[n]}$."
   - FORMAL: `∀ (n : ℕ) (A : Type) …, Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n+1)) ℂ) → Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)`.

   The answer is still ¬P, and `answer_notP` is still proved by instantiating `n := 4` with the official witness. The known cases $n = 1, 2$ do not give the answer away. This is the classical, neutral form of the problem.

   If the task strictly requires $n = 4$, this leak cannot be removed. In that case, record it as an accepted residual hint and keep the verdict at minor.

2. **Optional: drop the redundant hypothesis.** Remove `Algebra.FiniteType ℂ A →` and the words "finitely generated" from the statement. The hypothesis follows from $A \cong A[w]/(w)$, and dropping it removes the echo of the official conjunct. The fidelity proof would then need `hft` to be supplied from the official result, which it already is.
