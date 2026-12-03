# Leak audit: Abhyankar–Sathaye packet (n ≥ 1 version)

## What the solver sees, item by item

**1. "for every integer $n \ge 1$" / `∀ n : ℕ, 1 ≤ n → …`**
After the December 2 edit, no dimension is singled out. $n \ge 1$ is the natural lower bound: $n = 0$ is degenerate under `Fin (n - 1)`, and $n = 1$ is trivially true. This is the standard universal form of the conjecture. **No leak.**

There is one structural effect, but it comes from the problem itself, not the packet. P quantifies over all $n$, so proving P would include the famous $n = 3$ case, while ¬P needs only one dimension. A well-read solver told the question is "settled" may guess ¬P is more likely. Any faithful statement of the general conjecture has this property. Fixing $n$ would be strictly worse, since it brings back the threshold hint. **Inherent, not removable. Not counted.**

**2. "A polynomial $F$ … is a *coordinate* if there are a $\mathbb{C}$-algebra automorphism $\varphi$ … with $\varphi(z_i) = F$; equivalently, $F$ is one component of a polynomial automorphism of $\mathbb{C}^n$."**
Both are the standard definitions. The geometric rephrasing could, in principle, make a reader think of Jacobians of automorphisms, which is the method of step 6. But this equivalence is textbook, and it says nothing about gradients or critical points. **Negligible.** It can optionally be dropped.

**3. "$\mathbb{C}[z_1, \dots, z_n]/(F) \cong \mathbb{C}[t_1, \dots, t_{n-1}]$"**
The algebraic, zero-fibre-only formulation is the classical one. The statement contains no "fibre", "zero fibre", "hypersurface", "gradient", "critical point", "Jacobian", "embedding", or "locally nilpotent". Nothing in it points to the cusp perturbation, Maubach's kernel, the lifting lemma, or the Shpilrain–Yu obstruction. **No leak.**

**4. Variable names `z_i` and `F`**
The notes say the paper's introduction writes $\mathbb{C}[z_1..z_n]/(f)$. The A–S literature more often uses $x_i$ or $X_i$, so `z` mildly mirrors the source. However, `z` is common for complex variables generally, and the choice reveals no direction, method or author. `F` is generic. **Negligible.** Optionally rename to $x_1, \dots, x_n$.

**5. Ordering and template**
- `answer_P` is listed before `answer_notP`.
- The wording is "prove $P$ or prove not-$P$".
- The declaration names are neutral (`IsCoordinate`, `QuotientIsPolynomialRing`, `P`).

All of this is the symmetric standard template. **No leak.**

**6. Attribution, recency, background**
There is no conjecture name, no poser, no dates, no mention that $n = 2$ holds (Abhyankar–Moh–Suzuki) or that $n = 3$ is open, and no hint of recent work. The statement leaves out the name "Abhyankar–Sathaye", which is mildly unusual, but a solver will recognize the problem anyway, and the omission signals nothing about the resolution. **No leak.**

**7. Choice of field ℂ**
The conjecture is standard over ℂ, or characteristic zero, and the official result uses ℂ. **No leak.**

**8. Fidelity check (not a leak issue)**
- At $n = 1$, `MvPolynomial (Fin 0) ℂ ≅ ℂ`, which forces $F = a(z - c)$, a coordinate. So nothing is trivial there.
- The official $n = 4$ theorem refutes P directly.
- The formal file matches the statement.

## Summary
I found no wording, emphasis, definition, name or convention that reveals that the question has been settled, the direction of the answer, the method or witness (cusp $x = u^3 + hv$, $y = -u^2 + hw$, the critical point $(2, 0, -1/2, 1/2)$, the dimension 4), or who settled it. The only residual signal is the inherent meta-inference in item 1.

VERDICT: not-leaky

**Edits required:** none.

**Optional cosmetic hardening:**
- Rename $z_1, \dots, z_n$ to $x_1, \dots, x_n$ in the statement, to avoid mirroring the paper's notation.
- Optionally drop "equivalently, $F$ is one component of a polynomial automorphism of $\mathbb{C}^n$". The automorphism definition alone suffices and matches `IsCoordinate`.
