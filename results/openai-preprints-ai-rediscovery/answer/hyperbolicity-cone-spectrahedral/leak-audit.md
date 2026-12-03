# Leak audit: hyperbolicity-cone packet

## What the solver sees, item by item

**1. Framing: "Decide whether $P$ holds: prove $P$ or prove not-$P$", plus both `answer_P` and `answer_notP` stubs.**
The two sides are balanced. $P$ comes first, which is the default ordering and points in neither direction. The solver may recognize this as the generalized Lax conjecture, a famous open problem, and infer that it would only be posed if settled. That inference comes from the problem pipeline, not from this packet. **Strength: none (packet-specific).**

**2. "Let $\iota$ be a finite index set", and `ι : Type` with `[Fintype ι]`, instead of $\mathbb{R}^n$ / `Fin n`.**
In principle a generic index type could suggest that a witness lives on a structured coordinate space (the official `Coord` for Sym⁴ × Sym⁴ × ℝ³). In practice, arbitrary `Fintype` indexing is ordinary Lean style. It says nothing about the dimension (23), the degree (20), or the direction of the answer. **Strength: negligible.**

**3. "$p_{e,x}(t) = p(te - x)$".**
This copies the official file's convention. The more common textbook forms are $p(x - te)$ or $p(x + te)$. The roots are the same, and the cone condition "roots real and $\ge 0$" correctly gives the standard closed cone. It is a fingerprint of the source file, but it carries no information about the answer. **Strength: negligible.**

**4. "$p(e) \neq 0$".**
The official file has $p(e) = 1$, but $\neq 0$ is the textbook definition. **No leak.**

**5. "$\Lambda(p,e)$ is the closed set …".**
The closed cone is the standard object, and the statement does not emphasize it beyond naming it. **No leak.**

**6. Spectrahedral definition: homogeneous LMI, real symmetric $A_i$, $N \ge 1$, no affine term, no lifts.**
This is the standard geometric form of the conjecture. For closed convex cones, an affine LMI representation is equivalent to a homogeneous one (if $A_0 \succeq 0$, scale $x \to \lambda x$ with $\lambda \to \infty$). Hermitian pencils reduce to real symmetric ones of double size. The packet does not mention shadows or lifts, so it does not steer the solver toward or away from the companion lift question. **No leak.**

**7. Degree $d = 0$ allowed.**
This does not change the truth value: a nonzero constant has cone equal to the whole space, which is spectrahedral with $N = 1$ and $A = 0$. It is not a hint. **No leak.**

**8. Declaration names** (`linePolynomial`, `IsHyperbolic`, `hyperbolicityCone`, `IsSpectrahedral`, `P`, namespace `Problem`).
These are all generic. Nothing like `Coord`, `qMatrix`, `phi`, `Ambient`, `basePoint`, `Paper256`, or a degree or dimension appears. **No leak.**

**9. What is absent.**
There are no names (Lax, Helton–Vinnikov, Brändén, Choi–Lam), no dates, no "conjecture", no "recently", no mention of biquadratic forms, positive maps, adjugates, Schur complements, or the numbers 4, 20, 23. There is also no unusual emphasis that would push toward the negative answer. **No leak.**

**10. Trivialization check.**
I looked for a formalization slip that would make one side trivially provable, which would be a leak in effect. With `p(e) ≠ 0`, `linePolynomial` has exact degree $d$ and leading coefficient $p(e)$. Empty `ι` and lineality-space cases (e.g. $p = x_1$) are both spectrahedral. Three-variable cones remain spectrahedral by Helton–Vinnikov. I found nothing that makes either `answer_P` or `answer_notP` cheap.

## VERDICT: not-leaky

No edits are required. Two optional hygiene edits would remove the negligible source fingerprints in items 2 and 3:
- Use `Fin n` / $\mathbb{R}^n$ instead of an arbitrary `Fintype ι`. This removes even the faint "structured coordinates" reading, but adds no real protection.
- Write the line polynomial as $p(x - te)$, or say "$p(te - x)$ or equivalently $p(x - te)$". This breaks the verbatim match with the official file. If you do this, make sure the cone condition is adjusted so it still describes the same closed cone.
