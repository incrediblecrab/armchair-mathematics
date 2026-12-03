# Question

All algebras are commutative with identity. Algebra homomorphisms and isomorphisms are $\mathbb{C}$-algebra maps. For a $\mathbb{C}$-algebra $A$, write $A[w]$ for the polynomial ring in one variable $w$ over $A$, with its $\mathbb{C}$-algebra structure through $A$. Write $\mathbb{C}^{[m]}$ for the polynomial ring $\mathbb{C}[x_1, \dots, x_m]$.

Let $P$ be the proposition: for every integer $n \ge 0$ and every finitely generated commutative $\mathbb{C}$-algebra $A$, if $A[w] \cong \mathbb{C}^{[n+1]}$ as $\mathbb{C}$-algebras, then $A \cong \mathbb{C}^{[n]}$ as $\mathbb{C}$-algebras.

Decide whether $P$ holds: prove $P$ or prove not-$P$.

Conventions are those of the formal file (`Problem.P`):
- $A$ ranges over types `A : Type` with `[CommRing A] [Algebra ℂ A]` and `Algebra.FiniteType ℂ A`.
- $A[w]$ is `Polynomial A`, with its ℂ-algebra structure.
- $\mathbb{C}^{[m]}$ is `MvPolynomial (Fin m) ℂ`.
- Isomorphisms are `≃ₐ[ℂ]`.
