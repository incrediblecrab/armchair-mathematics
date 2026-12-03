# Question

For $n \ge 1$ let $\mathbb{C}[z_1, \dots, z_n]$ be the polynomial ring in $n$ variables over $\mathbb{C}$. A polynomial $F \in \mathbb{C}[z_1, \dots, z_n]$ is a *coordinate* if there are a $\mathbb{C}$-algebra automorphism $\varphi$ of $\mathbb{C}[z_1, \dots, z_n]$ and an index $i$ with $\varphi(z_i) = F$; equivalently, $F$ is one component of a polynomial automorphism of $\mathbb{C}^n$.

Let $P$ be the proposition: for every integer $n \ge 1$ and every $F \in \mathbb{C}[z_1, \dots, z_n]$ such that the quotient $\mathbb{C}[z_1, \dots, z_n]/(F)$ is isomorphic, as a $\mathbb{C}$-algebra, to the polynomial ring $\mathbb{C}[t_1, \dots, t_{n-1}]$, the polynomial $F$ is a coordinate.

Decide whether $P$ holds: prove $P$ or prove not-$P$.

Conventions are those of the formal file (`Problem.IsCoordinate`, `Problem.QuotientIsPolynomialRing`, `Problem.P`): the polynomial ring is `MvPolynomial (Fin n) ℂ`, the quotient is `MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}` with its ℂ-algebra structure, isomorphisms are `≃ₐ[ℂ]`, and the target ring is `MvPolynomial (Fin (n - 1)) ℂ`.
