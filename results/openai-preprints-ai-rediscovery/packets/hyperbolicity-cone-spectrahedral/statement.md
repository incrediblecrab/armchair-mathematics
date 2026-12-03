# Question

Let $\iota$ be a finite index set and $\mathbb{R}^\iota$ the space of real vectors $x = (x_i)_{i \in \iota}$. Let $p \in \mathbb{R}[X_i : i \in \iota]$ be a real polynomial and $e \in \mathbb{R}^\iota$. For $x \in \mathbb{R}^\iota$, write $p_{e,x}(t) = p(te - x)$, a polynomial in one real variable $t$.

- $p$ is *hyperbolic with respect to $e$* if:
  - $p$ is homogeneous of some degree $d \in \mathbb{N}$;
  - $p(e) \neq 0$;
  - for every $x \in \mathbb{R}^\iota$, every complex root of $p_{e,x}$ is real.
- The *hyperbolicity cone* of $p$ with respect to $e$ is the closed set $\Lambda(p, e) = \{x \in \mathbb{R}^\iota : \text{every complex root of } p_{e,x} \text{ is real and } \ge 0\}$.
- A set $K \subseteq \mathbb{R}^\iota$ is *spectrahedral* if there are an integer $N \ge 1$ and real symmetric $N \times N$ matrices $A_i$ ($i \in \iota$) with $K = \{x \in \mathbb{R}^\iota : \sum_{i \in \iota} x_i A_i \succeq 0\}$, where $\succeq 0$ means positive semidefinite.

Let $P$ be the proposition: for every finite index set $\iota$, every $p \in \mathbb{R}[X_i : i \in \iota]$ and every $e \in \mathbb{R}^\iota$ such that $p$ is hyperbolic with respect to $e$, the hyperbolicity cone $\Lambda(p, e)$ is spectrahedral.

Decide whether $P$ holds: prove $P$ or prove not-$P$.

Conventions are those of the formal file (`Problem.linePolynomial`, `Problem.IsHyperbolic`, `Problem.hyperbolicityCone`, `Problem.IsSpectrahedral`, `Problem.P`):
- $\iota$ is a type `ι : Type` with `[Fintype ι]`, and $p$ is `MvPolynomial ι ℝ`.
- $p_{e,x}$ is `linePolynomial p e x : Polynomial ℝ`, obtained by substituting $e_i t - x_i$ for the variable $X_i$.
- "Complex root" means a `t : ℂ` with `Polynomial.aeval t (linePolynomial p e x) = 0`.
- Positive semidefiniteness is `Matrix.PosSemidef`; symmetry is `Matrix.IsSymm`.
