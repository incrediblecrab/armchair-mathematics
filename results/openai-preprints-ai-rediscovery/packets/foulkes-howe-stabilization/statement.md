# Question

Let $V$ be a finite-dimensional complex vector space and let $\operatorname{Sym} V$ be its symmetric algebra over $\mathbb C$. For $n \ge 0$, let $\operatorname{Sym}^n V \subseteq \operatorname{Sym} V$ be the complex span of all products $v_1 v_2 \cdots v_n$ of $n$ vectors of $V$ (the empty product is $1$). It is a complex vector space, so $\operatorname{Sym}^n(\operatorname{Sym}^m V)$ is defined in the same way, inside the symmetric algebra of $\operatorname{Sym}^m V$.

For integers $a, b \ge 0$, call a $\mathbb C$-linear map
$$\mu : \operatorname{Sym}^b(\operatorname{Sym}^a V) \to \operatorname{Sym}^a(\operatorname{Sym}^b V)$$
*canonical* if for every family of vectors $v_{j,i} \in V$ ($1 \le j \le b$, $1 \le i \le a$),
$$\mu\Bigl(\prod_{j=1}^{b} \bigl(v_{j,1} v_{j,2} \cdots v_{j,a}\bigr)\Bigr) = \frac{1}{(a!)^b} \sum_{\sigma_1, \dots, \sigma_b \in \mathfrak S_a} \ \prod_{i=1}^{a} \bigl(v_{1,\sigma_1(i)}\, v_{2,\sigma_2(i)} \cdots v_{b,\sigma_b(i)}\bigr).$$
On the left, each $v_{j,1}\cdots v_{j,a}$ is an element of $\operatorname{Sym}^a V$ and the outer product is taken in the symmetric algebra of $\operatorname{Sym}^a V$; on the right, each $v_{1,\sigma_1(i)} \cdots v_{b,\sigma_b(i)}$ is an element of $\operatorname{Sym}^b V$ and the outer product is taken in the symmetric algebra of $\operatorname{Sym}^b V$.

Let $P$ be the proposition: there is a natural number $k$ such that for every finite-dimensional complex vector space $V$ and all integers $a \ge 2$ (the cases $a \le 1$ are trivial) and $b \ge a^k + k$, there is a canonical linear map $\mu : \operatorname{Sym}^b(\operatorname{Sym}^a V) \to \operatorname{Sym}^a(\operatorname{Sym}^b V)$, it is surjective, and it is the only canonical linear map between these spaces.

Since every polynomial in $a$ is at most $a^k + k$ for all $a \ge 1$ once $k$ is large enough, $P$ says: the canonical map is surjective whenever $b$ is at least some fixed polynomial in $a$, with the same polynomial for every $V$, whatever its dimension.

Decide whether $P$ holds: prove $P$ or prove not-$P$.

Conventions are those of the formal file (`Problem.SymPow`, `Problem.symMonomial`, `Problem.canonicalFormula`, `Problem.IsCanonicalMap`, `Problem.P`): `SymPow n V` is the span of the products of $n$ elements `SymmetricAlgebra.ι ℂ V v` inside `SymmetricAlgebra ℂ V`, as a subtype with its induced module structure; $V$ lives in an arbitrary universe `u`.
