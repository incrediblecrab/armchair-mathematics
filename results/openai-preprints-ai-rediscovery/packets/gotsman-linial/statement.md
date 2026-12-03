# Question

Let $n \ge 1$ and identify the Boolean cube with $\{-1,1\}^n$. For $x \in \{-1,1\}^n$ and $1 \le i \le n$, let $x^{\oplus i}$ be $x$ with its $i$-th coordinate negated. Define $\operatorname{sgn}(t) = 1$ for $t \ge 0$ and $\operatorname{sgn}(t) = -1$ for $t < 0$; in particular $\operatorname{sgn}(0) = 1$.

A real polynomial $p \in \mathbb R[x_1, \dots, x_n]$ is *multilinear* if no variable occurs with exponent greater than $1$ in any of its monomials. A *polynomial threshold function of degree at most $d$* is a function $f : \{-1,1\}^n \to \{-1,1\}$ of the form $f(x) = \operatorname{sgn}(p(x))$, where $p$ is a real multilinear polynomial of total degree at most $d$.

The *average sensitivity* (total influence) of $f : \{-1,1\}^n \to \{-1,1\}$ is
$$I(f) = \sum_{i=1}^{n} \Pr_{X}\bigl[f(X) \ne f(X^{\oplus i})\bigr] = \sum_{i=1}^{n} \frac{\#\{x \in \{-1,1\}^n : f(x) \ne f(x^{\oplus i})\}}{2^n},$$
with $X$ uniform on $\{-1,1\}^n$.

Let $P$ be the proposition: there is a real constant $C$ such that for all integers $n \ge 1$ and $1 \le d \le n$, every polynomial threshold function $f$ of degree at most $d$ on $\{-1,1\}^n$ satisfies
$$I(f) \le C\, d \sqrt{n}.$$
Informally, $P$ asserts that the average sensitivity of degree-$d$ polynomial threshold functions is $O(d\sqrt n)$, with one absolute constant for all $n$ and $d$.

Decide whether $P$ holds: prove $P$ or prove not-$P$.

Conventions are those of the formal file (`Problem.Cube`, `Problem.cubeCoord`, `Problem.flipAt`, `Problem.thresholdSign`, `Problem.averageSensitivity`, `Problem.IsMultilinear`, `Problem.polynomialThreshold`, `Problem.P`): a point of the cube is `x : Fin n → Bool`, with coordinate $+1$ where `x i = true` and $-1$ where `x i = false`. Polynomials are `MvPolynomial (Fin n) ℝ`, with degree `totalDegree`, and the threshold function is real-valued with values $\pm 1$.
