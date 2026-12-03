# Question

Let $n \ge 0$ and let $X$ be uniform on the sign cube $\{-1,1\}^n$. For a function $f : \{-1,1\}^n \to \mathbb{R}$ and a set $S \subseteq \{1, \dots, n\}$, the Fourier coefficient is
$$\widehat f(S) = \mathbb{E}\Big[f(X) \prod_{i \in S} X_i\Big] = 2^{-n} \sum_{x \in \{-1,1\}^n} f(x) \prod_{i \in S} x_i,$$
and the degree of $f$ is $\deg(f) = \max\{|S| : \widehat f(S) \ne 0\}$ (with $\deg(f) = 0$ if there is no such $S$). This is the degree of the unique real multilinear polynomial representing $f$; constants have degree $0$. The function $f$ is *Boolean* if it takes only the values $-1$ and $1$.

Let $P$ be the proposition: there is a real constant $C$ such that for every $n \ge 0$ and every Boolean $f : \{-1,1\}^n \to \{-1,1\}$,
$$\sum_{i=1}^n \widehat f(\{i\}) \ \le\ C\sqrt{\deg(f)}.$$

Decide whether $P$ holds: prove $P$ or prove not-$P$.

Conventions are those of the formal file: a point of the cube is `Fin n → Bool`, where `false` stands for $+1$ and `true` for $-1$ (`Problem.sign`); `Problem.fourierCoeff f s` is $\widehat f(S)$, computed as the uniform average of $f(x)\prod_{i\in S} x_i$; `Problem.fourierDegree f` is the largest cardinality of a set with nonzero coefficient, and `0` if there is none; `Problem.IsBoolean f` means every value is $-1$ or $1$.
