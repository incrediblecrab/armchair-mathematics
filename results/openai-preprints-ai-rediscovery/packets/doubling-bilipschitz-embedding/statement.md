# Question

Let $\ell_2$ be the real Hilbert space of square-summable real sequences $(x_n)_{n \in \mathbb{N}}$ with the norm distance. Each subset $S \subseteq \ell_2$ carries the induced distance.

- For $\lambda \in \mathbb{N}$, $S$ is *doubling with constant at most $\lambda$* if for every $x \in S$ and every real $r > 0$ there is a finite set $C \subseteq S$ with $|C| \le \lambda$ such that every $y \in S$ with $\|y - x\| < r$ satisfies $\|y - c\| < r/2$ for some $c \in C$. In other words, every open ball of $S$ is covered by at most $\lambda$ open balls of half the radius, centred in $S$. $S$ is *doubling* if it is doubling with constant at most $\lambda$ for some $\lambda \in \mathbb{N}$.
- For $k \in \mathbb{N}$, $S$ *admits a bi-Lipschitz embedding into $\mathbb{R}^k$* if there are a map $f : S \to \mathbb{R}^k$ (Euclidean norm) and reals $a > 0$ and $D \ge 1$ such that $a\|x - y\| \le \|f(x) - f(y)\| \le D a \|x - y\|$ for all $x, y \in S$.

Let $P$ be the proposition: every doubling subset $S \subseteq \ell_2$ admits a bi-Lipschitz embedding into $\mathbb{R}^k$ for some $k \in \mathbb{N}$.

Decide whether $P$ holds: prove $P$ or prove not-$P$.

Background: U. Lang and C. Plaut asked this question in 2001.

Conventions are those of the formal file (`Problem.RealL2`, `Problem.DoublingAtMost`, `Problem.IsDoubling`, `Problem.AdmitsBiLipschitzEmbedding`, `Problem.P`):
- $\ell_2$ is `lp (fun _ : ℕ => ℝ) 2`.
- Points of $S$ are elements of the subtype `S` with the subspace distance.
- $\mathbb{R}^k$ is `EuclideanSpace ℝ (Fin k)`; $k = 0$ is allowed.
