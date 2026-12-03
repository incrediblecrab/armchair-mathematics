# Question

Let $F$ be a field. An *arithmetic circuit with at most $s$ gates* computing a polynomial $f \in F[x_v : v \in V]$ is a list $\ell_0, \ell_1, \dots$ of polynomials such that each $\ell_k$ with $k < s$ is a variable $x_v$, a constant $a \in F$, or $\ell_i + \ell_j$ or $\ell_i \ell_j$ with $i, j < k$ (possibly $i = j$), and $f = \ell_k$ for some $k < s$. Variables and constants count as gates.

A *family* is a sequence $(f_n)_{n \ge 0}$ where $f_n$ is a polynomial over $F$ in a finite set of variables $V_n$.

- **VP**$(F)$: the families for which there is $a \in \mathbb{N}$ with, for every $n$, $|V_n| \le n^a + a$, $\deg f_n \le n^a + a$, and $f_n$ computed by a circuit with at most $n^a + a$ gates.
- **VNP**$(F)$: the families $(f_n)$ for which there are $r : \mathbb{N} \to \mathbb{N}$ and a family $(g_n)$ in VP$(F)$, $g_n$ in the variables $V_n \sqcup \{y_1, \dots, y_{r(n)}\}$, with $f_n = \sum_{e \in \{0,1\}^{r(n)}} g_n(x, e)$ as polynomials for every $n$.

Let $P$ be the proposition: for every field $F$, VP$(F)$ is a proper subset of VNP$(F)$.

Decide whether $P$ holds: prove $P$ or prove not-$P$.

Conventions are those of the formal file (`Problem.Computes`, `Problem.Family`, `Problem.VP`, `Problem.VNP`, `Problem.P`).
