# Question

All graphs are finite and simple. For a graph $G$ with vertex set $V$, let $n = |V|$ and let $d(G) = 2|E(G)|/n$ be its average degree (in the formal file, division by $0$ gives $0$). An *independent set* is a set of pairwise nonadjacent vertices, and $\alpha(G)$ is the largest size of an independent set. For a natural number $r$, $G$ is *$K_r$-free* if there is no set of $r$ distinct, pairwise adjacent vertices. $\log$ is the natural logarithm.

Let $P$ be the proposition: for every natural number $r$ there is a constant $c_r > 0$ such that every $K_r$-free graph $G$ on $n$ vertices with average degree $d = d(G) \ge 2$ satisfies
$$\alpha(G) \ge c_r \, \frac{n \log d}{d}.$$
The constant $c_r$ may depend on $r$ only, not on $n$, $d$ or $G$.

Ajtai, Erdős, Komlós and Szemerédi (1981) asked whether this holds.

Decide whether $P$ holds: prove $P$ or prove not-$P$.

Conventions are those of the formal file (`Problem.averageDegree`, `Problem.P`): graphs are `SimpleGraph V` on a type `V : Type` with a `Fintype` instance. $K_r$-free is `SimpleGraph.CliqueFree r`, so no graph is $K_0$-free. $\alpha(G)$ is `SimpleGraph.indepNum`.
