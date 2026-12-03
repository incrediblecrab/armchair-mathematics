# Question

An *oriented graph* on a finite set $V$ is a binary relation $\to$ on $V$ that is loopless ($v \not\to v$ for every $v$) and asymmetric ($u \to v$ implies $v \not\to u$). For a vertex $v$, let
$$N_1^+(v) = \{u \in V : v \to u\}, \qquad N_2^+(v) = \{w \in V : w \ne v,\ v \not\to w,\ \text{and } v \to u \to w \text{ for some } u \in V\}.$$
So $N_2^+(v)$ is the set of vertices at directed distance exactly two from $v$. Each vertex is counted once, however many paths reach it.

Let $P$ be the proposition: every oriented graph on a finite nonempty set $V$ has a vertex $v$ with $|N_1^+(v)| \le |N_2^+(v)|$.

The question is due to P. Seymour.

Decide whether $P$ holds: prove $P$ or prove not-$P$.

Conventions are those of the formal file (`Problem.IsOriented`, `Problem.firstNeighbors`, `Problem.secondNeighbors`, `Problem.P`): the vertex set is a type `V : Type` with `Fintype` and `Nonempty` instances, and the graph is a relation `r : V → V → Prop` with `r v u` meaning $v \to u$.
