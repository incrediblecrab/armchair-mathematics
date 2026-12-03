> **Conjecture 1.1 ([31]).** Let \(k,s\ge 3\), \(n\ge a_k+s\), where
> \[
> a_k=
> \begin{cases}
> k, & \text{if }3\le k\le 5;\\
> 3\cdot 2^{t-1}-2, & \text{if }k\ge 6\text{ and }k=2t;\\
> 2^{t+1}-2, & \text{if }k\ge 7\text{ and }k=2t+1.
> \end{cases}\tag{1.1}
> \]
> Then \(\operatorname{sat}(n,K_s\vee P_k)=\binom{s}{2}+s(n-s)+\operatorname{sat}(n-s,P_k)\).

- “Throughout this paper, we only consider simple, finite, and undirected graphs.”
- “Let \(G=(V(G),E(G))\) be a graph with vertex set \(V(G)\) and edge set \(E(G)\). The order of \(G\) is \(|V(G)|\) and the size of \(G\) is \(|E(G)|\).”
- “A path, complete graph, or cycle of order \(n\) is denoted by \(P_n\), \(K_n\) or \(C_n\), respectively.”
- “The union of two graphs \(G_1\) and \(G_2\) is the graph \(G_1\cup G_2\) with vertex set \(V(G_1)\cup V(G_2)\) and edge set \(E(G_1)\cup E(G_2)\). The join of graphs \(G_1\) and \(G_2\) is obtained from \(G_1\cup G_2\) by joining each vertex of \(G_1\) to each vertex of \(G_2\), denoted by \(G_1\vee G_2\).”
- “A graph \(H\) is called a subgraph of \(G\) if \(V(H)\subseteq V(G)\) and \(E(H)\subseteq E(G)\). A copy of \(H\) in \(G\) is a subgraph of \(G\) which is isomorphic to \(H\).”
- “A graph \(G\) is called \(H\)-saturated if \(G\) contains no copy of \(H\), but \(G+e\) contains a copy of \(H\) for any edge \(e\in E(G)\).”
- “The saturation number of \(H\), denoted by \(\operatorname{sat}(n,H)\), is the minimum number of edges among all \(H\)-saturated graphs of order \(n\).”
