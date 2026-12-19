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
- “A graph \(G\) is called \(H\)-saturated if \(G\) contains no copy of \(H\), but \(G+e\) contains a copy of \(H\) for any edge \(e\in E(\overline{G})\).”
- “The saturation number of \(H\), denoted by \(\operatorname{sat}(n,H)\), is the minimum number of edges among all \(H\)-saturated graphs of order \(n\).”

Added by a person after reading the original: the saturation definition above is corrected to the rendered page. On page 1 of the citing paper (H. Li, L. You and X. Zhang, "Saturation numbers of K_3 ∨ P_k", arXiv:2610.34990v1) it reads: "A graph G is called H-saturated if G contains no copy of H, but G + e contains a copy of H for any edge e ∈ E(Ḡ)." The bar over G, which the text layer drops, makes e range over the edges of the complement, that is over the missing edges of G, as in the standard definition. The citing paper's abstract also uses the complement ("for any edge e of Ḡ"). The conjecture is attributed to [31], X. Zhang, L. You and X. Zhao, "Saturation numbers of K_2 ∨ P_k", Discrete Appl. Math. 394 (2026) 62–80, which was read in its preprint form, arXiv:2511.20213v1, on rendered pages 1 and 25. Page 1 of the preprint (abstract): "A graph G is called H-saturated if G contains no copy of H, but G+e contains a copy of H for any edge e ∈ E(Ḡ)." Page 25: "Conjecture 5.2. Let a_k be defined as in (1.1), k, s ≥ 3 and n ≥ a_k + s. Then sat(n, K_s ∨ P_k) = (s choose 2) + s(n − s) + sat(n − s, P_k)." This matches the citing paper's Conjecture 1.1. The preprint's Proposition 5.1 (page 25) proves the upper bound "For n ≥ k + s and k, s ≥ 3, sat(n, K_s ∨ P_k) ≤ (s choose 2) + s(n − s) + sat(n − s, P_k)." The citing paper's Theorem 1.2 (page 2) proves the conjecture for s = 3. The open statement is therefore the case s ≥ 4. A counterexample is a graph G of order n ≥ a_k + s, with k ≥ 3 and s ≥ 4, that contains no copy of K_s ∨ P_k, gains a copy when any one missing edge is added, and has fewer than (s choose 2) + s(n − s) + sat(n − s, P_k) edges. Both saturation numbers must be computed under this missing-edge definition. An edgeless or otherwise vacuous host is not saturated in this sense.
