> **Conjecture 1.** For $k \ge 2$ and $q \ge 4$, the girth of $D(k, q)$ is equal to $g_k$.

- “In this paper we consider only simple graphs, which are undirected without loops and multiple edges.”
- “For integer $k \ge 2$ and power $q$ of prime $p$”
- “$g_k$ is defined as $k + 5$ if $2 \nmid k$ and as $k + 4$ if $2 \mid k$.”
- “A backtrackless walk (BW) means a sequence $v_1v_2\cdots$ of vertices of $G$ such that any two consecutive vertices in the sequence are adjacent and $v_j \ne v_{j-2}$ for $j \ge 3$.”
- “For $n \ge 3$, a sequence $v_1v_2\cdots v_n$ of vertices is called a backtrackless circuit (BC) of length $n$ if both $v_1v_2\cdots v_n$ and $v_3v_4\cdots v_nv_1v_2$ are BWs.”
- “The girth of a non-forest graph $G$, denoted by $g(G)$, is the length of the shortest BCs.”
- “Instead of working on the original form of the graph $D(k, q)$, we will deal with the bipartite graph $\Lambda_{k,q}$, which is isomorphic to $D(k, q)$ and defined as follows (c.f. [19], [20] and [23]). The left part of vertices of $\Lambda_{k,q}$, denoted by $L_k$, consists of the vectors $[l] = (l_0, l_1, l_2, \ldots, l_k) \in \mathbb{F}_q^{k+1}$ with $l_1 = l_2$. The right part of vertices of $\Lambda_{k,q}$, denoted by $R_k$, consists of the vectors $\langle r\rangle = (r_0, r_1, r_2, \ldots, r_k) \in \mathbb{F}_q^k$ with $r_1 = 0$. Two vertices $(l_0, l_1, \ldots, l_k) \in L_k$ and $(r_0, r_1, \ldots, r_k) \in R_k$ are adjacent in $\Lambda_{k,q}$ if and only if, for $2 \le i \le k$,

  $$
  l_i+r_i=
  \begin{cases}
  r_0l_{i-2} & \text{if } i\equiv 2,3\bmod 4,\\
  l_0r_{i-2} & \text{if } i\equiv 0,1\bmod 4.
  \end{cases}\tag{1}
  $$
  ”
