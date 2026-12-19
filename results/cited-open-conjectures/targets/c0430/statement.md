> They conjectured that the lower bound for \(t \equiv 3 \pmod{6}\) can be strengthened to \(6t + 3\).

- “We next consider the case \(k = 3\). Erveš and Žerovnik [6] determined the rainbow 3-domination number of \(P(6t,t)\) exactly for several infinite subfamilies.” “Moreover, for \(t \equiv 3 \pmod{6}\) they established
  \[
  6t < \widetilde{\gamma}_3(P(6t,t)) \leq 6t + 6.
  \]”
- “The generalized Petersen graph \(P(6t,t)\) has vertex set
  \[
  V(P(6t,t))=\{u_0,u_1,\ldots,u_{6t-1}\}\cup\{v_0,v_1,\ldots,v_{6t-1}\},
  \]
  and edge set
  \[
  \begin{aligned}
  E(P(6t,t))={}&\{u_i u_{i+1}:0\leq i\leq 6t-1\}\\
  &\cup\{u_i v_i:0\leq i\leq 6t-1\}\\
  &\cup\{v_i v_{i+t}:0\leq i\leq 6t-1\},
  \end{aligned}
  \]
  with indices taken modulo \(6t\). Hence \(|V(P(6t,t))|=12t\). In this section we assume that \(t\geq 2\).”
- “Throughout the paper, all graphs are finite, simple, and undirected. For a graph \(G\), we denote its vertex set and edge set by \(V(G)\) and \(E(G)\), respectively.” “For a vertex \(v\in V(G)\), its open neighborhood is denoted by \(N_G(v)\), or by \(N(v)\) when the graph is clear from the context.”
- “For a positive integer \(k\), let \([k]=\{1,2,\ldots,k\}\). A rainbow \(k\)-dominating function of a graph \(G\) is a function
  \[
  f:V(G)\to\{\varnothing,\{1\},\{2\},\ldots,\{k\}\}
  \]
  such that, for every vertex \(v\in V(G)\) with \(f(v)=\varnothing\),
  \[
  \bigcup_{u\in N(v)}f(u)=[k].
  \]”
- “The weight of \(f\) is
  \[
  w(f)=|\{v\in V(G):f(v)\neq\varnothing\}|.
  \]
  Let \(R_k(G)\) be the set of all rainbow \(k\)-dominating functions of \(G\). Then, the rainbow \(k\)-domination number of \(G\) can be defined as follows.
  \[
  \widetilde{\gamma}_k(G)=\min_{f\in R_k(G)}w(f).
  \]”
