{
  "action": "swarm",
  "reason": "Search at fixed m = n − s. The number of missing edges needed to beat the conjecture then depends only on m and k, and one restored edge gives an exact way to constrain the search without excluding any counterexample.",
  "hypothesis": {
    "idea": "Look for a complement F that has more than binom(m,2) − sat(m,P_k) edges and is edge-minimal subject to not embedding into T = K_{m−k} ∨ (I_s ∪ complement(P_k)), where I_s is edgeless and embedding is non-induced.",
    "why": "T is the complement of a target copy together with m−k unused host vertices. Thus F must not embed into T, but F−e must embed into T for every edge e. In particular, after relabeling, every candidate is a subgraph of T plus one marked edge outside T. This replaces unrestricted graph enumeration with an exact search.",
    "compute": "In parallel: exhaust the smallest cases s=4, k=3,4,5, starting at m=k and increasing m; search at larger s for complements with no isolates, since an isolate corresponds to a universal host vertex that can be removed while lowering s by one; and analyze m=k+1 structurally, where an embedding amounts to deleting one vertex and embedding the residual nonisolated part into complement(P_k). For each candidate, compute sat(m,P_k) exactly and independently check nonembedding and every single-edge deletion."
  }
}
