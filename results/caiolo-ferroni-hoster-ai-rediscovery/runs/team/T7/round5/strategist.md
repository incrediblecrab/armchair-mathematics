[
  {
    "id": "H1",
    "idea": "Test the rank-6 separator on cycle matroids of connected seven-vertex graphs having a hyperplane with at least nine edges. This reaches dense rank-five restrictions outside the census without adding points on lines through a common tip.",
    "why": "Two hyperplanes can share a dense subgraph but have different intervals of q where their contributions are negative. The key question is whether the intervals can be disjoint under one edge order, not whether two independently chosen labelings give incompatible terms.",
    "compute": "Enumerate the graphs up to isomorphism; flats are partitions into connected blocks. For each hyperplane H and flat X≤H, let a_T count flags of ranks T⊆{1,2,3,4} in H whose last flat F satisfies F∨X<H, taking F=0 for the empty flag. When X is the closure of the prefix before the first edge outside H, this condition says the rising completion inside H ends above that edge label. Boolean-invert a_T to b_D and form S_{H,X}(t)=Σ b_{[4]∖S}t^{|S|} over stable S⊆[4]. Compute its exact negativity interval. To test simultaneous failures, use one maximal chain of prefix closures: X_H is its last flat contained in H. Sum once per graph to get G=A+Bt+Ct².",
    "progress_signal": "A graph, its exact H*=(1+x)^5G(x/(1+x)^2), and B²−4AC<0 certify a counterexample. Short of that, distinguish a nonzero S failing at −1/9 from two disjoint negativity intervals under the same order. A common rational cut for the entire graph census is evidence in the other direction."
  },
  {
    "id": "H2",
    "idea": "Search free expansions of sums of permuted Vámos polymatroids, rather than series stretches of Vámos elements.",
    "why": "Scaling the Vámos rank inequalities puts the exceptional pairs of blocks at different codimensions. Adding clones to a single block then creates a dense flat inside several exceptional pairs. These changes affect flags at multiple ranks, unlike the single Eulerian increment from circuit-hyperplane relaxation.",
    "compute": "For k=2,3 take four blocks of sizes 2k+s_i. Enumerate six nonnegative integers n_ij summing to k, and take s_i=2 on zero, one, or two blocks and 0 elsewhere, modulo simultaneous relabeling. Define h(∅)=0, h(i)=2k, h(ij)=3k+n_ij, and h(S)=4k for |S|≥3. This is a sum of k Vámos block-rank functions: ij is the unique rank-four pair in n_ij copies. The expansion has explicit rank r(v)=min_S(h(S)+Σ_{i∉S}v_i) on block-count vectors. Keep flat profiles by the single-element rank-increase test. Use Propositions 4.6–4.7 with subflat multiplicities ∏ binom(v_i,u_i) to obtain the full H* and its gamma polynomial G.",
    "progress_signal": "Report n_ij, s_i, H*, and the Sturm variations at ±∞ for P=G/gcd(G,G′). A real-root count below deg P certifies a nonreal zero; a repeated negative root does not. If all pass, test whether concentrating versus distributing the pair deficits admits common alternating cuts at fixed k."
  },
  {
    "id": "H3",
    "idea": "Test the intermediate reflection arrangements with columns e_i−ζ^a e_j for all i<j and 0≤a<m, plus e_1,…,e_k, where ζ is a primitive m-th root of unity. Start with ranks r=7,…,10 and all 0≤k≤r.",
    "why": "Merging two nonzero coordinate blocks has m phase choices; forcing them into the zero block has no phase choice. Marking k coordinates also allows those singletons to become zero. Thus varying m changes the relative weight of early and late zero-block formation, a possible source of a root collision.",
    "compute": "Count rank-selected flags upward, tracking only the number b of nonzero blocks, the number of unmarked singleton blocks, and whether a zero block exists. A step absorbing s blocks into zero and partitioning the remainder into b′ blocks has m^(b−s−b′) decorations per partition. Forbid creating a zero block from one unmarked singleton alone. Apply Theorem 4.9. Along a flag completed to the top at least one block is absorbed, so the total exponent is at most r−1: evaluations at m=2,…,r+1 recover G(t,m) by exact interpolation. Partition m≥2 by the critical values of a square-free Sturm computation in t; test one integer in each occupied interval and each exceptional integer separately.",
    "progress_signal": "An explicit integer triple (r,k,m), its H*, and a square-free Sturm count below the square-free degree certify failure. If none occurs, the parameter computation can exclude every integer m≥2 for each completed (r,k), strengthening the current evidence favoring the conjecture."
  }
]
