{
  "action": "swarm",
  "reason": "The definitions give an exact recurrence that needs only flat ranks and containment counts. This makes it practical to search both small explicit matroids and large parameterized families without computing every interval’s Möbius function.",
  "hypothesis": {
    "idea": "Test whether contrasting flat densities can break real-rootedness. Search truncations of direct sums of unequal uniform matroids, nested matroids with large rank jumps between cyclic flats, and graphic matroids built from cliques of unequal sizes sharing an edge. Use small catalogued matroids as an independent search.",
    "why": "These families vary the numbers of flats and chains through different ranks while retaining enough symmetry for exact computation. Ranks 5 and 6 are cheap first targets: after removing the forced factor 1+x in rank 6, the reciprocal quartic reduces to a quadratic in x+1/x. Continue to higher ranks rather than treating a low-rank pass as decisive.",
    "compute": "Write d=r(t)-r(s), T_st=(-x)^d, and C_st=(-1)^d(1+x+...+x^d). For the dual kernel K, the definitions give T K=zeta^sgn and T(K-xI)=(1-x)C, hence C H*=T. Starting with H*_{tt}=1, compute H*_{st}=(-x)^d-sum_{s<u<=t} C_{su} H*_{ut}, grouping equivalent upper intervals with exact multiplicities. For a reciprocal quartic ax^4+bx^3+cx^2+bx+a, both roots of ay^2+by+c-2a must lie in (-infinity,-2]; use exact Sturm counts on square-free factors in higher ranks. Recompute any failure from the original kernel and report the explicit matroid, polynomial, and exact root obstruction."
  }
}
