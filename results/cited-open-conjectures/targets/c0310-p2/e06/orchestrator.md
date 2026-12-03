{
  "action": "deepen",
  "reason": "The cubic is the first coefficient not covered by the quadratic certificate. There is a way to group all shifts of total size three into nonnegative determinants at once, leaving only shifts of size at most two to analyze.",
  "hypothesis": {
    "idea": "Prove [t^3]F >= 0 for every consecutive-row minor by showing that the grouped size-three terms dominate the lower-shift corrections. By the Schur reduction this would exclude cubic counterexamples for arbitrary rows.",
    "why": "Write N_j=j+1 for each column index j. At t=0 the shift kernel is T(N,K)=e_{N-1}(1,...,K-1), zero for K<N. This is a planar path matrix: a path from (0,N-1) to (K-1,0) chooses N-1 downward steps, with a step at position m weighted by m. Thus, for a fixed sorted set K of final columns, summing over assignments gives Delta(K) det[T(N_i,K_j)] >= 0. Repeated final columns contribute zero at this order, though their derivatives at lower orders must be retained.",
    "compute": "First verify this exact expansion from y=exp(-G), (1-t)z=y^t-y: F=(1-t)^(sum N) sum_{K_i>=N_i} t^L Delta((1-t)K+tN) product_i T_t(N_i,K_i), where L=sum_i(K_i-N_i), T_t(1,K)=1 for K>=1, and T_t(N+1,K)=sum_{m=N}^{K-1} ((1-t)m+tN) T_t(N,m). Extract the cubic using only L<=3. Keep the L=3 terms grouped as path determinants; compute the signed L<=2 corrections exactly, including derivatives at collisions, and seek bounds against those determinants. If a column set gives a negative total, verify [t^3] directly from the original product determinant before reporting it."
  }
}
