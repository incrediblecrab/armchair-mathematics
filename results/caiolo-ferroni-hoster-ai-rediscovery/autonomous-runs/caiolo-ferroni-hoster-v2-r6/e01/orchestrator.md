{
  "action": "swarm",
  "reason": "Search several families in parallel. Large projective geometries give a sensitive regime: in fixed rank r, the polynomial normalized by its constant term tends to (1+x)^(r-1) as q grows. The question is whether those repeated limiting roots can split off the real axis. Ranks 5 and 6 are cheap to test because their gamma polynomials are at most quadratic.",
  "hypothesis": {
    "idea": "Test projective geometries and their truncations, truncations of direct sums of lines with unequal sizes, and graphic matroids of graphs formed from several internally disjoint paths of unequal lengths between two vertices.",
    "why": "The first family probes a repeated-root limit; the other two vary flat counts unevenly across ranks. A negative quadratic gamma discriminant would give a short exact certificate.",
    "compute": "Write Z_a(s,t)=a^rho(s,t). The definitions give (Z_{-1}-x Z_{-x})H*=(1-x)Z_{-x}, so compute H* by triangular recurrence using integer polynomials, grouping flats with isomorphic upper intervals. In ranks 5 and 6 expand H*=(1+x)^(r-1) Gamma(x/(1+x)^2) and test the discriminant exactly. In higher ranks use square-free factorization and Sturm counts. Recompute any hit from the original Möbius-kernel recurrence at explicit matroid parameters."
  }
}
