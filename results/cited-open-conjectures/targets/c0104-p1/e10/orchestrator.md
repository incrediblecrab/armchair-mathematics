{
  "action": "deepen",
  "reason": "The evidence favors positivity, but a counterexample can still occur at b⁴. An exact spectral formula makes this first open layer testable without a new Wronskian expansion at each rank.",
  "hypothesis": {
    "idea": "At a=1, [b⁴]M(I₀,J) is coefficientwise nonnegative in x for every rank and column list. By symmetry and homogeneity, this would force any counterexample to contain a⁵b⁵.",
    "why": "Integrating the logged equation for dy/dv gives y=z(1−b+by)^b with z=exp((1−b)v). Lagrange inversion yields [zⁿ]yᵏ=(k/n) binom(bn,n−k)b^(n−k)(1−b)^(bn−n+k) for n≥k>0. A shift n=k+q with q>0 therefore costs at least b^(q+1).",
    "compute": "For each marked path, expand its y-powers by this formula, taking y⁰=1. Multiply the spectral weights by (1+b)^D Δ(J+(1−b)n) and extract b^(4−s) for s marks. Only q≤2 is needed for one mark, q≤1 for two, and q=0 thereafter. Test consecutive columns and partitions with at least three distinct positive sizes, then seek a uniform sign bound. If a grouped weight is negative, recombine all groups and verify the actual monomial directly from (8.1) before reporting a witness."
  }
}
