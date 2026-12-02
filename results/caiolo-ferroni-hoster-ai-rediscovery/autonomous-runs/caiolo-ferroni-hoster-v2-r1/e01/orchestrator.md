{
  "action": "swarm",
  "reason": "Start with families whose flat lattices can be computed without enumerating every flat. This lets us test both asymmetric examples at small rank and extreme parameters where two real roots might collide.",
  "hypothesis": {
    "idea": "Search nested matroids with large flats at separated ranks, truncations of direct sums of long lines and Boolean factors, and graphic matroids of graphs joined along a clique. Use uniform and Boolean matroids as controls.",
    "why": "The dual Chow polynomial depends on flag counts, not just counts of flats at each rank. These families vary how often large flats occur in the same flag, while retaining enough symmetry for exact computation.",
    "compute": "Write d=ρ(s,t), S_st=1+x+⋯+x^d, and Z_st=x^d. The definitions give (H*)^sgn=S^(-1)Z: before the sign twist, χ^rev−xI=Z^(-1)(ζ−xZ) and ζ−xZ=(1−x)S. Solve this triangular system exactly, grouping flats by symmetry. Start at ranks 5–10 and vary block sizes independently. For a candidate, report explicit matroid parameters and the integer polynomial; use square-free factorization and Sturm counts to certify fewer real roots than its degree, counting multiplicities, or to certify a positive root."
  }
}
