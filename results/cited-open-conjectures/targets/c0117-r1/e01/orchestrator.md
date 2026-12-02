{
  "action": "team",
  "reason": "An exact search can test every coefficient at modest sizes. Two independent tail searches can reach larger sizes without enumerating all partitions.",
  "hypothesis": {
    "idea": "Test three possible locations for a negative coefficient: the interior at small sizes, fixed low degree at large sizes, and fixed distance below the maximum degree at large sizes.",
    "why": "By Robinson–Schensted, P_{r,k} is the sum of (f^λ)^2 over partitions λ of r with λ₁=k. Thus each tail can be computed exactly by restricting the shapes before taking products.",
    "compute": "First test all m≤n with n+1≤45 and all degrees d, using the hook-length formula and P₀=1. Independently extend the search for d≤6 using only λ₁≤6, and for d=m+n−j with 0≤j≤6 using only shapes with at most six boxes below the first row. Include both m=n and unequal indices. For any negative coefficient, report (m,n,d) and both exact product coefficients."
  }
}
