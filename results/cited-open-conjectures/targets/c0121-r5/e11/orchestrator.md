{
  "action": "deepen",
  "reason": "Test a powered diagonal crossing a separator, rather than another product confined to its two sides. Gluing two heptagons gives an A9 family where many Ptolemy resolutions can contribute to one coefficient, yet each contribution requires only two A4 coefficient extractions. The previous glue certificates do not control this sum.",
  "hypothesis": {
    "idea": "In the 12-gon, take a seed containing s=p06 and M=L R p_uv^D, with 1≤u≤5, 7≤v≤11, and L,R compatible local cluster monomials that do not cross p_uv. Look for adjacent slice entries dominated by different resolutions of p_uv^D, producing a valley after summation.",
    "why": "Give p_ij degree (-1)^i+(-1)^j. Boundary edges have degree zero and s has degree two, so fixing the eight other seed exponents uniquely determines the s exponent. Along a degree-zero seed coordinate it stays fixed. Thus setting s=1 loses no coefficient on the target row, while leaving the resolution index k free: p0u and pu6 have the same degree, as do p6v and p0v.",
    "compute": "For a left-hand row q, set s=1 and tabulate A(q,k)=[x^α(q)]L p0u^k pu6^(D-k) and B(k)=[y^β]R p6v^k p0v^(D-k). Ptolemy gives the exact row G(q)=Σ_k binom(D,k)A(q,k)B(k). Reuse the side tables across the 42 triangulations of each heptagon. Prioritize rows where multiple k contribute and their modes differ; vary D and unequal local powers. Check consecutive triples and descent-then-ascent patterns with absent entries retained as zeros. For any failure, restore the s exponent by grading and independently reconstruct the entries in the ordered A9 seed."
  }
}
