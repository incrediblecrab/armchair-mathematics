{
  "action": "deepen",
  "reason": "Six settings are the first unresolved case. A cap of 15/8 in the ellipsoid problem would also settle seven settings by deletion. The scalar endpoint has an exact stability bound that makes the near-equality region a better target than an unrestricted channel scan.",
  "hypothesis": {
    "idea": "For n=6, the cap 15/8 survives even if the transverse components of the six decoder vectors are allowed arbitrary dimension. Test this by optimizing their Gram matrix rather than searching over angles.",
    "why": "After sign flips and sorting, write h_j=(√q a_j,√(1−q) v_j) with 1≥a₁≥⋯≥a₆≥0 and ‖v_j‖²≤1−a_j². At q=1, convex interpolation between the sorted cube vertices gives E|Σ s_j a_j|≤15/8−(3/8)(1−a₅), since β₅=β₆=15/8 and β₄=3/2. Equality holds exactly when a₅=1; the sixth coordinate is free. Thus a near-endpoint proof must cover a line of equality cases, not just six identical axes.",
    "compute": "For fixed (q,a), maximize (1/32)Σ_s t_s over the 32 antipodal sign classes, subject to G≽0, G_jj≤1−a_j², t_s≥0 and t_s²≤q(s·a)²+(1−q)sᵀGs. Dropping rank(G)≤2 makes this a semidefinite upper bound. Search 75/128<q<1, then certify caps with rational dual bounds over sorted parameter boxes. Near q=1, prune using the scalar stability bound plus √((1−q)Σ_j(1−a_j²)) as an upper bound on the transverse contribution. If the relaxation exceeds 15/8, test rank two before attempting channel realization. Count a counterexample only with an exact Choi matrix, preparations, POVMs and both individual scores above 21/32."
  }
}
