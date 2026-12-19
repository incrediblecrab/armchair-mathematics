{
  "action": "deepen",
  "reason": "The two-row certificates cannot detect a loss in a partition with three or four parts. Four original columns allow no longer partitions, so testing these shapes exhausts the missing row types in each chosen residue sector.",
  "hypothesis": {
    "idea": "Test whether a classical constituent with three or four parts loses multiplicity for G(3,4), ordered residues (0,0,1,2), and total degrees 9, 12, 15, 18. Include the lower degrees so the search does not depend on such constituents surviving near the top degree.",
    "why": "An auxiliary fifth column packages all equations of order d into one row-equivariant map. With E_ab = Σ_i x_ia ∂_ib, the coefficient of the auxiliary monomial of exponent v in E_5j^d f is the multinomial coefficient times ∂_j^v f. Thus the paper's operators can be tested directly on small column-weight spaces without building full three- or four-row monomial matrices.",
    "compute": "For each N and each partition λ of N with 3 or 4 parts, work in the Schur module S_λ(Q^5). Take source weights (r+3k,0) with k≥0 and Σk=(N−3)/3, split by the sign of the swap (12), and stack M_d(q)=Σ_{j=1}^4(1+qE_jj)E_5j^d for d=3,6,…,N. Compute the exact classical rank R; skip full-column-rank blocks. Screen the others at q=1,2 modulo 65537. For a strict increase, return N, λ, sign, an exact classical rank certificate, and a reproducible nonzero (R+1)-minor with basis ordering and indices. For surviving positive-nullity blocks, use exact pencil lifts or symbolic rank before claiming equality; a modular tie alone is inconclusive."
  }
}
