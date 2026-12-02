{
  "action": "deepen",
  "reason": "The evidence favors the conjecture, but one more exact search is worthwhile: allowing seven-vertex centroid branches adds 48 rooted types, and all multiplicities can be tested without guessing an order cutoff.",
  "hypothesis": {
    "idea": "Test whether two distinct centroid inventories using branches of sizes at most seven can give the same stable specialization.",
    "why": "The 85 branch polynomials R_U are distinct irreducibles. For P=∏_U R_U and a nonzero inventory difference d, the polynomial Σ_U d_U R′_U(P/R_U) is nonzero: reduction modulo any R_U with d_U≠0 isolates that summand. Its degree is at most 525, so the first nonzero log coefficient C_k occurs by k=526. Exact ranks can give a much smaller cutoff.",
    "compute": "Impose equal mass and compute successive rational kernels until the kernel is zero. For each possible first discrepancy k and n≥24, put r=n−k. If r>max(7,k), retain only r with φ(r)≤k(k−1)/2 and impose Φ_r | D_k C_k; test the finitely many smaller r directly. Enumerate surviving integer differences with positive and negative masses at most n−1, then restore every feasible common inventory. Report a counterexample only with distinct canonical tree codes and identical exact polynomials D_n ps(X_T)."
  }
}
