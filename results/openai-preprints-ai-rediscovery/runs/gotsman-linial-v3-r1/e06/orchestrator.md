{
  "action": "deepen",
  "direction": "bound",
  "reason": "Target dense, high-rank quadratics by estimating the crossing event jointly with the edge increment. A scalar normal approximation followed by truncating the increment loses a logarithmic factor; the joint event is a union of two convex wedges and needs no truncation.",
  "hypothesis": {
    "idea": "Write q = Σ_{j<k} a_jk x_j x_k with variance 1. Assume the symmetric coefficient matrix has operator norm ≤ K/√n, entries bounded by K/n, and each row has Euclidean norm at least 1/(K√n). Prove I(sign(q−t)) ≤ C_K√n uniformly in t.",
    "why": "Write q = Q_i + x_i L_i, with both Q_i and L_i independent of x_i. A crossing implies |Q_i−t| ≤ |L_i|, including ties. The midpoint and increment are uncorrelated by parity, Var(Q_i) = 1−Var(L_i), and Var(L_i) ≤ K²/n. For the matching Gaussian pair the wedge probability is therefore O_K(1/√n), uniformly in t. An additive approximation error of that same order suffices.",
    "compute": "Resample one of the n−1 remaining bits to form an exchangeable pair for the standardized vector (Q_i,L_i). Its two regression rates are exactly 2/(n−1) and 1/(n−1). Calculate the conditional covariance fluctuations and jump moments, then check whether a bivariate convex-set Berry–Esseen bound gives O_K(1/√n) on the two wedges. If a general bound loses a power or logarithm, isolate the offending term and estimate it for wedges rather than claiming the smooth-test rate suffices."
  }
}
