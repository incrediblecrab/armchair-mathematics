{
  "action": "deepen",
  "reason": "Search the off-diagonal Schur coefficients first. The diagonal coefficient is the hook product in (1.1). For k = -d, the exponent arm(c) - d(leg(c)+1) ends each row negative and drops by at most one per step to the right. Thus a positive exponent forces a zero factor in that row; otherwise every nonzero factor becomes positive after normalization. The diagonal cannot supply a counterexample.",
  "hypothesis": {
    "idea": "A small partition may have a negative off-diagonal coefficient even when its diagonal coefficient vanishes at t = q^(-d).",
    "why": "A zero in the hook product need not annihilate the whole integral form: an off-diagonal coefficient of P_mu can have a pole there. Substituting before cancellation could therefore hide a witness.",
    "compute": "In increasing size n through 10, expand each generic J_mu in the Schur basis once and cancel each coefficient before specializing. For d = 1,...,n+1 and d = 2n+1, substitute t = q^(-d), divide by (q-1)^n, and inspect every Laurent coefficient exactly. For the first negative term, record (mu, lambda, d, exponent), then independently reconstruct the generic coefficient by Macdonald Gram–Schmidt and (1.1). A power of q can shift the certified negative term but cannot remove it."
  }
}
