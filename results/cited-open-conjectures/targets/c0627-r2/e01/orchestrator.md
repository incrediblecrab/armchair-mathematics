{
  "action": "swarm",
  "reason": "At the claimed threshold, a counterexample is exactly a sequence S whose total sum is absent from the sums of its r(q−1)-term subsequences. This complement criterion is independent of k except through S, so it gives all searches the same exact test.",
  "hypothesis": {
    "idea": "Test three obstruction families: perturbations of the sharp lower-bound sequence, supports with few affine relations, and configurations lifted from C_p^r to C_{p²}^r. Prioritize k=r without assuming it is the only possible failure.",
    "why": "The sequence consisting of kq−1 zeros and q−1 copies of each basis vector misses a kq-term zero sum just one term below the threshold. It gives a concrete starting point for multiplicity changes; the lift search separately tests whether a subsequence that works modulo p can be obstructed modulo p².",
    "compute": "For each candidate of length kq+r(q−1), set d=r(q−1) and T=sum(S). Compute [y^d X^T] in ∏_g(1+yX^g)^{m_g} over the integer group ring, truncating above degree d. The coefficient counts indexed complements exactly. Retain only coefficient-zero candidates and report q,r,k and every nonzero multiplicity for independent verification."
  }
}
