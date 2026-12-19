{
  "action": "swarm",
  "reason": "Start at k=r, where the conjecture first applies, but also test k=r+1 rather than assuming monotonicity. Compare perturbations of the sharp lower-bound sequence with short-support constructions whose affine relations restrict attainable subsequence lengths.",
  "hypothesis": {
    "idea": "At N=(k+r)q-r, look for a sequence whose total sum cannot be attained by any deletion of exactly r(q-1) terms.",
    "why": "Taking indexed complements makes this obstruction equivalent to the absence of a kq-term zero sum. It also fixes the deletion length independently of k, so the same search can test several k values.",
    "compute": "For each candidate with distinct support elements g and multiplicities m_g, compute the coefficient of z^{r(q-1)}X^{sum_g m_g g} in the product of (1+zX^g)^{m_g}, using exact integers and group addition in the exponents. A zero coefficient certifies failure; retain q, r, k and the full multiplicity table for independent verification."
  }
}
