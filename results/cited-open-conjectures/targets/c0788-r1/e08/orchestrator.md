{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. At n=14, the previous filter required six parallel pairs and six transverse pairs. Projecting first can certify a zero sum without the transverse pairs and can exclude whole classes of placements at once.",
  "hypothesis": {
    "idea": "Every 29-set in F₂² × F₇² has one of the eight directions L with a sufficiently flexible projected 14-term zero sum. Label the cells modulo L by q in F₂² × F₇, with occupancies c_q. Seek counts 0 ≤ k_q ≤ c_q satisfying Σk_q=14, Σk_q q=0, and Σk_q(c_q−k_q)≥6.",
    "why": "Within cell q, the restricted-sum theorem gives at least min(7,1+k_q(c_q−k_q)) possible sums along L. Cauchy–Davenport then gives all seven lifts of the projected sum, including zero. This uses only cell occupancies, not the positions within each cell.",
    "compute": "Search the 65 unresolved profiles by constraint generation. For each proposed set and direction, use a DP indexed by selected size and projected sum to maximize the slack Σk_q(c_q−k_q). On finding a witness, shrink c to b≥k while retaining slack at least six, then exclude every placement with occupancies ≥b in that direction. If all eight directions fail, compute D₁₄(0) exactly on the explicit set. Report it only if the count is zero; otherwise exclude the certified 14-subset and continue. Retain the cuts for replay rather than treating a sample as exhaustive."
  }
}
