{
  "action": "deepen",
  "reason": "No counterexample is known from these runs. Test the remaining capped A×A family across all supports at once: one feasible margin pair can eliminate every half-capacity matrix that admits it, not just matrices containing the particular witness found.",
  "hypothesis": {
    "idea": "Every 5×5 integer matrix h with entries in [0,7] and total 81 admits a 48-term zero sum modulo 8 on A×A.",
    "why": "Every legal length-186 matrix M has floor(M/2) of total at least 81, so a proof gives a doubled 96-term witness even under arbitrary cellwise +8 shifts. Conversely, every total-81 h lifts to a legal M by doubling h and adding one on 24 cells. Thus a failure produces concrete candidates, though not yet a counterexample.",
    "compute": "Search symbolically over h, without fixing its support. There are 595 nonnegative margins of total 48 congruent modulo 8 to a multiple of (−1,1,1,1,−2). Whenever a row/column pair R,C is feasible for the current h, require every surviving h to block that pair: for some row set I and column set J, h(I,J) ≤ R(I)+C(J)−49. Add the same constraint for symmetry-equivalent pairs. Infeasibility closes the family. If an h blocks every pair, test its 25 explicit lifts for actual 96-term witnesses modulo 16; report a counterexample only with the explicit M and an exact zero indexed coefficient."
  }
}
