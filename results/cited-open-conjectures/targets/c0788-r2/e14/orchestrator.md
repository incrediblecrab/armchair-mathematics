{
  "action": "deepen",
  "reason": "The reported searches favor the conjecture but do not prove it. At n=18, nine occupied heights is the first unresolved case. Pairing each partial selection with its complement gives a way to prune whole families of row profiles without discarding a possible counterexample.",
  "hypothesis": {
    "idea": "No 37-point avoiding set at n=18 has a selected direction with exactly nine occupied heights and largest row 5–7.",
    "why": "Translate the heights so their total is 0 mod 18; this is possible because 37 ≡ 1 mod 18 and does not change any 18-subset sum. For a partial row profile B, the q unassigned points therefore have known total height h = −sum(B). If k of them have sum t, their complement has sum h−t. Bounding these two contributions jointly strengthens the independent minimum bounds.",
    "compute": "Let w(s)=108[18|s]−36[9|s]−24[6|s]+8[3|s]−3[2|s]+1. By exact DP compute F_j(t), the sum of w(t+sum I) over indexed j-subsets I of B, taking F_j=0 for impossible j. Twice the completed direction score is at least Σ_{k=0}^q binom(q,k) min_{t mod 18}(F_{18−k}(t)+F_{18−q+k}(h−t)). Prune only if this is strictly positive. Apply the row, triple, C₆ occupancy and block tests to survivors. For any surviving full set, report its coordinates and independently compute N by cardinality-and-two-coordinate DP; only N=0 certifies a counterexample."
  }
}
