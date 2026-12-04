{
  "action": "deepen",
  "reason": "The (3,10) case is settled: on 23 vertices each red neighbourhood is a blue clique, so avoiding both targets forces red degree at most 9 and at most 103 red edges. The density obstruction requires 105. The logged 22-vertex witness therefore proves equality. The balanced C5 blow-up is a better counterexample target.",
  "hypothesis": {
    "idea": "For some t≥3, order a word with t copies of each residue modulo 5 so that colouring pairs red exactly when their labels differ by ±1 gives no blue AP_(2t+1).",
    "why": "The red graph is triangle-free, and its 5t vertices equal the prediction for (3,2t+1). Every pair of classes at cyclic distance two forms a blue clique of size 2t, so success requires the longest blue alternating path to be exactly 2t.",
    "compute": "Search unrestricted multiset words, starting at t=3,4, then 5,6,7. For each blue two-class clique C and each outside vertex x, require x to have a red path edge in the unique alternating path on sorted C∪{x}; all other path edges are blue. These are necessary cuts, not a certificate. Test each candidate by interval dynamic programming: after a blue edge (i,j), the next vertex must lie strictly between i and j and be blue-adjacent to j. Maximize over starts i<j. Return the explicit word and exact maximum if it is 2t; otherwise use a discovered forbidden path to cut the candidate."
  }
}
