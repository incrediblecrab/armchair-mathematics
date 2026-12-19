{
  "action": "deepen",
  "reason": "At (q,r,k)=(9,4,4), the eleven-point case needs only one new full census: (11,5). Any (11,6) placement lacking twelve zero-sum tokens must still lack them after deleting a singleton token, so it is an extension of one of the 94 known (10,6) misses.",
  "hypothesis": {
    "idea": "Every length-68 sequence on eleven points has a 36-term zero sum. Test certificates valid for every lift before searching individual lifts.",
    "why": "With W tokens there are 68−3W ungrouped copies. Relative to two per support point, the total deficit is exactly 2 for W=16 and 5 for W=17. Choosing one carrier point per active residue therefore leaves two available copies per active residue except for at most that deficit, even when several points share a residue.",
    "compute": "Enumerate (11,5) weighted cap orbits and extend the 94 old (10,6) misses by one new singleton cap point for (11,6). Test twelve-token sums by complements of size W−12. For every miss, including the old W=16 profiles, compute ten-token sum coverage and test for six residue-zero copies under every allowed deficit placement on the chosen carriers. If all 81 ten-token sums occur, six such copies sum to 3u modulo 9 and ten disjoint tokens of residue sum −u complete 36 terms. If this test misses, restore the actual remainder capacities before searching lifts; report a counterexample only with explicit points, multiplicities, and unrestricted indexed DP count N=0."
  }
}
