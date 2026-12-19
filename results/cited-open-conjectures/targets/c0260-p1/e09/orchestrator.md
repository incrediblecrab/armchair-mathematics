{
  "action": "deepen",
  "reason": "The cubic (1,2^7) question is settled affirmatively. For (1^2,2^4), there is a new way to screen mixed odd rims: forcing two neighbors of each rim break to share a strong color can make the rest greedily colorable. Search for graphs that defeat this condition, then test them without restrictions.",
  "hypothesis": {
    "idea": "Test cyclic expansions of this explicit quotient: start with K_{8,6} on a_0,…,a_7 and b_0,…,b_5, delete a_i b_{i mod 6} for every i, and add b_0 b_1. Replace each vertex by a rim in a chosen cyclic order of its incident edges. Every expansion has eight pentagons and six heptagons. The quotient is nonbipartite and has no perfect matching: eight independent a-vertices have only six neighbors.",
    "why": "Let M be the joins and H their distance-at-most-two conflict graph; Δ(H)≤4. Choose one break edge per rim, with distinct breaks at distance at least three. Seek an independent set R in H containing at least two of the joins conflicting with each break. Give R one strong color. If H−R is connected and some remaining vertex sees two members of R, color greedily toward that vertex, leaving it last: every earlier vertex has an uncolored neighbor, and the last sees a repeated color. Each break conflicts with at most four joins, two colored alike, so it has a free strong color. The remaining rim paths alternate the two ordinary colors.",
    "compute": "Vary the cyclic orders and solve exactly for the breaks and R, prioritizing non-3-edge-colorable expansions. When the sufficient condition fails, run unrestricted six-color SAT on that expansion. Only report a counterexample with its cyclic orders and a checkable UNSAT proof for the full edge-distance encoding; failure to find R is not a certificate."
  }
}
