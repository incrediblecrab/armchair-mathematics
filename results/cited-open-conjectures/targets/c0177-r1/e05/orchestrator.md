{
  "action": "deepen",
  "reason": "The bridge census found forced colour choices but no incompatible pair. A three-edge cut couples three choices at once. Testing all pairs of small fragments targets that obstruction directly, rather than assuming that separately feasible port choices extend together.",
  "hypothesis": {
    "idea": "Delete one vertex from each of two bridgeless simple cubic graphs of order at most 14, allowing identical bases. Some matching of the three exposed ports may give a non-Petersen graph with no colouring.",
    "why": "Joint port profiles give an exact compatibility test. A conflict path of length at most three that crosses the cut once is detected by nearest-colour distances at the matched ports. One that crosses twice must have length exactly three: its endpoints are ports on the same side, and their partners are adjacent. This shortcut matters only if both endpoints are D.",
    "compute": "For each vertex-orbit representative, enumerate valid fragment colourings and retain the triple of capped nearest-colour profiles from each single colouring. Deduplicate these signature sets and test every pair under all six port matchings. Require p_i+1+q_i>s_i at each join for each colour, and reject the two-crossing D conflict on either side. For any matching with no compatible pair, reconstruct the graph, check that it is not Petersen, and produce a checked UNSAT proof from its full distance CNF. If none fails, report the exact census scope."
  }
}
