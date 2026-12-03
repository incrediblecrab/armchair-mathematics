{
  "action": "deepen",
  "reason": "The three-edge join census tested two fragments at a time. It did not test whether one fragment can satisfy three different neighbours simultaneously. A Petersen quotient tests that distinction on ten vertices using the existing fragment signatures.",
  "hypothesis": {
    "idea": "Replace each vertex of the Petersen graph by a connected three-port fragment from the deletion census. Search for a choice of fragments and port permutations whose local colouring requirements are jointly inconsistent.",
    "why": "Restrict to fragments whose ports are pairwise nonadjacent. Then a path crossing two joins has length at least four, so every forbidden distance is visible inside one fragment or across one join. The resulting constraint problem is exact, and an inconsistency around a quotient cycle need not appear in any two-fragment test.",
    "compute": "For each oriented fragment tabulate all simultaneously realizable triples of port states (colour, distance to C capped at 2, distance to D capped at 3). Retain inclusion-minimal tables: replacing a table by a subset cannot restore colourability. Across each quotient edge require different port colours and clearance sums at least 2 for C and 3 for D. Search mixed layouts by witness blocking: each satisfying assignment rules out every layout whose ten tables contain its respective triples. If a layout has no assignment, emit its expanded edge list and independently certify UNSAT with a proof checked against the colouring CNF built from distances in that graph."
  }
}
