{
  "action": "deepen",
  "reason": "Search over matchings that destroy known colourings, rather than testing another fixed wiring. Petersen supplies a positive control for this search.",
  "hypothesis": {
    "idea": "A connected cubic graph formed from four or six disjoint pentagons by adding a perfect matching between vertices of different pentagons may be uncolourable.",
    "why": "Every pentagon needs a C or D vertex. The matching determines which choices on different pentagons are too close and can create additional odd cycles. Petersen has exactly this structure on two pentagons.",
    "compute": "For k=4, then 6, use SAT to propose a matching with connected quotient. Test the resulting graph using exact distances. For each valid colouring found, require the next matching to create at least one same-colour path of length at most 1, 1, 2 or 3 for A, B, C or D respectively. This blocker is exact and compact: a simple path of length at most three uses at most two matching edges. Add symmetry images under pentagon permutations, rotations and reflections. For a candidate obstruction, output its edge list and a checked UNSAT proof for the colouring CNF rebuilt from its distance matrix. Only report a family exhausted if the matching solver proves UNSAT."
  }
}
