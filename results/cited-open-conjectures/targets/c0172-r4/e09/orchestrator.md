{
  "action": "deepen",
  "reason": "The two-neighbors-in-U filter is the only stated gap in the standalone search through parent order 18. Test the cases it skipped before moving to larger parents: each coloring witness gives a single clause that can rule out many skipped cases at once.",
  "hypothesis": {
    "idea": "A skipped untouched set U may yield a counterexample when every bounded face disjoint from U is stellated. Search that complement exactly, without assuming the filter is valid.",
    "why": "Let u_v mean v is untouched and m_f mean face f is marked. For any core coloring c, let R(c) be its nonrainbow bounded faces and D(c) its vertices failing the original open-neighborhood test. By the stellation reduction, c fails to extend exactly when some face in R(c) is marked or some vertex in D(c) is untouched. Thus every coloring gives a necessary clause for a counterexample. For proper c this reduces to U intersecting D(c).",
    "compute": "For each deletion core, encode m_f iff all its corners are outside U, and u_v iff no incident bounded face is marked. Restrict to the previously skipped cases. Seed the search with the inclusion-minimal D(c) clauses from proper colorings. For each surviving assignment, solve its exact core-coloring problem. If a witness c exists, add the clause (OR over f in R(c) of m_f) OR (OR over v in D(c) of u_v) and repeat. If no witness exists, reconstruct the stellated graph and independently certify zero colorings directly from its open neighborhoods. Process parent orders 16, 17, 18 in sequence and report exactly which complements were exhausted."
  }
}
