{
  "action": "deepen",
  "reason": "The four-port certificate does not extend even to a triangle with one port per vertex. If all three pendant edges have color 0 and a 1+2 split uses disjoint strong palettes, both triangle edges crossing the split must have color 1. They meet at the singleton vertex. This rules out the shortcut, not an unrestricted coloring, and makes three-edge cuts a useful next test.",
  "hypothesis": {
    "idea": "Replace each Petersen vertex independently by a three-port fragment obtained by deleting one vertex from K₄, K₃,₃, Petersen, or seed 584. Some mixture and port ordering may have incompatible unrestricted boundary states.",
    "why": "Unlike the tested bridge lobes, each fragment must satisfy three joins simultaneously. The Petersen template can expose a global incompatibility even when every neighboring pair admits a join.",
    "compute": "Enumerate each ordered fragment’s exact states with no palette restrictions: at each port record the pendant color and the set of strong colors on incident internal edges. A join requires equal pendant colors and disjoint strong sets; these conditions are exact because the join edges form a matching. Search fragment assignments on the Petersen template. After a successful solve, discard every assignment supporting the same state at every vertex, since the witness works for all of them. For any incompatible assignment, emit the expanded cubic graph and verify it independently with an unrestricted six-color CNF and a checked UNSAT proof."
  }
}
