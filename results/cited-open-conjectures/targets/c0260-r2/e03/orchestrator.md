{
  "action": "deepen",
  "reason": "The 44-vertex cap left 11,821 unordered pairs of known fragment types untested. Boundary colorings can settle many of these pairs at once without solving each glued graph separately.",
  "hypothesis": {
    "idea": "A previously excluded pair of four-edge-cut fragments admits no compatible boundary colorings for some port bijection.",
    "why": "First test a sufficient condition for compatibility: color all four cut edges with the same ordinary color and use at most two strong colors on internal edges incident to the ports. If both fragments admit this pattern, relabel their strong colors to use disjoint pairs at the ports. Then every bijection works: a distance-two conflict between internal edges on opposite sides would have to pass through a cut edge.",
    "compute": "Represent each cut edge by a pendant edge in each fragment. For pairs not settled by the sufficient condition, verify that the cut ports are distinct and compute realizable signatures: the four pendant-edge colors and, at each port, the set of strong colors on incident internal edges. For each of the 24 bijections, test whether the cut-edge colors agree and opposite strong sets are disjoint, allowing independent color relabeling on each side. For matching cuts this test is exact. If no signatures match, output the explicit glued graph and independently verify a full-graph six-color SAT encoding with a checkable UNSAT proof."
  }
}
