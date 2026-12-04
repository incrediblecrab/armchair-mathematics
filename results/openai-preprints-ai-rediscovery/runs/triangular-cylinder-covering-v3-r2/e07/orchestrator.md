{
  "action": "deepen",
  "reason": "Search for a counterexample using planar base cells rather than assigning whole tetrahedra to axes. This charges a base cell only once when it covers points on both sides of the midpoint cut, and lets different axes cover different parts of the same tetrahedron.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Split one vertex of the sharp tetrahedron into two nearby rational vertices. Keep the two original rail directions and add transverse directions joining vertices or seams on opposite sides of the cut. Allow disconnected polygonal bases.",
    "why": "The original tetrahedron gives an exact half-cost benchmark. Splitting a vertex changes the minimum shadow while retaining much of the sharp cover. The earlier trimmed-seed exclusion does not rule out disconnected repair bases.",
    "compute": "Partition each candidate shadow by rational lines, including the original sharp base boundaries. Solve a binary area-minimization problem with one variable per planar cell. For each uncovered open 3D chamber in the body, add the constraint that at least one of its projected cells must be selected. Use closed selected cells so coverage of the interior implies coverage of the boundary. Compute the minimum shadow independently from the facet brightness formula on the rays of its normal arrangement. Pursue a Lean certificate only for an exact strict gap, not a fractional one."
  }
}
