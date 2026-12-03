{
  "action": "deepen",
  "reason": "Two independently moving rows are the smallest case not covered by the synchronized-row bound that still admits an exact one-fold optimization. This allows a search over continuous velocities and offsets without rounding a fractional cover or solving a large grid problem.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Use two vertical bands with distinct speeds. Within each band, let several rectangles move horizontally at different speeds. Test whether the bands can save more together as they cross than either saves alone.",
    "why": "On each tetrahedral slice, the bands induce at most three active row types: first only, second only, and overlap. Rows of one type have the same covered horizontal set, so an optimal edge completion can leave either all or none of that type unpaid.",
    "compute": "Start with the regular tetrahedron in equal edge-cost coordinates. For slice widths X,Y, let h_j be the height of row type j and H_j its covered horizontal set. The exact saving is the maximum of zero and Σ_{j∈J} h_j + length(⋂_{j∈J} H_j) − max(X,Y) over nonempty subsets J of the active types. Integrate this piecewise-affine maximum by endpoint crossings and branch crossings. Start near the known fast two-rectangle family, whose saving/price tends to one; vary the relative band speed, phase, and horizontal subdivisions. Require a strict rationally certified excess over the rectangle prices in the same metric."
  }
}
