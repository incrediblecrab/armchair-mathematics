{
  "action": "deepen",
  "direction": "bound",
  "reason": "Test whether near-two-hit fibers admit two moving graphs whose coordinates are signed residual literals or constants. A local support bound can turn an approximate fit into an exact one; the research target is to derive the fit, not assume it.",
  "hypothesis": {
    "idea": "A hit outside both graphs violates one coordinate equality from each. Those two violations define a cell of codimension at most two, even if they involve the same pivot coordinate.",
    "why": "On a nonempty cell, signed-literal substitution preserves degree after multilinearization. One nonzero value therefore forces ambient hit mass at least 2^(-d-2), or mean outside-hit count at least 1/4. If the total mean outside count is strictly below 1/4, every hit lies on the graphs. Then s≤2 and E[s]=2 force exactly two hits everywhere.",
    "compute": "Formalize the cell bound, including coincident indices. If η is the probability of a doubleton fiber not covered by the two graphs, the outside count is at most 2δ+2α+2η. Use the first and second pivot moments to fit literal graphs below the 1/4 cutoff, or construct admissible low-δ fibers that obstruct such a fit."
  }
}
