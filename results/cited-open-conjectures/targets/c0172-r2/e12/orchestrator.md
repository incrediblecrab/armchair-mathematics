{
  "action": "deepen",
  "reason": "A one-hub right shore can exclude any chosen 31 of the 32 left seam words. Splitting its hub creates two coupled neighborhood requirements, and the resulting family still admits an exact search.",
  "hypothesis": {
    "idea": "A marked right shore with exactly two adjacent interior core vertices may exclude all 32 words of the fixed left shore.",
    "why": "If the interior edge is hk, its incident faces are xhk and yhk for distinct boundary vertices x,y. What remains is two triangulated polygons attached along x–h–y and x–k–y. This decomposition covers every adjacent two-hub case.",
    "compute": "First split the hubs of the 32 singleton representatives at every pair of rim neighbors. Test all four markings of the two new faces against all 32 words: a split can restore previously excluded words. Then extend to arbitrary polygon markings and private boundary lengths by interval-table closure. Retain joint colors, open-neighbor masks and guard coverage at x,y,h,k until the join; reject duplicate xy edges and forbidden shared nonseam edges. For an empty intersection, reconstruct the face list and marking and verify a checked UNSAT proof on the final graph with no seam colors fixed."
  }
}
