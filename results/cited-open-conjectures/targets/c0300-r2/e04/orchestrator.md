{
  "action": "deepen",
  "reason": "A pentagon needs expected independent-set size at least 15/8 but can contribute at most 2. That leaves only 1/8 of slack and tests correlations among five ports that the two-port searches did not measure.",
  "hypothesis": {
    "idea": "A planar patch with five degree-two ports on one face may force those ports to block too much of a pentagon joined to them by a matching in cyclic order.",
    "why": "For a patch independent set I, let a(I) be the independence number of the pentagon after removing the vertices matched to occupied ports. Any 3/8-marginal coloring of the joined graph must induce a patch distribution with E[2−a(I)] ≤ 1/8. A strict lower bound above 1/8 rules it out.",
    "compute": "Generate patches by placing five subdivision vertices on the boundary of one face of small planar cubic cores, allowing repeated subdivisions of an edge. Keep triangle-free patches without filtering on α. Minimize E[2−a(I)] over patch distributions with every marginal at least 3/8. For a strict hit, recover rational dual weights on the patch, give each pentagon vertex weight 1, and clear denominators. Report the explicit joined graph, verify its class, and independently enumerate α_w to certify 8α_w < 3w(V)."
  }
}
