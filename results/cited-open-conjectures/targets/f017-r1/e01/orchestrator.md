{
  "action": "deepen",
  "reason": "There is a concrete 13-vertex candidate with predicted endpoint distance 9, one above the Hirsch bound of 8. Verify this candidate directly before broadening the search.",
  "hypothesis": {
    "idea": "Use new vertices a=10, b=11, c=12. The 18 facets are obtained by appending a to each of [0127,0257,1237,0258,1367], b to each of [0258,1367,0568,1368,0368,1568,0348,1569], and c to each of [0348,1569,0349,1459,3459]. Take endpoints 0127a and 3459c.",
    "why": "Every dual edge either changes the old tetrahedron by one dual edge while keeping its new vertex, or changes the new vertex while keeping the tetrahedron. The projected endpoints are distance 7 in the supplied 3-dimensional witness. No tetrahedron occurs in both the a and c lists, so at least two additional steps are required. The path 0127a–0257a–0258a–0258b–0568b–0368b–0348b–0348c–0349c–3459c attains 9. The old missing triangle 013 persists, so the complex is not flag.",
    "compute": "Enumerate the downward closure and build the dual graph by four-vertex intersections. For every face, including the empty face, check connectivity on its incident facets. For each of the 13 vertex links, enumerate the maximal cliques of its one-skeleton and verify that each is a link face. Report exact failure counts, confirm 013 is a minimal nonface, and give BFS layer sizes from 0127a with the layer of 3459c as the distance certificate."
  }
}
