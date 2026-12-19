{
  "action": "deepen",
  "reason": "The Petersen obstruction already occurs across a five-edge cut: two pentagons joined by the matching i ↦ 2i mod 5. This gives a failing control that the three- and four-edge join searches lacked. Replacing either side by a more general piece also goes beyond graphs built entirely from matched pentagons.",
  "hypothesis": {
    "idea": "Two connected five-port pieces, at least one not a pentagon, may have incompatible boundary colourings under some matching of their ports.",
    "why": "Five ports can retain a constraint that disappears when tested on fewer ports. The join test is still exact and local: because the joining edges form a matching, a path of length at most three crossing two joins must consist of a join, one internal edge, and another join.",
    "compute": "Start with the bare pentagon and pieces obtained by deleting an induced pentagon from small cubic graphs, retaining connected remainders with five distinct ports. For each piece enumerate jointly realizable port colours and port distances to C,D clipped at 2,3. Test the bare cap first, then pairs of pieces under all 120 matchings modulo symmetry. Across each join require different port colours and C,D clearance sums at least 2,3 respectively. On each side reject two D ports whose partners are adjacent. First recover failure for the Petersen matching and success for the prism matching. For any non-Petersen failure, expand the edge list, verify simplicity, connectivity and degrees, and produce an independently checkable UNSAT proof from the full graph distances."
  }
}
