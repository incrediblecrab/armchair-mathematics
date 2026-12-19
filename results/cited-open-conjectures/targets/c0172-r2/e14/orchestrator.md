{
  "action": "deepen",
  "reason": "Three interior hubs are the first count for which some adjacency patterns remain untested. The eight-vertex right boundary already realizes singleton intersections, and at that length each left seam word has only 64 possible assignments to three hubs. This makes an unrestricted test practical.",
  "hypothesis": {
    "idea": "A right disk with exactly three interior hubs and boundary 012345670 may admit a marking that excludes all 32 left seam words. Test all remaining hub patterns: one edge plus an isolated hub, a three-vertex path, and a triangle.",
    "why": "The closure for independent hubs and the closure for a single adjacent pair do not settle these cases. In particular, the middle hub of a path must satisfy one neighborhood requirement involving both other hubs; testing the two edges separately loses that constraint.",
    "compute": "Enumerate all such disks by deleting a degree-eight vertex from each 12-vertex plane triangulation, testing every seam rotation and orientation and rejecting shared chords. For each of the 32 left words and each of the 64 hub assignments, record its rainbow faces and the hubs deficient in the core. That assignment covers exactly the markings contained in its rainbow faces and incident to every deficient hub; the left guards already satisfy the seam. Take the union over assignments and words and compare it with all 4096 markings of the 12 bounded faces. For any uncovered marking, output the joined face list and independently verify unrestricted UNSAT on the final open neighborhoods with a checkable proof. Full coverage rules out this family only."
  }
}
