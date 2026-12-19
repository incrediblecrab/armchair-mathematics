{
  "action": "deepen",
  "reason": "Two nonadjacent hubs need not be searched from scratch. Each hub has a neighbor cycle on the boundary, so its wheel separates the disk into smaller disks attached along rim edges. This gives an exhaustive test for two nonadjacent hubs and, if the tables stabilize, for any number of pairwise nonadjacent hubs.",
  "hypothesis": {
    "idea": "Every marked right disk whose interior core vertices are pairwise nonadjacent admits at least one of the fixed left shore’s 32 seam words.",
    "why": "Root the disk at a boundary edge. If the third vertex of its incident triangle is on the boundary, removing the triangle splits off two edge-rooted pieces, allowing trivial edges. Otherwise the third vertex is a hub: remove its entire wheel and recurse on the pockets along the other rim edges. These cases exhaust the family and preserve independent face markings.",
    "compute": "First cap the recursion at two hubs. Keep one table per realizable disk, keyed by seam word, endpoint colors and open-neighbor masks in a common palette. Union masks before testing a forgotten vertex at its final degree threshold. Enforce the fixed boundary order and forbidden shared chords. If a root table rejects all 32 words, reconstruct the embedding and marking and verify unrestricted UNSAT on the joined graph with a checkable proof. Otherwise remove the hub cap and test whether the inclusion-minimal tables close under both rules."
  }
}
