{
  "action": "swarm",
  "reason": "At epoch 1, several construction strategies can share one exact test. Using it from the outset avoids missing an odd direction that occurs only at a single projective normal.",
  "hypothesis": {
    "idea": "Search independently for subsets of small integer grids by XOR-SAT, unions of tetrahedral rotation orbits, and subsets of tetrahedral or octahedral lattice shells. Favor repeated parallel differences without imposing central symmetry.",
    "why": "For an even-sized set, a difference direction represented by just one point pair gives an odd projection at a generic normal perpendicular to it. Repeated differences can prevent this. Central symmetry, however, cannot work: a normal perpendicular to a point's displacement from the center gives a central projection value, and all other values pair off.",
    "compute": "For each finite candidate pool A, form the distinct projective lines u·(p−q)=0 for p≠q in A. Test one normal off all lines, one on each line away from intersections, and every intersection. These cases exhaust all projection equality partitions. For the grid search, assign a selection bit to each point; at each normal require the XOR of the occupied projection-class bits to be zero, with each occupancy bit the OR of its class's selection bits. Exclude the empty set. For any hit, output the coordinates and independently recompute the exact distinct-value counts on the selected set's own arrangement."
  }
}
