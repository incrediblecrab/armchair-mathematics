{
  "action": "deepen",
  "reason": "The pairwise gluing results leave one specific gap: a disk may support a coloring on either port separately but not on both at once. A ring of disks tests whether those joint constraints can force a contradiction when the last seam closes.",
  "hypothesis": {
    "idea": "Use a disk as a sector: choose two equal-length induced rim paths meeting only at a hub endpoint. Glue three or more sectors cyclically, matching paths by distance from the hub. The unused rim arcs form the outer boundary, so no hole needs filling.",
    "why": "Start with an odd number of copies of one sector. If its two ports force alternation between incompatible states, every open chain can be colorable while an odd ring is not. Mixed sectors can test the same mechanism if repetition alone fails.",
    "compute": "Start with three-vertex ports on the existing minimum-degree-three disks. Fix the hub color to 0 and tabulate joint port color words and full seen-color sets from colorings satisfying every off-port vertex. Compose tables using one consistent color labeling: seam words must agree, each nonhub seam vertex must see at least three colors in the union, and the hub must see three across the whole ring. Test powers of each sector table for odd lengths, then short mixed products. For any rejected ring, output the sector edge lists and identifications, verify the plane embedding, and independently certify unsatisfiability of the original neighborhood constraints without imposing properness."
  }
}
