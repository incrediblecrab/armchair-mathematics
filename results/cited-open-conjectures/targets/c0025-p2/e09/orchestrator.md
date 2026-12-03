{
  "action": "deepen",
  "reason": "The published classification of multiplicity-free sporadic permutation characters gives an exact search that needs neither TomLib nor subgroup class fusions. It covers every rank-three sporadic action and some higher-rank actions.",
  "hypothesis": {
    "idea": "An untested sporadic simple group has a multiplicity-free maximal coset action with derangement proportion below 89/325. Start with McL on 275 points, Suz on 1782, Co₂ on 2300, and Ru on 4060, then scan the remaining classified actions.",
    "why": "The classification identifies the irreducible constituents of the actual coset character π. Their sum on a class is its fixed-point count, so even classes whose orders occur in the stabilizer are decided exactly.",
    "compute": "Match each constituent list to the ordinary table of the simple group, not its automorphism group. Check π(1)=[G:H] and that all class values are nonnegative integers. Sum the sizes of exactly the classes where π vanishes to obtain D, then compare 325D with 89|G|. For a strict violation, report G, H, the constituents, and the zero classes with their sizes; otherwise report the exact minimum over the actions actually checked."
  }
}
