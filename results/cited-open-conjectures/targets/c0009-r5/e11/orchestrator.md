{
  "action": "deepen",
  "reason": "At (9,4), the K28 seed misses by just two red path supports. There are exactly two candidate repairs if the three outer cliques stay red and only two edges turn blue. Both can be tested without a flip budget.",
  "hypothesis": {
    "idea": "Start from W with red twins 7a,7b and with 4–25 blue. Turn 7a–8 blue together with either 8–12 or 9–11. One pair may admit a cycle-free repair without restoring a red path.",
    "why": "Each pair hits both orientations on both offending supports. Every blue cycle now contains a newly blue edge. Further blue-to-red flips can only destroy cycles, and any red path they create is permanent within this search.",
    "compute": "For each pair, enumerate the initial blue monotone 4-cycles. Branch on a surviving cycle by turning one of its nonfixed edges red; prune immediately on a red alternating 9-path in either orientation. If both searches fail, keep the same two blue edges and all other edges red inside the nine-block {7a,7b,8,…,14}, keep the three outer cliques red, and free all interblock edges in SAT. Independently certify any witness by publishing its blue adjacency rows and counting both red orientations on all 6,906,900 nine-subsets and blue cycles on all 20,475 four-subsets; all three counts must be zero."
  }
}
