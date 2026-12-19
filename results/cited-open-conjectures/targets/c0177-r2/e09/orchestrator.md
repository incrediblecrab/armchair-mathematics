{
  "action": "synth",
  "reason": "The sharp cap leaves 20 of 108 Petersen-core colourings. Test whether placing two such caps in series eliminates all survivors. The earlier ring search joined blocks by one edge at a time; a two-edge join couples the port choices.",
  "hypothesis": {
    "idea": "A chain of four-port caps, with two ports facing each way, may be incompatible with the fixed Petersen core even though each cap alone is compatible.",
    "why": "The 20-survivor count does not say which pairs of boundary profiles coexist in one colouring. Different orientations of the sharp cap can impose different constraints on those pairs.",
    "compute": "Start with the explicit order-14 sharp cap. Try every ordered split of its ports into two pairs, both seam matchings, and every final matching to the core. Summarize each partial chain by its truncated port-distance matrix and its jointly attainable nearest-colour profiles at all four ports. At each join check single-crossing conflicts and the length-three double crossing: adjacent ports on one side shortcut two B ports on the other. Update distances in the joined graph. Close under appending oriented caps, deduplicating identical summaries; if closure stabilizes without a failure, add the other minimum-survivor caps. For zero survivors, reconstruct the graph and independently certify an odd residual cycle for every eligible B and every maximal eligible A disjoint from it, using intact-graph distances."
  }
}
