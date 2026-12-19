{
  "action": "deepen",
  "reason": "A pentagon has only ten proper colourings up to palette relabelling with at most four colours, but it has an additional all-distinct pattern with five. A five-terminal cap can target that distinction without requiring the rest of the graph to have a pentagon factor.",
  "hypothesis": {
    "idea": "Find a connected fragment with five degree-two terminals that, when joined by five spokes to a pentagon, permits the all-distinct pentagon colouring but excludes all ten four-palette patterns.",
    "why": "The ten cases are explicit: with four colours, choose the nonadjacent pair that repeats; with three, choose the sole vertex whose colour occurs once. Each choice gives five patterns. In every case some vertex has equally coloured cycle neighbours, whereas in the all-distinct pattern every spoke must repeat one of its endpoint's two cycle-neighbour colours.",
    "compute": "Generate caps by deleting an induced three-vertex path or an induced pentagon from cubic parents, retaining connected caps with five distinct terminals. Test all 12 cyclic terminal orders up to pentagon symmetry. First fix pentagon colours 0,1,2,3,4 and solve the full five-colour extension problem. For survivors, test the ten canonical patterns with four colours available throughout the cap; discard on the first extension. For a hit, publish the adjacency list, a directly checked five-colouring, and a checkable UNSAT certificate for the unpinned four-colour instance."
  }
}
