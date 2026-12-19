{
  "action": "swarm",
  "reason": "There are no prior candidates. Use an exhaustive small-graph search for a baseline and a planted-colouring search to target graphs that are colourable but resist four colours.",
  "hypothesis": {
    "idea": "Search for a cubic graph with a planted 2-homogeneous five-colouring in which every pair of colours occurs at distance one or two.",
    "why": "The distance condition is necessary for a five-colour witness to be minimal: if two colours never occur at distance one or two, merging them preserves properness and both neighbour colours at every vertex. It rules out direct merges, not unrelated four-colourings.",
    "compute": "In parallel, enumerate small connected simple cubic graphs, generate planted five-colour graphs satisfying the distance condition, and test gadget constructions using K4 minus an edge, whose two degree-two ports are forced to have equal colours. Test four-colourability exactly: require unequal colours on edges and, for each neighbour triple, at least one equal pair but not all three equal. For any four-colour UNSAT result, retain the graph only with an explicit valid higher-colour assignment and a checked UNSAT certificate; in the exhaustive search, do not cap the higher-colour test at five."
  }
}
