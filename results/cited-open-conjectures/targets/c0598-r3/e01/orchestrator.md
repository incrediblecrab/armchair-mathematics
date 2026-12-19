{
  "action": "swarm",
  "reason": "The smallest possible failure is a P5-free graph on which two cops lose. That case is cheap to verify exactly, but checking known results first avoids spending the search on a settled case.",
  "hypothesis": {
    "idea": "Search from both directions: generate connected P5-free graphs with domination number at least three, and modify known three-cop graphs such as the Petersen graph to destroy induced P5s while retaining robber evasion.",
    "why": "Domination number at least three is necessary: cops placed on a dominating pair capture on their first move. Starting from a three-cop graph tests the opposite constraint without assuming that adding edges preserves its cop number.",
    "compute": "In parallel, check the literature for resolved k, run the two targeted searches, and screen finite graph catalogues with known cop numbers. For each catalogue graph compute its longest induced path order L and test k=max(5,L+1), the strongest admissible k for that graph. For any hit, retain the edge list, an exhaustive induced-path exclusion, and a game-state certificate showing that for every initial placement of k−3 cops the robber has a start from which every cop move admits a safe reply inside the certified region."
  }
}
