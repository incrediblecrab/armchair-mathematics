{
  "action": "swarm",
  "reason": "The smallest possible failure is a P5-free graph on which two cops lose. First check whether that case is already settled, then target the smallest unresolved k with both structural and computational searches.",
  "hypothesis": {
    "idea": "Start from a graph with a certified robber evasion strategy and add edges to destroy its induced paths. The Petersen graph is a seed for k=5; the Robertson graph is a seed for k=6.",
    "why": "For a fixed k, a candidate need only pass two exact tests: it has no induced P_k, and k−3 cops lose. Edge additions can shorten induced paths but can also create new ones or let the cops win, so neither test can be inferred from the seed.",
    "compute": "In parallel, check published bounds and their hypotheses, enumerate small connected P_k-free graphs for the first unresolved k, and search edge edits of the seeds. For each hit, output the adjacency list, an exhaustive induced-path extension count of zero at k vertices, and a robber safety set of cop-turn states. Verify that every initial cop placement admits a robber start in the set and that every legal cop move from the set avoids capture and admits a legal robber reply back into the set."
  }
}
