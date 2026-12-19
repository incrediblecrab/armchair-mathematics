{
  "action": "team",
  "reason": "Search the proved k=2 claim separately from the proposed k≥3 analogue. A counterexample at k≥3 would settle that analogue negatively, not contradict the k=2 theorem.",
  "hypothesis": {
    "idea": "Test three regimes in parallel: small order at k=2 and 3 by exact search; small slack n−k via the bipartite graph of missing arcs; and constructions that join asymmetric pieces across cuts of size k−1.",
    "why": "An arc is automatically essential if its tail has outdegree k or its head has indegree k. The construction challenge is to certify all remaining arcs without giving any vertex both degrees k. Tight cuts can certify those arcs.",
    "compute": "Use ordered partitions (X,S,Y) of V with X,Y nonempty and |S|≤k−1. Require every such partition to have an arc X→Y, every arc to be the unique X→Y arc for at least one partition, and every vertex to have indegree or outdegree greater than k. These are exact conditions for a counterexample. For each hit, return the adjacency list, degree pairs, and a witnessing partition for each arc; independently check strong connectivity after every allowed vertex deletion."
  }
}
