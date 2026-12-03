{
  "action": "extremes",
  "reason": "Start at k = 5, where a counterexample needs only to defeat two cops. There is a useful exact filter: every vertex pair must have a common neighbor in the complement, since otherwise the pair dominates G and two cops win immediately.",
  "hypothesis": {
    "idea": "Search for a connected P5-free graph G with a permanent two-cop evasion strategy, in increasing order of vertex count.",
    "why": "In the complement H, the two structural constraints become: H has no induced house (the complement of P5), and every pair has a common neighbor. These filters narrow the search without excluding any k = 5 counterexample.",
    "compute": "Search complements satisfying both filters, retaining only connected G. For each unordered cop pair p, allowing coincident cops, initialize S[p] to the robber vertices outside both cops' closed neighborhoods in G. Repeatedly delete r from S[p] if some legal cop move p → q leaves N_G[r] disjoint from S[q]. At the fixed point, nonempty S[p] for every p certifies indefinite evasion. For a hit, return the edge list, the invariant sets, and an exhaustive five-vertex subset count showing zero induced P5s. For a miss, distinguish exhausted orders from sampled ones."
  }
}
