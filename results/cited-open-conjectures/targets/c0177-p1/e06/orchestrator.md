{
  "action": "deepen",
  "reason": "The four-edge search found that no tested join needed D on a port. Test a different source of conflict: overlapping regions that each require D, but cannot all be hit by one 3-packing. This targets where D must go, not just how many high vertices are available.",
  "hypothesis": {
    "idea": "Search for a connected subcubic host containing incompatible D-requiring regions. One explicit seed is an odd cycle with a vertex-disjoint triangle attached by a single edge to each cycle vertex. Use short odd cycles first, and let different copies share triangles or cycle paths while respecting the degree bound.",
    "why": "Without D in the seed, the odd cycle needs a C vertex. Every vertex of its attached triangle is within distance two of that C, so the triangle has only A and B available: impossible. Thus every copy must meet D. Overlap alone is not enough; the exact test is whether a single 3-packing hits every copy.",
    "compute": "Enumerate nonisomorphic subcubic overlaps, prioritizing those with few feasible 3-packing transversals. For each host, impose one D-hitting clause per seed and forbid D pairs at host distance at most three. For each surviving D, test A,B,C on its complement using distances in the original host. If that fails, extract a vertex subset already uncolourable with A,B,C and add its D-hitting clause; if it succeeds, discard the host. A counterexample certificate consists of a non-Petersen edge list, the verified A,B,C-uncolourable subsets, and an exact proof that no 3-packing hits them all."
  }
}
