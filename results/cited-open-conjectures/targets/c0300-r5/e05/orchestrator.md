{
  "action": "deepen",
  "reason": "Every tested pair of four-port patches admits an 8/3-coloring, but those witnesses need not agree around a cycle. An odd number of repeated interfaces tests this gap while preserving enough symmetry for an exact weighted search.",
  "hypothesis": {
    "idea": "A planar cyclic assembly of four-port patches may force a vertex marginal below 3/8 even though each neighboring pair is compatible.",
    "why": "On an open chain, the last patch has no constraint back to the first. Closing the chain imposes that constraint on the same sampled independent set, not just on its marginal probabilities.",
    "compute": "Split each existing four-port patch into two consecutive boundary pairs and match each right pair to the next left pair. Test A^k and (AB)^k for k=3,5,7, prioritizing patch pairs that needed new joint witnesses. Keep only simple triangle-free subcubic planar graphs. Minimize α_w over nonnegative weights with w(V)=1; averaging over motif rotations makes orbit-constant weights sufficient. Compute α_w exactly by a terminal-mask transfer that enforces the last-to-first match. For any optimum below 3/8, retain the edge list, scale to integer weights, and independently verify 8α_w<3w(V). Failure to close an eight-row witness alone is not a counterexample."
  }
}
