{
  "action": "extremes",
  "reason": "At k=3, red-cycle avoidance is independent of vertex order. Adding red edges until the red graph is maximal triangle-free can only destroy blue paths. This gives a lossless search over graphs and orders, unlike the restricted order search at (3,33).",
  "hypothesis": {
    "idea": "A maximal triangle-free graph may admit an order avoiding the blue alternating path at the conjectured threshold. Test (ℓ,N)=(7,15),(8,18),(9,20) in increasing order.",
    "why": "Before searching orders, discard any red graph with independence number at least ℓ. The peeling bound also requires at least binom(N−ℓ+2,2) red edges. Both filters hold for every order.",
    "compute": "Generate nonisomorphic maximal triangle-free graphs passing the filters. For each, build orders left to right, pruning as soon as the prefix contains a blue AP_ℓ. Identify equivalent choices only under automorphisms fixing the prefix; do not identify an order with its reversal. For a hit, output the ordered red edge list and independently count red triangles and blue AP_ℓ copies over all relevant subsets; both counts must be zero."
  }
}
