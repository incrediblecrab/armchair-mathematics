{
  "action": "deepen",
  "reason": "The 13-gon is the first unresolved case. Its rotation orbits all have length 13, so each orbit-pair test needs only 13 relative shifts. This makes an unrestricted upper certificate practical to pursue.",
  "hypothesis": {
    "idea": "The 4,522 rotation orbits of the 13-gon admit a partition into tight singletons and pairs, proving the maximum is 16,796.",
    "why": "An orbit A with e(A) ears per triangulation contributes exactly e(A) members to a fixed ear star. If every block has clique number equal to its star contribution, summing the block bounds covers every intersecting family, without assuming rotation invariance.",
    "compute": "Compute each singleton clique number and mark the non-tight orbits. For a pair A,B incident to a mark, set q=e(A)+e(B). Reject it if either singleton clique number exceeds q. Otherwise any (q+1)-clique must use A, so rotate one selected A-mask to its canonical representative and search its neighbors for a q-clique using exact chord-mask intersections. Keep tight pairs as edges weighted by their number of marked endpoints; seek a matching of total weight equal to the number of marks. Publish the matched orbit indices and independently recheck every final block and the sum 16,796. An uncovered mark is not a counterexample; a disproof requires 16,797 explicit pairwise-intersecting masks."
  }
}
