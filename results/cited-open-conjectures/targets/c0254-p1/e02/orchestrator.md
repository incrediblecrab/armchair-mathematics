{
  "action": "deepen",
  "reason": "A cubic graph with a central vertex and three bridge-attached lobes is a sharp test: the center can share its color with at most one lobe root. This can prevent three small local imbalances from canceling.",
  "hypothesis": {
    "idea": "Search for a connected lobe with one degree-two root and all other vertices cubic. An especially useful lobe would force D=-1 whenever its root is black and force the root to have a black neighbor. Three copies attached to a black center would then all have white roots and contribute +1 each, forcing D=4.",
    "why": "The search need not find that rigid pattern. For lobe i with its root black, let S_i contain every attainable D and F_i contain those attainable with neither root neighbor black. With a black center, the exact imbalance set is the union of 1-S_1-S_2-S_3 and all three sets 1+F_i-S_j-S_k, using setwise arithmetic. Color reversal covers a white center.",
    "compute": "Enumerate one-root lobes through 13 vertices, then grow them by attaching a lobe to one port of a connected two-port block and taking its other port as the new root. Keep full (S,F) signatures without truncating D; retain one reconstructible representative per signature. Test triples of distinct or repeated signatures. For any triple whose exact set misses {-2,0,2}, emit its edge list and independently recompute the full imbalance set on the assembled graph."
  }
}
