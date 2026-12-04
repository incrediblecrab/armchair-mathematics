{
  "action": "deepen",
  "reason": "Order 40 is the next tight case, and the forbidden-pair search reduces to just 128 tight residuals on 32 vertices. A forbidden pair alone is not a counterexample, but three vertices meeting every maximum set at most once give an exact fractional certificate.",
  "hypothesis": {
    "idea": "Two disjoint cubic closed neighborhoods added to a tight 32-vertex residual produce a planar triangle-free graph with α=15 whose maximum independent sets cannot be balanced.",
    "why": "Deleting a nonadjacent pair absent from every maximum set of a tight order-40 graph, together with its neighbors, must leave 32 vertices with α=12. Each claw’s attachment sites must hit every maximum set of the residual: otherwise a missed 12-set extends by all three leaves and the opposite center to a 16-set.",
    "compute": "Screen all 84 connected and 44 disconnected residuals for cofacial hitting sets of at most six spare-degree sites. In a disconnected residual, every inclusion-minimal hitting set lies in one component. Enumerate legal two-claw completions and retain those with α=15. First seek a triple T meeting each 15-set at most once: w=2+1_T then gives 8 max_I w(I) ≤ 248 < 249 = 3w(V). For other survivors, test exact 3/8 marginal feasibility on the 15-sets and verify any separating weights against all independent sets."
  }
}
