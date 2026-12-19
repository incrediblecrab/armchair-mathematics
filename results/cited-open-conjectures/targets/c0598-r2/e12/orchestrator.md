{
  "action": "deepen",
  "reason": "The order-14 catalog gives a symmetry-free route through the entire Δ(H)≤5 branch at order 23. Every connected 15-vertex residual has a vertex whose deletion leaves it connected; the parent need not resist two cops.",
  "hypothesis": {
    "idea": "No connected 15-vertex P₆-free residual of maximum degree at most five supports seven entrances that defeat three cops.",
    "why": "Adding one vertex to a P₆-free parent creates a P₆ only if the other five vertices induce P₅, P₁+P₄, or P₂+P₃. This gives an exact, inexpensive filter before any game solve.",
    "compute": "Use the full connected P₆-free order-14 catalog with maximum degree at most five, regenerating it if earlier filters omitted parents. Add a vertex with each nonempty neighborhood of size at most five that respects degree caps. Reject a neighborhood if it meets an induced P₅ in exactly one endpoint, or either listed path pair in exactly one endpoint of each component, counting a singleton as its own endpoint. Deduplicate and retain exactly the two-cop-resistant children. Test individual entrance footprints with g fixed before assembling seven, allowing repeated footprints and all compatible entrance edges. For any survivor, output adjacency, an exhaustive induced-P₆ check, and an unrestricted three-cop evasion certificate covering every opening."
  }
}
