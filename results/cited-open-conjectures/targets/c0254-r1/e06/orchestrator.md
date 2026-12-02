{
  "action": "deepen",
  "reason": "A proper 3-edge-coloring rules out an entire class of rooted arms at every order. This narrows the order-19 search to kernels with a structural reason to behave differently, while retaining the triangle-port cases.",
  "hypothesis": {
    "idea": "An order-19 arm whose suppressed cubic kernel is not 3-edge-colorable may contain neither L nor R. Test whether such an arm, combined with two known arms or copies of itself, forces hub imbalance at least four.",
    "why": "Suppress the port to an edge e. In a proper 3-edge-coloring, the two edge colors other than that of e form even cycles. Alternate vertex colors on those cycles for weight zero, then reverse all colors if needed so the ends of e are not both white. Reinsert a white port with a black parent. The port has at most one white neighbor, and each endpoint still has two opposite-colored cycle neighbors. This certifies opposite-port weight −1, hence L, even when suppression creates a parallel edge.",
    "compute": "Enumerate connected order-18 cubic kernels with a distinguished edge e whose subdivision is simple, including kernels with a double edge. Discard 3-edge-colorable kernels by the argument above. For each remaining edge orbit, test O(−1) first; if absent, test O(+1) and S(−1) for R. Compute full profiles only for arms missing both guarantees. Test triples from those profiles and the realized L and R profiles, allowing repetition: a black hub fails exactly when no sum is −3, −1 or 1 using at most one S. For any hit, retain the assembled edge list and independently certify unsatisfiability of the neighborhood-triple constraints with n/2−1 ≤ |B| ≤ n/2+1."
  }
}
