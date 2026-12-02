{
  "action": "deepen",
  "reason": "The L-only decoration search left the imbalance equal to the core imbalance. An R cap changes it by two with a sign tied to the endpoint that accepts the midpoint. This gives a new way to lose both target magnitudes, and it can be tested exactly without enumerating cap colorings.",
  "hypothesis": {
    "idea": "Some mixture of raw edges, L-capped midpoints, and R-capped midpoints on the Petersen graph or the tight 22-vertex hub excludes D = −2, 0, 2.",
    "why": "Write black as +1. On a subdivided bichromatic edge, the midpoint matches exactly one endpoint and uses its one same-color slot. If that endpoint has sign s, the midpoint and cap together contribute 0 for L but 2s for R. On a subdivided monochromatic edge whose endpoints have sign s, the midpoint is forced to −s; the contribution is 0 for L and either 0 or −2s for R. These are exact alternatives because the concrete caps have exactly the logged L and R profiles.",
    "compute": "Search the 3^15 Petersen edge labelings first, then the 22-vertex hub, using symmetry and witness coverage. For each core coloring, reserve both endpoints of every raw monochromatic edge, rejecting overlaps. Assign each subdivided bichromatic edge a distinct unreserved endpoint, then add the permitted contributions to the core weight. Discard a labeling only on a witness for −2, 0, or 2. For any survivor, expand L as the subdivided K3,3 cap and R as two L caps joined to a new root. Save the edge list, check simplicity and degree three, and independently produce a checkable UNSAT certificate for the neighbor-triple constraints with n/2−1 ≤ |B| ≤ n/2+1."
  }
}
