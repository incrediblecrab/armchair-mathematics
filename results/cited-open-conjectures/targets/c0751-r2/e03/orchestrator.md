{
  "action": "extremes",
  "reason": "Four is the smallest possible projection count for a counterexample. If a normal gives exactly two occupied planes, choose a transverse functional that separates the points within each plane. Adding a multiple of the original normal slides one plane’s projected values past the other’s. At first contact only the two extreme values coincide, giving m=|S|−1, which is odd when |S| is even.",
  "hypothesis": {
    "idea": "Search for a counterexample attaining that lower bound in three independent directions: S ⊂ X×Y×Z with four levels on each axis. Do not prescribe its planar projections.",
    "why": "Each coordinate-plane image has only 16 possible sites, so all 65,536 masks can be tested before searching spatial supports. Every normal in that coordinate plane pulls back to a spatial normal with the same count; any mask with an odd count or a count below four is therefore impossible.",
    "compute": "Start with X=Y=Z={0,1,2,3}, then test inequivalent four-element coordinate alphabets from {0,…,6}, allowing different spacings on each axis. For each planar grid, filter masks by the generic count and every secant-normal count. For each surviving triple of masks, search only grid points allowed by all three and require every chosen projection site to be hit. Enforce even cardinality, even occupied-line counts for every secant direction, and even distinct-dot-product counts at every cross-product normal, using exact integers. Return a surviving support and its certificate, or state exactly which alphabet triples are excluded."
  }
}
