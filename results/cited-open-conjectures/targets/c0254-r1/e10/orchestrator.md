{
  "action": "deepen",
  "reason": "Search order-21 arms. The order-19 census already settles the port-triangle case by lifting a coloring, so only edges of non-3-edge-colorable simple cubic kernels of order 20 need enumeration.",
  "hypothesis": {
    "idea": "An edge subdivision in one of the remaining kernels may yield an arm with neither L nor R. Such an arm is necessary, but not sufficient, for a failing three-arm hub.",
    "why": "Fix a black parent. It suffices to realize weight −1: a white port gives L, and a black port gives R by reversal. Contract a port triangle with distinct outside neighbors. If the contracted port is black, both neighbors are white; expand it to a white port and two black vertices. If it is white with two black neighbors, use a black port and two white vertices. Otherwise its neighbors have opposite colors: use a white port and give each attachment vertex the color opposite its outside neighbor. Each lift preserves weight and validity. For coincident outside neighbors, remove the pendant diamond and use the order-17 census; restore the diamond with its two nonadjacent tips black and its other vertices white, adding zero weight.",
    "compute": "Subdivide one edge per automorphism orbit of each remaining kernel and test both port colors at weight −1. For arms failing both tests, compute full O/S weight sets. Test triples from these profiles and the realizable exact L and R caps: failure means no sum in {−3,−1,1} using at most one S. For any survivor, save the edge list, check simplicity and cubicity, and independently certify UNSAT by forbidding monochromatic neighbor–vertex–neighbor triples with n/2−1 ≤ |B| ≤ n/2+1."
  }
}
