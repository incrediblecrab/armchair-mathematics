[
  {
    "idea": "Reverse the last cut compression that produces an even path. A cyclic cap need not be cheaper than the path it replaces: it only needs to cost less than the even path’s deficit, 3/2−√2.",
    "why": "Let A be a cyclic cap rooted at x, with h=ecc_A(x). Attach a path of length h+1 at x to form G. Its tip and a deepest cap vertex are 2h+1 apart, while x has eccentricity h+1, so rad(G)=h+1 exactly. Extending the handle by any even number leaves R−rad unchanged. No off-geodesic degree assumption is needed.",
    "compute": "Enumerate all rooted connected cyclic caps through order 8. In a second batch, take cyclic cores through order 7, replace one edge by a path of length 2 through 8, and try every root, including subdivision vertices. For each G compute Δ=R(G)−R(P_{2h+2}) from its edge-degree counts.",
    "progress_signal": "Δ<3/2−√2 certifies a nonpath counterexample; Δ≥0 alone does not exclude one. Report the minimizing rooted cap and exact Δ, which also settles every even extension of its handle."
  },
  {
    "idea": "Look for a radius jump at fixed R under a Whitney flip across a two-vertex separator.",
    "why": "Take two disjoint pieces, each with nonadjacent terminals of equal degree within that piece. Identify their terminal pairs straight or crossed. Both glued vertices have the same total degree in either orientation, so every edge retains its weight. But a vertex far from the first terminal and near the second can acquire a different farthest witness after the flip.",
    "compute": "Generate marked pieces from connected cyclic graphs on 4–7 vertices, optionally subdividing one edge with 2, 5, or 8 new vertices. Keep pieces whose multiset of ordered distances to the terminals changes under coordinate swap. Stratify by terminal degree and distance; batches of 256 pieces give at most 32,896 unordered pairs each. Compute one edge-degree histogram and both all-vertex BFS radii per pair.",
    "progress_signal": "A decisive flip has r_low≤R<r_high. Save the two marked pieces, the higher-radius gluing, its eccentricity vector, and the common radical sum. A radius change without a crossing demonstrates the mechanism, not a counterexample."
  },
  {
    "idea": "Lower R at fixed radius by cloning high-degree shortcut vertices with overlapping contact sets on a cycle.",
    "why": "Independent false twins preserve distances between distinct vertex classes; distances inside a cloned class are 2. Thus cloning preserves any quotient radius at least 2. The weight decrease is real: for one hub contacting 16 pairwise nonadjacent cycle vertices, adding its first twin changes R by 16(1/√2−√(2/3))+4(1−1/√3)<0. Overlapping hubs let both multiplicities vary without introducing further shortcuts.",
    "compute": "Use cycles of lengths 32, 48, 64, 96, 128. Give two nonadjacent hubs contact sets {0,2,…,2k−2} and {t,t+2,…,t+2l−2} modulo the length, with k,l in {4,8,16,32}, each at most half the length. Try every offset t. BFS the unexpanded quotient once. Give each hub multiplicity in {1,2,3,4,6,8,12,16}; all other multiplicities are 1. With D_i=Σ_{j~i}m_j, compute R=Σ_{ij∈E}m_i m_j/√(D_iD_j) over quotient edges.",
    "progress_signal": "Minimize R−rad, not the drop in R from cloning. A negative margin is certified by the cycle length, contact sets, multiplicities, quotient eccentricities, and a rational upper bound on the radical sum strictly below the integer radius."
  }
]
