[
  {
    "idea": "Look for a critical edge joining vertices of degrees 4 and 5 in a 4-connected plane triangulation T. Delete that edge and make the merged quadrilateral the outer face.",
    "why": "Only two neighborhood requirements change. The degree-4 endpoint now needs its three remaining neighbors rainbow; the degree-5 endpoint needs three colors among four. Each endpoint might survive deletion in some coloring of T, but never both in the same coloring.",
    "compute": "Stream up to 100 nonisomorphic 4-connected triangulations per order 14 through 18 with plantri. For each eligible edge uv, let A_u and A_v mean that the respective remaining neighborhoods see at least three colors. Colorability of T−uv is exactly colorability of T with A_u and A_v: restoring uv cannot spoil a valid coloring. Reuse each SAT witness to clear every edge it survives, then solve the remaining edges individually.",
    "progress_signal": "If endpoint-survival patterns 10 and 01 occur but 11 does not, the conflict is genuinely joint. For any missing 11, publish the rotation system of T−uv, verify simplicity and triangular bounded faces, and check an LRAT proof for its unrestricted one-hot neighborhood CNF."
  },
  {
    "idea": "Make one square of a cuboctahedron the outer face and fill its other five squares with patches that impose competing demands on their four corner colors.",
    "why": "A bare square wheel requires at least three rim colors. A wheel with all four triangular faces stellated forbids four rim colors: the degree-3 witnesses force its hub to differ from every rim vertex. The squares meet at vertices in multiple cycles, so a choice of which opposite corners repeat can affect several patches without passing through a common hub.",
    "compute": "Use four choices per square: bare wheel, fully stellated wheel, or either diagonal with both resulting triangles stellated. Test all 4^5 = 1024 fillings by whole-graph SAT. Project solutions onto the 15 equality patterns of the four outer vertices, allowing adjacent vertices to agree and using final neighborhoods at every shared vertex.",
    "progress_signal": "Record the minimum number of extendible outer patterns and a filling attaining it. A positive minimum excludes the entire family; zero identifies a specific five-choice tuple to certify by checking its embedding and an unpinned UNSAT proof."
  },
  {
    "idea": "Search for a parity obstruction among binary neighborhood cuts after opening a triangulated sphere along a Y-shaped tree of primal edges.",
    "why": "At minimum degree three, a four-coloring is equivalent to two vertex bit vectors x and y such that x, y, and x XOR y are each nonconstant on every open neighborhood. Thus if every admissible binary cut satisfies the same odd linear parity equation, no four-coloring exists. A branched slit creates three tight boundary neighborhoods at one junction rather than the two sides of a corridor.",
    "compute": "Subdivide each octahedron edge once and join the three midpoints in each face. At a degree-6 midpoint start three arms on alternating incident edges; give each arm length 1 or 2, using vertex-disjoint continuations and nonconsecutive edges at each bend. Cut along the tree, copying edges and splitting vertices by incident sectors. Keep simple disks of minimum degree three. On these at-most-23-vertex graphs, fix one root bit to zero, enumerate admissible cuts up to graph symmetry of the slit construction, and compute their affine span over F2 without quotienting the vectors by vertex permutations.",
    "progress_signal": "If the span misses zero, extract a linear equation L(z)=1 and independently verify that no admissible cut has L(z)=0. This rules out the required XOR triple. If the span contains zero, the parity test is inconclusive; use unrestricted whole-graph SAT, not cut density, for the verdict."
  }
]
