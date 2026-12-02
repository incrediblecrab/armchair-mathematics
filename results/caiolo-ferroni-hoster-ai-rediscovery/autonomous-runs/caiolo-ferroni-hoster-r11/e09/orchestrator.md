{
  "action": "deepen",
  "reason": "The cographic search tested modifications of one graph. At rank 7 the entire cographic class has a finite search bound, so a negative result can exclude a class rather than just another sample.",
  "hypothesis": {
    "idea": "Test whether a rank-7 cographic matroid has a dual Chow polynomial with nonreal zeros. Vary the whole graph, including its separators, rather than adding chords to a fixed core.",
    "why": "Join graph components at a vertex, contract bridges, and suppress degree-two vertices. These operations preserve the cographic lattice of flats: the latter two remove matroid loops and redundant parallel elements. The resulting connected multigraph has m−n+1=7 and minimum degree at least 3, so n≤12 and m≤18. Retain graph loops: they are matroid coloops.",
    "compute": "Enumerate connected multigraphs up to isomorphism with 1≤n≤12, m=n+6, and minimum degree at least 3, allowing loops and parallel edges. For each bridgeless graph G, enumerate its bridgeless edge subsets B, including the empty set. Their complements are exactly the cographic flats, and the upper interval at E\\B is the flat lattice of M*(B). Thus compute H_G=B_7−Σ_{B⊊E, bridgeless} K_{7−ν(B)}H_B using the logged kernels, where ν(B)=|B|−n+c(B) counts cycle rank including isolated vertices. Cache smaller graphs. Test the cubic Γ exactly; a negative discriminant flags a candidate. For any failure, publish the edge list and independently recompute H* by Möbius convolution. Claim an exclusion only after exhaustive enumeration and exact root counts, including degree drops."
  }
}
