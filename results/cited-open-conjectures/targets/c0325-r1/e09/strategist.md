[
  {
    "idea": "Look for a polynomial-only failure among sporadic real simplicial arrangements in Grünbaum’s catalogue, starting with A(n,k) for 20 ≤ n ≤ 31 that have exact coordinates.",
    "why": "There is a cheap local obstruction. For a triangular base chamber B, let s(B) count its corners incident with exactly two projective lines. The coefficient of t² is 6−s(B): there are six nonbacktracking two-wall walks, and exactly one duplicate endpoint per ordinary corner. For part sizes (1,a,b) with a,b ≥ 7, the target coefficient is 5. Thus a successful triangle must have exactly one ordinary corner.",
    "compute": "Filter by the characteristic polynomial, retaining roots (1,a,b) with a,b ≥ 7. Try each singleton and solve the two-color line constraints exactly. For each nice survivor, enumerate chamber triangles from the exact realization. Compute full separation histograms only for triangles with one ordinary corner.",
    "progress_signal": "A nice survivor with no one-ordinary-corner triangle is already a counterexample: its normals, partition, and corner counts exclude every base at degree two. Otherwise, a wrong histogram for every remaining triangle suffices. The reported affirmative evidence through 19 planes is untouched."
  },
  {
    "idea": "Search rank four for a nice partition in which four independent normals form one block and every one of them is unsafe.",
    "why": "Taking that block as e₁,…,e₄ forces exactly one outside normal uᵢⱼ on each of the six coordinate lines. Two distinct such owners cannot span an eᵢ. Thus unsafety of the basis elements requires additional normals, and three- or four-coordinate normals can supply witnesses that the signed-graphic search did not test.",
    "compute": "Set uᵢⱼ=eᵢ+gᵢⱼeⱼ for i<j, with g₁₂=g₁₃=g₁₄=1 and the other three gains in {−1,1,2}. Add three or four normals from eᵢ±uⱼₖ on distinct indices and uᵢⱼ±uₖₗ on disjoint pairs. This gives at most 30 optional columns per gain choice. Test sizes (1,4,4,4) and (1,4,4,5), enforcing line constraints and unsafety first, then checking every transversal and positive-rank flat by rational rank.",
    "progress_signal": "An exact all-unsafe nice realization merits a base test; it is not itself a counterexample. Enumerate feasible chamber sign masks. For every base, record either a wrong XOR-weight histogram or, if it matches, a pair of separation masks with two distinct inclusion-minimal common upper bounds."
  },
  {
    "idea": "Test whether crossing a specific determinant wall destroys all good bases in a rank-six arrangement of collinearity tests for eight moving heights.",
    "why": "Take t=(0,−2,−6,−4,−9,−14+δ,2,4) and Lᵢⱼₖ=(tₖ−tⱼ)hᵢ+(tᵢ−tₖ)hⱼ+(tⱼ−tᵢ)hₖ. Set h₁=h₂=0 to quotient out affine heights. The rows 123,145,246,356 on columns h₃,…,h₆ have determinant 12δ. The two sides therefore give an explicit change of determinant sign, not an arbitrary parameter sweep; niceness and chamber data can be compared separately.",
    "compute": "Use δ=±1/1000. Among the 56 triple forms require those four rows, fix {123,124,125,126} as a block, and target sizes (1,3,3,4,4,4). Generate candidate blocks from triples sharing a pair or contained in a four-set: triples sharing at most one index span an ordinary two-point line and cannot share a block. Screen for all-unsafe partitions, then verify flats and transversal ranks independently at both parameters. Enumerate exact chamber masks only for nice survivors.",
    "progress_signal": "The informative comparison is a selected subset with identical matroid bases and a verified nice partition on both sides, but different numbers of chambers attaining the target histogram. Zero such chambers on either side certifies failure there; a nonzero count requires a lattice-failure witness for every matching base."
  }
]
