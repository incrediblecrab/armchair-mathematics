[
  {
    "idea": "At Δ=4 and n=3m, test replacing C’s degree-4 and degree-2 pair by two adjacent degree-3 vertices, keeping the leaf count fixed.",
    "why": "This redistributes branching capacity without adding a peripheral vertex. The two degree-3 vertices are at different depths under every rooting, so this is not another placement of defects on the penultimate level.",
    "compute": "For m=6 through 13, enumerate unlabelled trees H on m vertices with maximum degree at most 4. Mark an edge ab whose endpoints have degree at most 3. Attach leaves to bring a and b to degree 3 and every other core vertex to degree 4. This gives exactly 2m leaves and exhausts the proposed family. Against consecutively filled C, reject T when 2Σ_e s_e(n−s_e)/n ≥ U_k(C), where s_e is one side’s order; tighten integer distance-matrix bounds on survivors.",
    "progress_signal": "A marked core (H,ab) and integer cross-products proving U_k(T)<L_k(C) certify a counterexample. Otherwise, report the smallest certified positive gap at each m; that tests the degree trade independently of where the adjacent pair sits."
  },
  {
    "idea": "At Δ=3, test spending three vertices on edge subdivisions, including at least one edge between branching vertices, rather than on fringe growth.",
    "why": "At the same order, this rival has one fewer leaf than C. That may reduce the spectral contribution of peripheral vertices, at the cost of lengthening paths across the subdivided cuts. A degree-2 vertex flanked by branching vertices cannot arise from the logged last-level leaf placements.",
    "compute": "For b=4 through 10, generate every skeleton with b degree-3 vertices and b+2 leaves by filling the unused degree slots of each subcubic tree on b vertices with leaves. Subdivide three distinct skeleton edges once each, at least one internal. Compare to C at n=2b+5. Compute each integer product Dx by subtree sums: across a parent-child edge, (Dx)_child−(Dx)_parent=Σ_v x_v−2Σ_subtree x_v. Iterate from x=1 until the radius intervals separate.",
    "progress_signal": "Record the skeleton, three edges and separating rational bounds for a win. If C wins throughout, report the minimum certified margin separately for one, two and three internal subdivisions; this distinguishes the cost of stretching internal cuts from the change in leaf count."
  },
  {
    "idea": "Keep the entire degree sequence of a large subcubic C, but cyclically exchange three pendant subtrees from different root branches and two different depths.",
    "why": "Unlike a deletion or a uniform graft, this leaves every labelled vertex’s degree unchanged. One branch can move inward while another moves outward: the question is whether shortening distances involving large Perron coordinates compensates for lengthening other pairs.",
    "compute": "Use h=4 through 8 and n=(3·2^h−2)+2^h+r, with r in {2, 2⌊2^(h−1)/3⌋, 2^(h−1), 2^h−2}. In C the three root branches then have a full, partial and empty new level. For 2≤j≤h−2, detach one subtree per branch at depths in {j,j+1}, using both depths, and test both cyclic permutations of their parent attachments. Use one vertex per rooted-branch automorphism orbit and retain moves that change the depth histogram. Screen with x=D_C^6·1: reject if xᵀD_Tx ≥ U_k(C)xᵀx; tighten bounds on the rest.",
    "progress_signal": "A negative change in the trial Rayleigh quotient is only a lead. Record the three roots, cycle direction and exact U_k(T)<L_k(C) for a reversal. If all intervals separate the other way, this extends the existing evidence favoring C to mixed-depth, degree-preserving moves."
  }
]
