[
  {
    "idea": "Graft the same rooted tree K at two inequivalent vertices u,v of a tree H for which H−u and H−v are isomorphic. An explicit seed uses three paths a_i−b_i−c_i, joined by b_i−x_i−a_{i+1} for i=1,2. Deleting either x_i gives the same forest, but only x_1 is adjacent to a vertex with two leaf neighbors.",
    "why": "Let Δ(z)=F_{H,u}(z)−F_{H,v}(z) and L(z^j)=1/(1−q^j). Then L(Δ)=0 because both rootings give P_H, and [z]Δ=0 because the deleted forests agree. Joining K by one edge gives the exact difference −L(Δ F_K). Thus a graft need only annihilate this one difference; the rooted functions need not be equal.",
    "compute": "Enumerate H of orders 11–15. Group vertices by the sorted canonical codes of the components after deletion, then retain pairs in different automorphism orbits. Test every rooted K of orders 7–10 with |H|+|K|≥20. Cache F_K and screen the displayed formula at q=3,9 modulo 998244353.",
    "progress_signal": "For a surviving pair, report the two graft edges, distinct unrooted canonical codes, and the exact polynomial D_n L(Δ F_K), where D_n=∏_{j=1}^n(1−q^j). A zero polynomial certifies a counterexample; a nonzero residue excludes that graft."
  },
  {
    "idea": "Lift nonisomorphic Laplacian-cospectral trees to larger trees: subdivide every edge once, then attach r new leaves to each original vertex.",
    "why": "If C is the unsigned incidence matrix of the original tree, the lift has bipartite incidence block B=[C I … I] with r identity blocks. Thus BBᵀ=CCᵀ+rI, and CCᵀ is similar to the tree Laplacian. The lifts are adjacency-cospectral and hence have equal numbers of matchings of every size. All inclusion–exclusion terms whose selected edges form a matching therefore cancel exactly between the lifts.",
    "compute": "Bucket unlabelled trees of each order m=11–15 by their exact Laplacian characteristic polynomial. For every distinct pair in a bucket, test r=0,1,2, giving n=(r+2)m−1. Evaluate the stable rooted recurrence at q=3,9 modulo 998244353; compute D_n(P_T−P_T′) over the integers for survivors.",
    "progress_signal": "A zero cleared difference plus the two distinct seed codes suffices: for r>0, strip the new leaves once, then recover the seed by suppressing the smaller bipartition class of the subdivision. If every pair separates, the matching contributions alone were insufficient throughout this family."
  },
  {
    "idea": "Compare even- and odd-parity decorations of a single hub. For d=3 or 4, give the hub 2^(d−1) path arms of length L. Choose sites s_1<…<s_d along each arm. Use one arm for each even binary word of length d in one tree and each odd word in the other; bit j=1 adds a pendant path of length r_j at site s_j.",
    "why": "Erasing any one site makes the two arm multisets identical. More precisely, interpolate the attached-path factor B_j at a marked site as 1+t_j(B_j−1). The difference vanishes whenever any t_j=0, so it is divisible by t_1⋯t_d. Only contributions involving all d sites can distinguish the trees; the test is whether those remaining contributions cancel at t_1=⋯=t_d=1.",
    "compute": "Take L=d+3,…,d+6, choose the sites from distances 1,…,L−3 from the hub, and independently take r_j=1 or 2. This gives 1,176 parameter choices. Cache the arm responses, multiply them at the hub, and apply L(z^k)=1/(1−q^k). Screen at q=3,9 modulo 998244353 and compute the exact cleared difference for any tie.",
    "progress_signal": "The hub is the unique vertex of degree above three, and each original arm tip remains its unique deepest vertex because every added path is shorter than the remaining tail. The parity words are therefore recoverable. An explicit parameter tuple and zero cleared difference would certify a counterexample without a separate isomorphism search."
  }
]
