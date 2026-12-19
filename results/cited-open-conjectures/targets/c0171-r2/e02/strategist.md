[
  {
    "idea": "Close an asymmetric two-terminal core with one path. Use connected cores H on 6–8 vertices containing two vertex-disjoint cycles, and terminals a,b of unequal degree. Add an a–b path of length L ≥ 2 with new internal vertices.",
    "why": "Increasing L by two adds exactly one to R. The opportunity is at intermediate lengths: a core vertex far from both terminals may force the radius above that of the cycle formed by the added path and a shortest a–b path.",
    "compute": "For h = |V(H)|, test L = 2,…,2h+1 by all-source BFS and exact edge-degree counts. This covers all longer lengths too. Write s = dist_H(a,b). The cycle of length L+s admits a distance-nonincreasing retraction: fix the added path and map each core vertex x to position min(dist_H(a,x),s) on a shortest a–b path. Thus rad ≥ floor((L+s)/2). For L ≥ 2h, terminal a attains this bound, so R−rad repeats every two lengths.",
    "progress_signal": "Record the minimum exact R−rad and whether rad exceeded the cycle radius there. A negative value needs only (H,a,b,L), the eccentricities and the edge-degree counts as a certificate; a nonnegative minimum excludes every ear length for these cores."
  },
  {
    "idea": "Clone two branching sites while keeping the radius fixed. Start with a tree U having adjacent vertices u,v of degree at least three. Subdivide every edge once, extend one diameter endpoint by one edge, then replace u and v by independent sets of false twins.",
    "why": "The two twin sets share the subdivision vertex between them. Enlarging either set changes the weights paid by both sets at that vertex and discounts edges from their other neighbors. Unlike adding leaves, cloning leaves all distances between distinct original sites unchanged.",
    "compute": "Enumerate unlabeled U on 7–13 vertices, all eligible pairs and diameter endpoints, and twin multiplicities p,q = 2,…,12. In the extended tree T, give each site i multiplicity b_i, equal to one except at u,v. Put D_i = Σ_{j adjacent to i} b_j. Then R = Σ_{ij in E(T)} b_i b_j/√(D_i D_j), while rad = diam(U)+1: T has diameter 2 diam(U)+1, and twins at one site are only two steps apart.",
    "progress_signal": "Compare the best two-site gap with the one-site values obtained by setting p or q to one. A decrease isolates an interaction worth scaling; only a negative exact gap, certified by the marked tree, multiplicities and radical sum, is a hit."
  },
  {
    "idea": "Search connected signed double covers of irregular graphs. Here the degree costs are fixed and only the distances are optimized.",
    "why": "Every signing of a base H gives the same lifted index 2R(H). But the distance between the two copies of v is the length of the shortest closed walk from v traversing negative edges an odd number of times. Changing signs can therefore create distant witnesses without increasing R.",
    "compute": "Enumerate connected irregular bases on 7–9 vertices with cycle rank β = 3,…,5. Fix a spanning tree positive and try the 2^β−1 nonempty negative subsets of the remaining edges. Positive edges join matching sheets; negative edges cross sheets. Each cover is connected. BFS from one copy of each base vertex gives every eccentricity up to sheet symmetry.",
    "progress_signal": "For each base, compare its maximum attained radius across signings with the single exact radical sum 2R(H). A strict excess certifies a counterexample via the base edge list, negative subset and BFS eccentricities; equality does not count."
  }
]
