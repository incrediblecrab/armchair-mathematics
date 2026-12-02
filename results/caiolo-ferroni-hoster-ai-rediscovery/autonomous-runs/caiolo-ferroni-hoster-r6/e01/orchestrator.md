{
  "action": "swarm",
  "reason": "No family has been tested yet. Start with several structurally different families, using the same exact recurrence so any candidate can be checked independently.",
  "hypothesis": {
    "idea": "Test nested matroids with large flats of unequal ranks, sparse paving matroids with varying numbers of circuit-hyperplanes, and graphic matroids formed by gluing cliques along a common edge. Use uniform and Boolean matroids as controls.",
    "why": "These vary different parts of the lattice: nested matroids change whole intervals, sparse paving matroids change flats near the top, and clique gluings produce many overlapping flats.",
    "compute": "For each explicit matroid, set H[s,s]=1 and compute H[s,t]=sum_{s<w<=t} K[s,w] H[w,t], where d=rk(w)-rk(s) and K[s,w]=(-1)^d sum_{s<=u<=w} mu(s,u)x^(rk(u)-rk(s))/(x-1). For p=H[bottom,top], strip powers of x and take the square-free part q. A Sturm count on (-infinity,0) strictly below deg(q) certifies failure. Retain the matroid parameters, exact polynomial, and endpoint sign variations for any hit."
  }
}
