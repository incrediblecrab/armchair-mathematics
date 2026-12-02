[
  {
    "idea": "Attach a bundle of k leaves at either of two inequivalent vertices of the same tree B. Test all bases of orders b=10–12, equal-degree sites at distance at least three, and 21−b ≤ k ≤ 30.",
    "why": "For a site u, let P_u be its rooted polynomial from the log and M_u(j)=L(z^j P_u(z)). The leaf bundle measures a binomial sum of these moments. Its j=0 term is F(B) at every site, and the remaining differences could cancel for a particular k without the rooted polynomials being equal.",
    "compute": "Precompute M_u(j) for j=0–30. For each k compare Σ_j (−1)^j binom(k,j)(1−q)^(j−k) M_u(j), summing from 0 to k. For all three searches, screen at q=3 modulo 998244353; 3 is a primitive root, so no denominator vanishes at the proposed orders.",
    "progress_signal": "A tied sum despite unequal moments identifies a cancellation worth checking. For every residue tie in any search, require two edge lists with distinct canonical unrooted tree codes and identical integer coefficient vectors of D_n(q)F, where D_n=∏_{i=1}^n(1−q^i). Its degree is at most n(n−1)/2, so this is a finite equality certificate."
  },
  {
    "idea": "Redistribute nine rooted branches among three hubs. Join a center to three hubs and attach the triples AAB | BBC | CCA in one tree and AAC | BBA | CCB in the other, with each letter denoting a fresh copy joined to its hub by one edge.",
    "why": "Every hub changes, yet both trees have the same counts of each branch type and of every unordered pair of types sharing a hub. Counts for pairs on different hubs therefore agree too. This forces an exact cancellation beyond matching a path count: replace each branch message G_U=F(U)−P_U by G_0+t(G_U−G_0) for a common baseline G_0. The constant, linear, and quadratic coefficients agree because the scaffold has just two kinds of slot pairs: same hub and different hubs.",
    "compute": "Use every unordered triple of distinct rooted trees A,B,C of orders at most six: 7,770 pairs to test, each on at most 58 vertices. Evaluate the rooted recurrence at t=1 for every pair; do not discard a pair merely because its cubic coefficients differ.",
    "progress_signal": "Agreement through the cubic term is the first cancellation not explained by the slot counts. A tie at t=1 is more important: it tests the actual trees and advances to the integer certificate even if the cubic terms differ."
  },
  {
    "idea": "Look for collisions after long edge subdivisions obscure the branching pattern. Use every unrooted core with degrees 1 and 3 and exactly h=4,5,6 degree-three vertices. Replace three chosen edges by paths of length L+1 and every other edge by a path of length L, for L=3,5,7.",
    "why": "For fixed h and L, a connected pattern with fewer than L edges cannot reach two core vertices. Its count depends only on the core degrees and total path length; disconnected pattern counts then follow by inclusion–exclusion over overlaps. Thus all these trees agree on the component-size contributions from fewer than L selected edges. In particular, (1−q)^n F has identical Taylor coefficients at q=1 through order L−1.",
    "compute": "Enumerate all three-edge choices, at most binom(13,3)=286 per core. Deduplicate the expanded trees by canonical code and compare stable residues across different cores as well as different length assignments at the same order.",
    "progress_signal": "Measure how far the Taylor agreement extends past the forced L−1 terms. Distinct stable residues exclude the corresponding pair regardless of that agreement; a repeated residue must pass the full polynomial test."
  }
]
