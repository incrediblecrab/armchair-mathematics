[
  {
    "idea": "Attach leaves to opposite bipartition classes of the same tree. For a balanced core H with classes B,W, compare attaching d new leaves to every vertex of B versus every vertex of W.",
    "why": "Every matching of core edges cancels term by term in edge inclusion–exclusion: each matched component contains one vertex of each class, and equally many unmatched vertices remain on each side. This cancellation holds for every d, even when no automorphism exchanges B and W.",
    "compute": "Enumerate cores of orders 12, 14, 16 with equal degree multisets on the two sides but no side-exchanging automorphism; test d=2,…,6. An explicit first core is the path 1–2–…–8 with two extra leaves at each of 2 and 3. Use rooted DP at q=3 and 9 modulo 998244353 to reject unequal pairs.",
    "progress_signal": "For a surviving pair, output the core, d, distinct canonical unrooted codes, and the common integer polynomial D_n S_T. If every pair separates, the stated core sizes and parameters are ruled out."
  },
  {
    "idea": "Search for equal off-diagonal entries in the root-color correlation matrix of a tree H. Join two copies of H by an edge at sites i,j, then compare with a join at k,l, requiring four distinct vertex orbits.",
    "why": "The join has specialization S_H²−G_ij, where G_ij=L(B_i B_j), B_i is the root-color message at i, and L(z^a)=1/(1−q^a). Both attachment sites change, so the single-site graft obstruction does not apply. Strict Cauchy–Schwarz bounds an off-diagonal entry against diagonal entries; it does not separate two off-diagonal entries.",
    "compute": "For each free H of orders 12–16, form the matrix M of coefficients of its orbit representatives’ root messages. Compute all entries at once as G=M P Mᵀ with P_ab=1/(1−q^(a+b)), a,b≥1. Group equal entries within each H at q=3 modulo 998244353, then retest ties at q=9.",
    "progress_signal": "An exact zero of D_(2|H|)(G_ij−G_kl), together with H and the four sites, certifies a counterexample: the joining edge is the unique edge bisecting the tree, and its unordered rooted halves differ. A single unequal matrix entry comparison rejects that pair exactly."
  },
  {
    "idea": "Search across different degree sequences deliberately chosen to agree on small edge subsets. Use four hubs with degree excesses deg(v)−2 equal to {1,4,5,8} on one side and {2,2,7,7} on the other.",
    "why": "Both profiles have power sums 18, 106, 702 in degrees one through three and give 20 leaves. If every hub neighbor has degree two, then at fixed order the counts of three-edge stars and three-edge paths agree: the former count is Σ_v binom(deg(v),3), the latter Σ_uv∈E (deg(u)−1)(deg(v)−1). Consequently every inclusion–exclusion component type with at most three selected edges agrees, although the trees cannot be isomorphic.",
    "compute": "Arrange the four hubs on either a path or a claw. Replace each of the three skeleton edges by a path of length 2–4. Fill each hub to its prescribed degree with pendant paths of length two, then lengthen at most three of those paths by one edge. Enumerating by the number lengthened at each hub gives at most 56,700 descriptions before symmetry reduction, of orders 47–56. Compare modular signatures across profiles within each order.",
    "progress_signal": "A cross-profile tie surviving both modular evaluations merits an exact numerator comparison. Equal integer numerators plus the two length assignments suffice: the incompatible degree sequences already certify nonisomorphism. No cross-profile tie excludes this entire parameter box."
  }
]
