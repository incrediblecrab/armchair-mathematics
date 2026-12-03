[
  {
    "idea": "Search odd-order P4 matching extensions first: take K_s joined to q disjoint edges, then add an exceptional set X of odd order d. Start with d=5. The cycle-plus-isolate, exceptional clique, five-cycle bags, and two matched pools are restricted versions of this search.",
    "why": "Every missing edge between matching edges already has a witness. The d=5 search also has finite bounds: after removing universal core vertices, only s≤30 and q≤23 need testing. Start with symmetric exceptions before allowing arbitrary masks.",
    "compute": "Let b=e(X), L count matching-to-X edges, and M count missing core-to-X edges. The conjectured count minus e(G) is M+(d+3)/2−b−L. Keep only positive values. A missing pair needs a common s-clique, giving M≤2b+2d; every matching edge must touch X, giving q≤L. For each four-vertex path P, enumerate exceptional cliques Z complete to P. The largest center extending Z uses all eligible core vertices and the largest eligible subset of one matching edge. Repeat for one addition of each missing-edge type incident to X.",
    "progress_signal": "For d=5, seek M+4>b+L, no center of size s before addition, and an explicit path and center after every required addition. Discard split hosts, K_{s+2}-free hosts, and hosts with at least s−3 universal vertices throughout the searches."
  },
  {
    "idea": "Search complements of paths of clique or independent bags, together with a disjoint matching, for k=4.",
    "why": "This search determines s from the host instead of scanning it. Deleting any complement edge must increase one integer invariant by exactly one, so a single unchanged value rejects the whole tuple.",
    "compute": "For the complement F, compute R(F)=max_W (|W|+α(F−N[W])), where F[W] is empty on zero vertices, K2, 2K2, P3, or P4. These are precisely the possible nonisolated parts of a subgraph of the complement of P4. Enumerate W by bag counts; compute α by weighted independent-set DP along the bag path, adding the matching contribution. For F−e, distinguish the endpoints before running the same calculation. Set s=R(F)−3 and m=|V(F)|−s.",
    "progress_signal": "Retain exactly tuples with s≥4, odd m≥5, e(F)>binom(m,2)−(m+3)/2, and R(F−e)=R(F)+1 for every edge orbit. The maximizing sets certify the augmentations in the original host."
  },
  {
    "idea": "Search nearly split hosts at k=6, starting with four exceptional core vertices and six independent vertices.",
    "why": "At the first admissible order, four deleted core edges can give a one-edge saving. More importantly, the independent vertices have too little degree to serve as centers even after an addition, making this cheaper than general path-and-clique enumeration.",
    "compute": "Take D=C∪X of size s+4, with |X|=4, and omit F⊆C×X from the clique on D. Each of b independent vertices misses a mask M of one to three vertices of D. The host excess is 2+Σ(3−|M|)+floor((b+4)/10)−|F|, summing over vertices. For G and each missing-edge augmentation, enumerate four-sets R⊆D with D−R a clique, and test its common neighborhood for a non-induced P6. Keep the added endpoints distinct and at most six other eligible independent vertices per mask on R. For the related unrestricted clique-extension masks, or the k=4 three-exception split backbone, use path-type enumeration and an exact common-neighborhood clique test instead of the degree shortcut.",
    "progress_signal": "Start with b=6, all masks of size three, and |F|=4: the excess is exactly −1. A surviving tuple needs every R to fail in G and a successful R and path for every missing-edge type."
  },
  {
    "idea": "Perturb the three-branch P6-saturated tree at 10≤m=n−s≤19; then try paired clique banks with double-star components for larger k.",
    "why": "The tree gives a sparse starting point with an exact one-edge target: in this range, deleting one more core incidence than the number of tree edges added beats the conjectured count. The four core classes and seven tree classes keep the first search small.",
    "compute": "Use a root with three children, each with at least two private leaves. Delete whole core-class/tree-class incidences and add missing tree-class pairs with a singleton endpoint. If D edges are deleted and B added, the exact excess is B−D+floor(m/10)−1. For G and each addition, split the added endpoints, enumerate six-position path words respecting adjacency and capacity, and maximize clique weight in the unused common-neighbor classes. For the paired-bank/double-star extension, use the same test with k positions and the exact path term m−floor(m/a_k).",
    "progress_signal": "Start at m=10 with two leaves per branch and D>B. Record the first missing-edge type with no witness; only a negative-excess mask with no such failure and no original copy certifies a counterexample."
  },
  {
    "idea": "For k=5, add four exceptional vertices to K_s joined to disjoint petal cliques of orders one through four.",
    "why": "Any missing edge between petals of combined order at least five is already certified. Unlike the matching search, this tests a different target while retaining a cheap exact center calculation.",
    "compute": "Let X be the exceptions, L the missing core-to-X count, and w(A) the number of edges from petal A to X. For m=4+Σ|A|, keep only e(X)−L+Σ[binom(|A|,2)+w(A)]<ceil((5m−4)/6). Promote any added endpoints to the exceptional set. For each five-vertex path and each exceptional clique complete to it, count all eligible core vertices and the largest eligible contribution from a single remaining petal. Maximize their sum with the exceptional clique order.",
    "progress_signal": "Prioritize petal multisets with few pairs of combined order below five. Require maximum center size below s originally and at least s after each addition not already certified by two petals."
  },
  {
    "idea": "Search complete joins of repeated ordinary parts and one exceptional part, each inducing a clique plus isolated vertices.",
    "why": "There are at most four missing-edge orbits regardless of multiplicities. This makes broad parameter sweeps inexpensive without requiring a planted center clique.",
    "compute": "For q parts of type (a,b) and one of type (A,B), the missing-edge count is q[ab+binom(b,2)]+AB+binom(B,2). Require it to exceed binom(m,2)−sat(m,P_k), using the exact path value. For each part and each selection of z path vertices, compute its minimum path-cover size p and largest unused local clique complete to the selection, distinguishing repaired endpoints. Retain selections with p≤k−z+1: the other parts can supply exactly the separators needed. Max-plus convolve the local clique scores over selections totaling k.",
    "progress_signal": "The entry at k must be below s originally and at least s for every nonempty repair orbit. Store the maximizing local selections to reconstruct the path and center."
  },
  {
    "idea": "Use weighted rook arrays for the k=4 rook, paired-bank, and colored multipartite-core proposals.",
    "why": "They share one exact clique computation. Paired banks are diagonal cells containing two disjoint cliques; multipartite parts are diagonal cells containing singletons. The full rook array allows switching across rows and columns without a separate center-search algorithm.",
    "compute": "Join distinct cells exactly when both row and column differ. Within each cell use disjoint cliques. For the bank variants retain the prescribed colored P1, P2, P3, or triangle fringe components. Enumerate a four-vertex path and a compatible fringe clique Z of size at most three. On the eligible core set U, weight each cell by its largest surviving component clique. The maximum row-to-column matching weight L(U) is the exact core contribution. If an added core edge xy has both ends eligible, also test 2+L(U∩N_G(x)∩N_G(y)). Maximize with |Z| included.",
    "progress_signal": "For odd m≥5, screen by e(G)<binom(s,2)+sm+(m+3)/2 using cell and incidence counts. Then demand a center of size s after every missing-edge type but none before addition."
  },
  {
    "idea": "Search the four-block partial join covered by the two cliques X∪B and Y∪A.",
    "why": "There are just twelve repair types. The two-clique cover makes path feasibility a support test independent of k, so large block sizes do not require enumerating long paths.",
    "compute": "The missing-edge count is |X||A|+|Y||B|+Σ|A_i||B_i|; require it to exceed binom(m,2)−sat(m,P_k). Split repaired endpoints into singleton cells. Enumerate a path support T and a compatible clique support C. If T meets both covering cliques, it needs one cross edge; this suffices by traversing the cliques in succession. Reserve one path vertex per T-cell. With residual capacity w, require |T|≤k, k−|T|≤w(T), s≤w(C), and s+k−|T|≤w(C∪T).",
    "progress_signal": "A strict missing-edge surplus and infeasibility in G are the first filters. Feasible supports and allocations for all twelve augmentations complete the certificate."
  },
  {
    "idea": "As a broader k=6 search, use an (s+1)-clique with an arbitrary nine-vertex fringe before enlarging fringe vertices into bags.",
    "why": "This covers every nine-vertex fringe at the first admissible order, but its graph and mask search is larger than the structured searches above. The edge screen is especially simple at that order.",
    "compute": "Each core vertex misses one or two fringe bags. Let L count missing core-to-fringe edges and B be the fringe graph. The exact excess is e(B)−L+floor(m/10)−1. Start with singleton bags and enumerate fringe graphs up to isomorphism, then core-mask multisets up to fringe symmetry. For negative excess, test G and each missing-edge representative by six-position path words and maximum clique weight in the residual common neighborhood, splitting added endpoints first.",
    "progress_signal": "At m=10 retain only L>e(B). A parameter is evidence against the conjecture only with original infeasibility and a six-vertex path plus disjoint s-clique for every repair orbit."
  }
]
