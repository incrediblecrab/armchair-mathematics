[
  {
    "idea": "Search for a degree-nine cancellation among trees whose vertices all have degree 1 or 3. The hypothesis is that two such trees have chromatic symmetric functions differing by a multiple of K = 2p₁p₂²p₄ − p₁²p₃p₄ − p₂³p₃.",
    "why": "Under stable specialization pⱼ = 1/(1−qʲ), K vanishes identically: dividing by p₁p₂²p₄ reduces the identity to 2 = ((1+q)² + 1+q²)/(1+q+q²). All three terms describe nine vertices in four forest components. Thus the cancellation preserves the number of cuts, a constraint that any difference of tree forest counts must respect.",
    "compute": "Enumerate cores H on 10–16 vertices of maximum degree 3. Attach 3−deg(v) leaves at each vertex to obtain every degree-{1,3} tree on 22–34 vertices exactly once. Evaluate the rooted recurrence with L(zʲ)=pⱼ at two finite-field assignments: choose the other pⱼ freely and set p₄=p₂³p₃/(2p₁p₂²−p₁²p₃), requiring a nonzero denominator. Compare within each order.",
    "progress_signal": "Distinct signatures rule out this particular multiple-of-K mechanism, not other stable collisions. For a tie, the pruned cores certify nonisomorphism. Output the two edge lists and compare DₙS_T over the integers, where Dₙ=∏ⱼ₌₁ⁿ(1−qʲ); a common numerator is the exact certificate."
  },
  {
    "idea": "Graft the same rooted tree R at two inequivalent vertices u and v of a host H for which H−u and H−v are isomorphic.",
    "why": "Write ΔF=F_{H,u}−F_{H,v}. Then L(ΔF)=0 because the unrooted host is unchanged, and [z]ΔF=0 because the vertex-deleted forests agree, including all their leaves. Joining R by one edge gives the exact difference −L(ΔF·F_R): only colorings with equal colors at the proposed attachment endpoints need to cancel.",
    "compute": "Form a cycle from k repeats of uᵢ–aᵢ–bᵢ–uᵢ₊₁, with indices modulo k. At every aᵢ attach by an edge a three-vertex path rooted at its middle; at every bᵢ attach a different rooted shape B of order at most 5, the same B throughout. Delete u₀ to form H. Rotation shows H−uᵢ ≅ H−uₖ₋ᵢ. Test k=3–6, 1≤i<k/2, and every rooted R of order at most 6. Discard isomorphic grafts by unrooted canonical codes.",
    "progress_signal": "Screen the attachment moment at q=3 and 9 modulo 998244353. For a double zero, compute DₙL(ΔF·F_R) exactly. A zero polynomial and distinct canonical codes certify the two grafts; ΔF=0 identically would additionally explain why every probe R gives equality."
  },
  {
    "idea": "Test uniformly decorated subdivisions of Laplacian-cospectral trees. Here the base topology changes, but a whole collection of forest contributions agrees even when pendant edges detach independently.",
    "why": "The once-subdivided tree has adjacency matrix with unsigned incidence matrix N in its off-diagonal blocks. Since NNᵀ is similar to the tree Laplacian, cospectral bases give subdivisions with equal counts of k-edge matchings for every k. Each matching covers exactly k original vertices and k midpoints. After attaching r leaves to every midpoint, the summed contribution of all pendant-edge choices for a retained subdivision-edge matching therefore depends only on k, r and the base order, not on the matching's location.",
    "compute": "Group all unlabeled base trees on 11–16 vertices by exact Laplacian characteristic polynomial. For each nonsingleton group, subdivide every edge once and attach r=0, 1 or 2 leaves to each midpoint. Within each group and fixed r, compare the full stable rooted-recurrence signatures at q=3 and 9 modulo 998244353. The resulting trees have 21–61 vertices.",
    "progress_signal": "A modular mismatch proves that the remaining, nonmatching subdivision-edge configurations separate that pair. For a double tie, output the decorated edge lists and distinct unrooted canonical codes, then compare integer stable coloring counts through weight n(n−1)/2 inclusive. Agreement through that bound certifies equality; matching counts alone do not."
  }
]
