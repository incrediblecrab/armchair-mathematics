[
  {
    "id": "H1",
    "idea": "Search rank-6 matroids with the same flats through rank 4 but different hyperplanes. Start from D = M(K4) ⊕ U(2,4) ⊕ U(3,3), where M(K4) is the cycle matroid.",
    "why": "The common separators in the log favor the conjecture. Here a hyperplane can contain triangles, two-point lines, and a four-point line in different combinations. Changing it need not give the same gamma increment as relaxing a circuit-hyperplane.",
    "compute": "Choose a collection B from the 85 proper D-flats of rank 6 or 7, requiring pairwise intersections of rank at most 4. Use B and the uncovered rank-5 D-flats as hyperplanes, keeping all lower flats. This is a matroid erection: each hyperplane is 4-closed and contains, without duplication across hyperplanes, its share of the bases of the rank-5 truncation. Compute the baseline gamma polynomial g and each singleton change by Theorem 4.9. The changes add because a flag visits at most one hyperplane. Test all compatible collections of at most three blocks first.",
    "progress_signal": "For g = a + bz + cz², report the blocks, exact H*, and integer b²−4ac if it is negative. In the other direction, maximizing 16g(−1/4) is a linear weighted packing problem: a strictly negative exact upper bound over unrestricted compatible collections excludes the entire construction."
  },
  {
    "id": "H2",
    "idea": "Compare high-rank duals built from the Pappus and non-Pappus matroids. Use simple rank-3 seeds on 1–9 with three-point lines 123, 456, 157, 247, 168, 348, 269, 359; add the line 789 only for Pappus. Adjoin a coloop o, add a, b, c points freely on the respective lines o7, o8, o9, then dualize.",
    "why": "The three enlarged lines lie in one rank-3 flat on the Pappus side but span rank 4 on the non-Pappus side. Thus the same added points change which sets span a plane before duality, without introducing the parallel classes responsible for series stretches.",
    "compute": "Test 1 ≤ a ≤ b ≤ c with a+b+c ≤ 6: seven matched pairs of dual rank 9–12. For a new point e on oi use r'(X∪{e}) = min(r(X)+1, r(X∪{o,i})); for the dual use r*(A) = |A|−4+r(E−A). At most 2^16 subset ranks give all flats. Compute H* by Propositions 4.6–4.7 and form its gamma polynomial g.",
    "progress_signal": "For q = g/gcd(g,g'), a Sturm count on (−∞,0) below deg(q) certifies a nonreal zero because g has nonnegative coefficients and positive constant term. Publish the seed, triple, exact H*, and endpoint variations. If both members pass, exact root isolation can still determine whether switching the line 789 destroys their common separators; that alone is not a counterexample."
  },
  {
    "id": "H3",
    "idea": "Compare the frame and lift matroids of the same signed graph G = C3 □ P3: three disjoint triangles joined by matching edges between consecutive layers. Require the sign product on each triangle to be negative.",
    "why": "The frame matroid counts an unbalanced cycle once per unbalanced component; the lift matroid counts it only once globally. The union of the three triangles consequently has rank 9 versus 7, although both whole matroids have rank 9. This changes flags across two ranks while holding the graph and every cycle sign fixed.",
    "compute": "Fix a spanning tree positive by vertex switching. The seven remaining signs satisfy three independent triangle constraints, leaving 16 signings. For each of the 2^15 edge subsets A, count all components c and balanced components b, including isolated vertices in both. Use ranks 9−b and 9−c+1[b<c], respectively. Extract flats by the one-edge rank-increase test and compute all 32 gamma polynomials by rank-layer subset sums in Propositions 4.6–4.7.",
    "progress_signal": "Use square-free Sturm counts, not just quartic discriminants, which can miss two nonreal pairs. On a hit, give the negative edges, rank rule, exact H* independently recovered by Theorem 4.9, and Sturm certificate. A common set of rational separators for both rank rules across all signings would instead strengthen the evidence for the conjecture."
  }
]
