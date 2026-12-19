[
  {
    "idea": "Redistribute whole sibling pairs across the three root branches without changing the degree sequence, level sizes, or diameter. Start at n=70: compare the complete tree's allocation (8,4,0) with (4,4,4).",
    "why": "Consecutive filling shortens paths within the fullest branch. Spreading pairs instead makes the sums of distances from peripheral vertices more uniform. The comparison tests which effect dominates the largest eigenvalue.",
    "compute": "For Δ=3, fill all levels through depth h=3,4,5. Each root branch has A=2^(h−1) vertices at depth h. In branch i, give two children to its first a_i such vertices in breadth-first order. Enumerate sorted triples with 0≤a_i≤A and A<k=sum(a_i)<3A. At each k compare against the triple that fills one branch at a time. The order is 1+3(2^h−1)+2k.",
    "progress_signal": "For each tree X, take v_X=D(X)^j·1 and bound its radius by the minimum and maximum component ratios (D(X)v_X)_i/(v_X)_i. A candidate upper bound strictly below the complete tree's lower bound certifies a counterexample using just h, the triple, j, and integer arithmetic."
  },
  {
    "idea": "Replace the complete tree's at most one partially filled parent with two equally underfull hubs joined by a central edge. The first test at Δ=8 has n=66, one vertex beyond the paper's proved range.",
    "why": "This changes the degree sequence, not just the placement of leaves. All leaves of the competitor are equivalent by symmetry; no small group bears the unusually large distances of a newly opened level.",
    "compute": "Join two hubs, give each t children, and give every subsequent nonleaf Δ−1 children until all leaves are h edges from their own hub. Test 4≤Δ≤16, ceil(Δ/2)≤t≤Δ−2, and h=2,3. Then n=2+2t·sum_{j=0}^{h−1}(Δ−1)^j. For both trees form the integer matrix Q whose entry Q_ij sums distances from one representative of orbit i to all vertices of orbit j. The competitor has just h+1 orbits; root-preserving orbits suffice for the complete tree.",
    "progress_signal": "Isolate the largest roots of both det(xI−Q) by Sturm sequences. Disjoint rational intervals with the competitor's interval lower certify the parameter triple: each quotient's positive Perron vector lifts to the full distance matrix."
  },
  {
    "idea": "Look for a reversal under repeated leaf expansion: a small core loses to the complete tree, but wins after both acquire several outer layers. Start with the six-vertex tree whose three arms have lengths 2,2,1.",
    "why": "A core vertex of degree d anchors (3−d)·2^(k−1) new vertices in generation k. Expansion therefore weights distances between low-degree core vertices much more heavily than the original comparison did. Restricting to cores of larger diameter tests a mechanism absent from the first search.",
    "compute": "Enumerate unlabelled trees S of maximum degree 3 on 6≤m≤12 vertices whose diameter exceeds that of the complete C_m by exactly one. In each round simultaneously attach 3−deg(v) leaves to every existing vertex v. Test k=1 through 6 rounds, giving n=(m+2)2^k−2. Expanding C_m gives C_n: every shallower vacancy fills, and the old consecutive last level produces the new consecutive last level.",
    "progress_signal": "Certify opposite strict radius orderings before and after expansion using integer component-ratio bounds. The seed edge list and k specify the entire competitor. For efficient exact bounds, group new vertices by their original core anchor and generation; these cells are equivalent under automorphisms fixing the core. No reversal excludes only the tested seeds and depths."
  }
]
