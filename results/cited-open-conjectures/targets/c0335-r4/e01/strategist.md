[
  {
    "idea": "Redistribute whole sibling groups across root branches without changing the degree sequence or level sizes.",
    "why": "Packing the last level consecutively keeps many leaf pairs close, but can leave distant branches with large distance row sums. Spreading groups tests whether reducing that imbalance can outweigh the increase in mean distance.",
    "compute": "For Δ=3 through 7, start with the full radius-two tree and put b=Δ−1. In root branch i, give exactly a_i of its b depth-two vertices b children each. Enumerate sorted tuples 0≤a_i≤b. At fixed k=sum(a_i)>0, every tree has n=Δ²+1+bk; the complete tree C packs k into as many entries equal to b as possible, then one remainder. For each tuple T, form the integer quotient Q by summing distances from one representative to each automorphism orbit. Its positive Perron vector lifts to the distance matrix.",
    "progress_signal": "Starting with x=1, iterate x←Qx in integers. The minimum and maximum component ratios (Qx)_i/x_i give exact bounds L and U. A tuple with U(T)<L(C) is a certificate; publish the tuple and both ratios. Conversely, U(C)<L(T) rules out that tuple."
  },
  {
    "idea": "Test subcubic trees with exactly one fewer leaf than the complete tree, allowing the two extra degree-two vertices to occur anywhere.",
    "why": "This changes the degree sequence rather than the order of filling a level. Subdivision costs depend on the cut: lengthening a pendant edge increases distances for far fewer existing pairs than lengthening a central edge.",
    "compute": "Generate all unlabelled cores on even m=8 through 22 with degrees only 1 and 3. They can be grown from the three-leaf star by subdividing an edge and attaching a leaf at the subdivision, deduplicating after each generation. Insert r=2 or 3 degree-two vertices over all edge multisets, including repeated edges; keep n=m+r>10. This exhausts the stated one-leaf deficit at those orders. Prune when 2·sum_e s_e(n−s_e)/n exceeds U(C), where s_e is one component size after deleting e: this is the all-ones Rayleigh lower bound. Compare survivors using integer distance-matrix bounds.",
    "progress_signal": "A core edge list, subdivision multiplicities and U(T)<L(C) certify a hit. For any unresolved overlap, isolate the largest roots of the two integer characteristic polynomials. If none is smaller, the search excludes the entire one-leaf-deficit class at the tested orders, not just subdivisions of complete cores."
  },
  {
    "idea": "Amplify a noncomplete branching core by growing an identical perfect binary tree from every leaf.",
    "why": "Most new vertices lie below old leaves. Distances between different attached trees retain the distance between their attachment leaves, so a core that loses at its original order could win once its leaf-to-leaf distances carry more weight. Unlike subdivision, this introduces no degree-two vertices.",
    "compute": "Use degree-{1,3} cores S of even order m=12 through 20 for which no internal root puts all leaves on two consecutive levels. At every leaf grow a perfect binary tree of height h=1,2,4,8,16, identifying its root with the leaf. With l=(m+2)/2 leaves, n=m+l(2^(h+1)−2). Apply the same expansion to the complete m-vertex core for the reference: expanding every leaf preserves consecutive breadth-first filling because this core has no partially filled parent. Compute exact quotients using one cell per depth per attached tree and singletons for old internal vertices. Between distinct attachments i,j, the row sum from depth s to depth t is 2^t·(s+dist_S(i,j)+t); within one attachment it is 2^t·(s+t)−2·sum_{a=1}^{min(s,t)}2^(t−a).",
    "progress_signal": "Track the certified ordering for each core across heights. A reversal to U(T)<L(C) gives a counterexample specified by just the core edge list, height and two rational bounds, even when the expanded tree has over a million vertices. A shrinking but still positive gap is not a reversal."
  }
]
