[
  {
    "idea": "Test two-sign flips in finite D_n for n=8,9,10, with J=S minus {s3} in standard fork numbering.",
    "why": "The cosets are signed 3-subsets, the orbit of e1+e2+e3. A reflection can reverse two selected signs while leaving the third entry fixed. That third entry can put the reflected triple out of order: the product loses an A2 descent even though its coset moves upward. This gives a specific way for a positive neighbor to be ineligible.",
    "compute": "Enumerate all 8·binom(n,3) cosets (at most 960), their maximal lifts L(C), and their Bruhat lower ideals by the subword test on minimal lifts. For each maximal top w, compute d_w(L(C)) by counting all n(n−1) left reflections t whose target coset tC lies in the ideal. For each zero-defect base x=L(C), test upwardness on tx and eligibility by the exact equality tx=L(tC).",
    "progress_signal": "Among bases with a positive upward two-sign flip that fails eligibility, minimize the number of positive eligible neighbors of any kind. At zero, the rejected product itself is z: report x,w,z, their lengths, and the degrees at x,z and every eligible upward product."
  },
  {
    "idea": "Test the nonspecial central-vertex quotient of affine D4, with J={s0,s1,s3,s4} the four leaves.",
    "why": "The parabolic fixes p=(1/2,1/2,0,0). No affine mirror normal to e1+e3 passes through p, since its pairing with p is 1/2. Thus J supplies no reflection in that parallel family to force a unique slice maximum as in the affine Grassmannian proof. A two-maximum dihedral slice could raise the degree along an edge that loses a leaf descent.",
    "compute": "Take all w=u s0 s1 s3 s4 with u minimal and ℓ(u)≤12. Build their subword intervals using exact affine signed permutations. Deleting each letter of one reduced word at each vertex gives all lower reflection edges; retain nonreduced deletion results and reverse the edges to obtain full degrees. For every zero-defect maximal base, propagate positive witnesses down Bruhat covers and independently test its actual upward products for all four descents.",
    "progress_signal": "For a rejected positive edge x→y, check whether the parallel right-reflection slice containing x and y contributes +1 to the degree change. Count such bases with no positive eligible edge. Keep the witness search independent of this diagnostic so a hit from a different slice is not discarded."
  },
  {
    "idea": "Test alternating products in the crystallographic amalgam B3 *_{A2} B3, with shared J={p,q}.",
    "why": "Set m(p,q)=3, m(a,p)=m(b,q)=4, m(a,b)=∞, and m(a,q)=m(b,p)=2. Each finite factor alone has a degree-monotone B3/A2 quotient. The two outside generators attach to opposite ends of J, however, so a mixed interval could have positive neighbors that lose p and others that lose q, with none retaining both.",
    "compute": "In each factor take its seven nonidentity minimal right-coset representatives. Form tops v1⋯vk pqp with k=2 or 3 and factors alternating; keep length-additive products of length ≤15. There are only 784 words before filtering. Build each full subword interval with integral Cartan matrices, compute reflection degrees by single-letter deletions, and search all bases having both right descents. Test for a positive z≥x by Bruhat order, not by assuming ordinary lookup in this infinite group.",
    "progress_signal": "For each zero base with a stored positive witness, record which of {p,q} each positive upward product retains. Distinguish split losses from having no ordinary positive neighbor at all. Either gives a counterexample if no product retains both; certify it with reduced words for x,z,w and the complete eligible-neighbor degree list. A null result supports the assertion only for these bounded families."
  }
]
