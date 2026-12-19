[
  {
    "idea": "A seven-point cap whose 21 secants fall into seven parallel triples. This is an exact small-field test, although the argument in the third entry rules out counterexamples for every prime.",
    "why": "If no three points are collinear, pairs determining the same direction are disjoint. At p=7 each direction therefore accounts for at most three pairs. A counterexample must attain that maximum in every direction.",
    "compute": "Fix the affine frame 0,e₁,e₂,e₃ and enumerate all three-point subsets of the remaining 339 points of F₇³. Reject a collinear triple or an eighth direction. Normalize each pair difference by dividing by its first nonzero coordinate modulo 7.",
    "progress_signal": "A hit would give seven explicit points and seven normalized directions, each of multiplicity three. The frame determinant is 1. Exhaustion covers every nonplanar seven-point cap up to affine equivalence."
  },
  {
    "idea": "A nonplanar height lift (t,f(t),h(t)) of the planar graph f(t)=t^((p+1)/2), for p=11 or 13.",
    "why": "The planar graph determines only (p+3)/2 slopes. Raising points can split a planar slope into several spatial directions, but a total of at most p requires at least three planar slopes to remain unsplit.",
    "compute": "For each triple of planar slopes m, solve h(s)−h(t)=c_m(s−t) over F_p for every pair of slope m, using one unknown c_m per chosen slope. Enumerate the resulting heights modulo span{1,t,f} and nonzero scaling; these operations preserve the direction count. Skip the zero quotient class, which gives precisely the planar lifts.",
    "progress_signal": "For each remaining height, count the distinct triples (1,(f(s)−f(t))/(s−t),(h(s)−h(t))/(s−t)) over all s≠t. A hit must retain the height table and at most p such triples. Exhausting the slope triples tests every height, not just polynomial ansätze of bounded degree."
  },
  {
    "idea": "A projective configuration whose secants acquire unusually few directions under a change of plane at infinity.",
    "why": "Placing a secant concurrence point at infinity merges several directions at once. For example, for fixed i the three lines joining [eᵢ+eⱼ] to [eᵢ−eⱼ], with j≠i, all pass through [eᵢ].",
    "compute": "In PG(3,11) use the 12 points [eᵢ±eⱼ], i<j. In PG(3,23) augment that construction by the four [eᵢ] and eight [1:±1:±1:±1]. Delete one point in every possible way. For each projective linear form λ nonzero on every retained point, count [λ(v)w−λ(w)v] over all pairs. These are exactly the directions in the chart λ=1; representatives v/λ(v) recover the affine object.",
    "progress_signal": "In fact no chart or other family can hit: the paper’s lemmas imply |D|≥p+2. Translate a nonplanar A to contain 0. Take its first nonzero moment F=M_{A,r}, with r≤p−2 by Lemma 7.2, and put G=∏_{[v]∈D}(v·X). Wherever G(u)≠0, the p values a·u are distinct, so F(u)=∑_{t∈F_p}tʳ=0. Thus FG vanishes on PG(2,p). By (7.17), FG=det(X^[p],X,U) with U homogeneous of degree r+|D|−p−1; a negative degree already contradicts FG≠0. On each plane v·X=0, X and its coordinatewise pth power generically span that plane, so the determinant identity forces v·X to divide v·U. If |D|≤p+1, then deg U≤r and Lemma 7.3 forces U=qX. The determinant would be identically zero, contradicting FG≠0."
  }
]
