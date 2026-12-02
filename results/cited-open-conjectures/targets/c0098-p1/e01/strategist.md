[
  {
    "idea": "The supplied Lemmas 7.2–7.3 imply that the conjecture is true, with the stronger bound p+2. The closest stress test is a centrally symmetric set A={0,±v₁,…,±vₖ}, where k=(p−1)/2.",
    "why": "This family attains p+2. At p=13 take H={1,5,8,12}, the subgroup of order four, and A={0}∪He₁∪He₂∪He₃. Its directions are exactly the three axes and [eᵢ−t eⱼ] for i<j and t∈H: 15 directions for 13 points. The frame determinant is 1. This is a sharpness example, not a counterexample.",
    "compute": "At p=7 and 11, normalize three independent antipodal pairs to ±e₁, ±e₂, ±e₃. Enumerate the remaining pairs up to sign; at p=11 this leaves only C(662,2) choices. Count the distinct projective classes [vᵢ] and [vᵢ±vⱼ], normalizing each vector by its first nonzero coordinate.",
    "progress_signal": "Record the exact minimum and a minimizing set for each prime. The p=13 example gives a positive control with a known direction list, so an implementation that reports 13 rather than 15 there is miscounting."
  },
  {
    "idea": "Test whether a nonplanar lift of the extremal planar graph f(x)=x^((p+1)/2) can preserve enough of its parallel secants.",
    "why": "The base graph has s=(p+3)/2 slopes. Every base slope contributes at least one spatial direction, and every slope that splits contributes at least one extra. A lift with at most p directions must therefore leave at least 2s−p=3 base slopes unsplit. This gives linear constraints on arbitrary heights, without guessing a height polynomial.",
    "compute": "For p=7,11,13, enumerate triples of base slopes. For each selected slope require (h(x)−h(y))/(x−y) to be constant over all pairs of that slope, and row-reduce over F_p. Enumerate nonzero kernel vectors modulo span{1,x,f} and nonzero scaling; these equivalences preserve the direction count. For each representative count all distinct pairs of divided differences (Δf/Δx,Δh/Δx).",
    "progress_signal": "Kernel dimension three eliminates a triple outright: every compatible lift is planar. A larger kernel identifies actual nonplanar lifts to count, not a counterexample by itself. A claimed hit must give the height table, a nonzero affine-frame determinant, and the complete slope-pair list."
  },
  {
    "idea": "Change the plane at infinity for a punctured projective grid, looking for a disjoint plane on which many distinct secant lines meet at the same points.",
    "why": "Changing the affine chart can merge directions that are distinct in the grid's original chart. But there is a chart-independent obstruction. Translate any nonplanar A to contain 0. Take its first nonzero moment F=M_A,r, with r≤p−2 by Lemma 7.2, and put G=∏(v·X), one factor per direction. FG vanishes on F_p³: wherever G≠0, projection onto X takes all p values exactly once, so F=0. If d=deg G≤p+1, (7.17) gives FG=det(X^[p],X,U) with deg U=r+d−p−1≤r; a negative degree already contradicts FG≠0. On each plane v·X=0, substitute X=Ys+Zt in a rational basis. The determinant becomes (Y^pZ−Z^pY)det(s,t,U), so v·X divides v·U. Lemma 7.3 now forces U=qX, contradicting FG≠0. Thus d≥p+2. For p=2,3 nonplanarity is impossible.",
    "compute": "Embed {0,1}²×{0,…,k−1} as projective points with last coordinate 1. Use (p,k)=(11,3),(13,4). Enumerate every p-point subset and every disjoint plane h=0. For each pair P,Q, normalize the intersection vector h(Q)P−h(P)Q and count distinct results. The larger run has only 560 subsets and 2,380 planes before filtering.",
    "progress_signal": "For the best chart, convert P to P/h(P) in h=1 and independently recount affine differences. A count below p+2 would conflict with the algebraic bound; only p distinct affine triples, a nonzero frame determinant, and at most p verified directions would refute the requested statement."
  }
]
