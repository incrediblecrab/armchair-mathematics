[
  {
    "idea": "Reduce P to a uniform finite statement: for each doubling bound λ, one dimension k and distortion D suffice for all finite λ-doubling subsets.",
    "why": "For fixed k,D, normalize a=1 and pin one image point at zero. Each other image point lies in a compact Euclidean ball, so the finite intersection property gives a global embedding. Conversely, finite obstructions for increasing k,D can be combined into one subset of ℓ₂.",
    "compute": "First prove that finite subsets of a λ-doubling set are λ²-doubling: cover twice, then recenter each occupied quarter-radius ball. For the converse, put the nth finite obstruction at height tₙ=4⁻ⁿ on a fresh axis, with diameter at most tₙ/16 and one point on the axis. Adjoin zero.",
    "progress_signal": "The glued set has doubling bound max(λ,3). A radius-r ball meeting two pieces, counting zero as a piece, meets only heights below 8r/3 by vertical separation. Heights at most r/4 fit in one half-radius ball about zero; at most two higher levels remain, each of diameter less than r/2."
  },
  {
    "idea": "Prove the positive direction for sets whose components under chains of steps shorter than r have diameter at most Ar, uniformly in r.",
    "why": "At scales differing by a factor of four, these components form a tree. Distinct children are r-separated inside a parent of diameter at most 4Ar, so doubling bounds the number of children. The same finite set of coordinate vectors can be reused at every node and depth.",
    "compute": "Start with a finite tree. Label siblings by distinct standard basis vectors and encode a leaf by summing its labels weighted by their scales. If two leaves first split at scale r, their leading difference has norm √2·r, while all later differences together have norm at most √2·r/3.",
    "progress_signal": "The first-split estimate and r ≤ dist(x,y) ≤ 4Ar give distortion at most 8A, independent of depth, in dimension bounded only by λ,A. This proves a subclass result without assuming that doubling alone controls chains."
  },
  {
    "idea": "Test a negative construction using iterated forks in fresh orthogonal directions, measuring obstruction to arbitrary maps rather than just projections.",
    "why": "A fork introduces a new direction without adding branches at the old endpoints. An anchored Gram determinant can certify that even a nonlinear embedding cannot discard that direction at a specified distortion.",
    "compute": "Start with a unit segment. On each level-j edge retain the two outer quarters and connect the quarter points by two paths through the midpoint displaced by ±4^(−j−1) in a fresh coordinate. At depth two, four vertices are similar to {0,(4,4,0),(4,−4,0),(2,2,1)}. For D=101/100, bound their image Gram entries using d² ≤ d′² ≤ D²d². Independently compute doubling covers at depths one and two from the exact squared distances.",
    "progress_signal": "For the displayed points in order, the Gram bounds give |g₁₂|,|g₂₃|<1 and |g₁₃|<33/2; with the diagonal bounds these force det G>0, excluding dimension two at this distortion. The remaining counterexample test is whether the obstruction grows with depth for fixed target dimension while the doubling bound stays uniform."
  }
]
