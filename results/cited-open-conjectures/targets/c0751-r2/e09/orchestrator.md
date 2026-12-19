{
  "action": "deepen",
  "reason": "At the first open size, 12, fix one projection rather than an entire planar shadow: test configurations whose first coordinates are 0 through 11. This leaves both transverse coordinates free. An extremal-slope argument gives a finite set of starting branches without assuming a grid or a known template.",
  "hypothesis": {
    "idea": "Search for a counterexample of the form p_i=(i,r_i), with r_i in R². Write v_i=r_{i+1}−r_i. The secant from i to j has slope q_ij=(v_i+⋯+v_{j−1})/(j−i), so every proposed parallelism is a rational linear constraint on the steps.",
    "why": "At a vertex v of the convex hull of the steps, an interval has mean v exactly when every step in it equals v. Thus 12−n((1,v)) is exactly the number of occurrences of v, which must be even. A spatially spanning configuration needs at least three hull vertices, so the eleven steps must contain three disjoint equal-step pairs with noncollinear values.",
    "compute": "Enumerate those pair seeds up to reversal. In each linear constraint space, group identically equal interval means. If a slope class has odd deficit, branch on equating its mean to each other mean: without such a merger its occupied-line count cannot change. Memoize row spaces and prune forced collinearity of all steps. For surviving spaces, test exact realizations at every cross-product normal. If a generic realization fails, retain specializations where another secant enters the failing normal's plane; do not discard the space on a generic test alone. Report explicit coordinates and the full count certificate for any hit, or distinguish exhausted branches from unresolved ones."
  }
}
