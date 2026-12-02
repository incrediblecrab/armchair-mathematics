[
  {
    "idea": "Test whether the first collision is at order 21 between trees with different collections of branches at their centroids.",
    "why": "The evidence through order 20 favors the conjecture, but comparisons that fix a branch inventory can miss such a pair. Every order-21 tree has a unique centroid, so this hypothesis can be tested exhaustively without generating duplicate leaf extensions.",
    "compute": "Generate the 1,205 rooted tree types of orders 1–10. Enumerate each unordered multiset of these types of total order 20 and join its roots to one new vertex. The branch-size bound makes that vertex the centroid. Cache the rooted messages and hash S_T(3) modulo 998244353 globally, not separately by branch sizes. Evaluate S_T(243) on ties.",
    "progress_signal": "Exactly 2,144,505 centroid codes checks coverage. No double tie excludes all of order 21. For a survivor here or below, report distinct canonical unrooted codes and the common integer polynomial D_n S_T, where D_n is the product of 1−q^j for j=1,…,n; modular agreement alone is not a certificate."
  },
  {
    "idea": "Look for six-leaf trees whose unequal cut counts cancel by a specific degree-seven identity, rather than requiring the cut counts to match.",
    "why": "Write p_j for a component of size j in signed edge inclusion–exclusion. Substituting p_j=1/(1−q^j) annihilates K=(3p_1^4+p_2^2)p_3−4p_1^3p_2^2. Thus three different component partitions can cancel exactly even when their signed multiplicities differ.",
    "compute": "Use both six-leaf trivalent skeletons: their four internal vertices induce a path or a claw. Independently give each of the nine edges length 1, 2 or 3; this is only 2·3^9 assignments before deduplication. Keep orders n≥21. Compute the coefficient vector V_T of p_(n−7) in the signed cut polynomial: for each connected (n−7)-vertex set W, add (−1)^(n−8) times the cut polynomial of its seven-vertex complement. Bucket by n and V_T modulo integer multiples of K, comparing across both skeletons.",
    "progress_signal": "A pair with V_T−V_T′=cK for nonzero c exhibits the proposed cancellation exactly. Then test the full stable specializations at 3 and 243 and certify any survivor. A tie only in this seven-vertex calculation is not a counterexample."
  },
  {
    "idea": "Search for a collision in which the trees have the same number of minimum-weight colorings but differ in how many of those colorings use three colors.",
    "why": "Stable specialization forgets the number of colors used. There is an explicit leading-coefficient control: let A be a rooted cherry and let B(a,b) have a root with a leaf children and b copies of A as children. A top root with five leaves, three A's and two B(3,2)'s gives a 35-vertex tree with a unique minimizer of weight 14 using four colors. Replacing the five leaves and three A's by two leaves and four A's gives the same order, weight and count, now using three colors.",
    "compute": "Enumerate top roots with 0–6 leaves, 0–5 copies of A and an unordered multiset of 1–3 gadgets B(a,b), with 1≤a≤5 and 1≤b≤3 independently. This gives 34,230 descriptions before deduplication. Use root-color minimum-cost/count DP with colors 0,…,maximum degree; a vertex using a larger color could be recolored downward. Also count minimizers attained on palette 0,1,2. Within each common order, minimum weight and total minimizer count, compare trees with different three-color-palette counts.",
    "progress_signal": "The order-35 control checks that the search detects a trade between color counts, not merely a long prefix of zero coefficients. Look for trades that also agree at subsequent weights and at both full modular evaluations before computing the integer certificate."
  }
]
