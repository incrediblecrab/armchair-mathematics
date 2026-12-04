{
  "action": "extremes",
  "reason": "At slack n−p−q=4 there is an infinite near-tie: for p=2k and q=k, the two best even splits differ by exactly two sets, independently of k. This regime also permits an exact search over all families, rather than another test restricted to block types.",
  "hypothesis": {
    "idea": "Test (n,p,q)=(3k+4,2k,k), starting at k=2. A nonproduct family could beat the benchmark by retaining the flexibility of the balanced-slack construction while gaining at least three sets.",
    "why": "The one-factor formula gives the product maximum M=1+(2k+4)+binom(2k+4,2)=2k²+9k+11, attained by putting all four slack coordinates on the intersection side. Splitting the slack 2+2 gives (2k+3)(k+3)=M−2. The small gap identifies a target; it is not itself evidence of a counterexample.",
    "compute": "Use simultaneous left-shifting, which preserves size and both constraints. Every occupied rank r of a shifted family contains [r]. Thus each rank-r member S differs from [r] by at most min(r−p,p+4−r) swaps: intersection with [r] gives the first bound and union gives the second. Enumerate these candidates for p≤r≤p+4; at most two swaps are needed. Join pairs violating either original inequality and search for an independent set of size M+1, increasing k while tractable. This candidate restriction loses no optimum. For any hit, export the actual subsets and independently recompute cardinality, minimum intersection, and maximum union, including self-pairs; record an infeasibility result only for the specific k solved."
  }
}
