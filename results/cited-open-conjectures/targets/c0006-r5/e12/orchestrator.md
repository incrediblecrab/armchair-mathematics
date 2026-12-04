{
  "action": "deepen",
  "reason": "At (7,7), a fixed 37-vertex middle admits an exact two-end extension test with only 39 cases. It covers both matching branches without guessing a cover or fixing the middle to the reported witness.",
  "hypothesis": {
    "idea": "Search for an avoiding middle M that extends to x<M<y. Seed the search with the 38-vertex witness minus each vertex, and with the 39-vertex near-witness minus every pair that hits both known blue AP₇ copies.",
    "why": "Let F be the maxima of blue right-starting AP₆ copies in M, and D the minima of blue left-starting AP₅ copies. A blue AP₇ using x but not y starts at x and then visits a vertex of F, so make exactly xF red. A blue AP₇ using y starts i,y,h followed by the rest of an AP₅ with minimum h∈D. These rules allow all unforced endpoint edges to be blue without losing any feasible extension.",
    "compute": "If xy is blue, make exactly yD red among the y-to-middle edges. If xy is red, enumerate the first blue neighbour b of y in M, including b=∞ for none. Make the red neighbours of y exactly Y={v∈M:v<b}∪{h∈D:h>b}. In the blue-xy case set Y=D. Reject if a red increasing 6-vertex path in M has both ends in F or both ends in Y. For red xy also reject if a red increasing 5-vertex path starts in F and ends in Y. These tests are necessary and sufficient. If the seeds fail, vary M while minimizing the number of conflicting path endpoint pairs. Verify any survivor by emitting its colouring and counting both forbidden graphs over all 15,380,937 septuples."
  }
}
