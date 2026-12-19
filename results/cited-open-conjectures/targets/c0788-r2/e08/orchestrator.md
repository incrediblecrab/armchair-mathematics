{
  "action": "deepen",
  "reason": "At n=8 the earlier search covered only swap-symmetric sets. An unrestricted search at size 17 can exclude whole families of lifts with a single exchange of two points, then decide the remaining lifts by linear algebra over F₂.",
  "hypothesis": {
    "idea": "Test whether any 17-point set in C₈² with a nonpositive direction score admits a lift with no eight-point zero sum.",
    "why": "The 12 direction scores sum to 384N, so every counterexample has a direction of score at most zero. Fix that direction as height and group points by (y,r), where r=x mod 4. A doubled fibre contains both (r,y) and (r+4,y). If an eight-point selection cancels height mod 8 and horizontal residue mod 4 and uses exactly one point of a doubled fibre, exchanging it for its mate makes one of the two selections sum to zero. This excludes the refinement regardless of all singleton lift choices.",
    "compute": "Enumerate height profiles up to y↦uy+t for odd u, retaining 48P₈−12P₄−3P₂−binom(17,8)≤0, including equality. Refine each row into four residue counts in {0,1,2}. Enumerate size-eight occupancies k with Σky=0 mod 8 and R=Σkr divisible by 4. Reject on the doubled-fibre exchange above. Otherwise, for each such occupancy let d count its fully selected doubled fibres and impose Σbᵢ=1−d−R/4 mod 2 over its selected singleton fibres, where xᵢ=rᵢ+4bᵢ. These equations are necessary and sufficient. Prune inconsistent prefixes; for any consistent complete refinement, reconstruct the 17 coordinates and independently count all 24,310 eight-subsets to certify N=0."
  }
}
