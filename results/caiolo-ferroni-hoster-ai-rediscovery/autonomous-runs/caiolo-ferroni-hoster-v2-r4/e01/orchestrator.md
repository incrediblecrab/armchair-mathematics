{
  "action": "swarm",
  "reason": "There is no candidate yet. An exact recurrence lets the first round test several structurally different families without enumerating every interval Möbius function.",
  "hypothesis": {
    "idea": "Search ranks 5 and higher in parallel: truncations of direct sums of unequal uniform matroids, sparse paving matroids from explicit designs, and graphic matroids formed by gluing dense graphs along a vertex or edge.",
    "why": "Rank 5 is the first rank where the reciprocal polynomial reduces to a quadratic in y=x+1/x, so a negative discriminant can certify failure. The three families vary flat counts in different ways while permitting explicit witnesses.",
    "compute": "For each flat s, set h_s=H*_{s,top}, d=r(top)-r(s), and [j]_x=1+x+...+x^(j-1). Compute downward by h_s=(-x)^d-sum_{w>s}(-1)^k[k+1]_x h_w, where k=r(w)-r(s); group flats by symmetry with exact multiplicities. This follows by multiplying the defining inverse equation on the left by (zeta^rev)^sgn. Screen h_bottom by exact Sturm counts after removing repeated factors. For any failure, record the matroid parameters and independently recompute the polynomial by the original Möbius convolution."
  }
}
