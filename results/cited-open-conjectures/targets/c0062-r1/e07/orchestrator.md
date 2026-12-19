{
  "action": "deepen",
  "reason": "The existing Pieri numerators can test every degree for every k at size ≤10. This closes the gap between the certified rays, including d=hk and d=hk±1, without sampling more slopes.",
  "hypothesis": {
    "idea": "For each of the 1,581 strictly dominated pairs, test whether the coefficient is nonnegative on entire integer chambers in (k,d).",
    "why": "Let L=deg_t B and write d=hk+r, 0≤r<k. For k>L, all terms with q-index i<h are active, none with i>h are active, and at i=h exactly those with t-index j≤r are active. Thus only the offsets r<L need individual treatment.",
    "compute": "Check 1≤k≤L by exact polynomial division. For k>L and each h through deg_q B, substitute into the logged binomial sum: for fixed r<L use k=L+1+u; for r≥L use r=L+u and k=r+1+v. In both cases the variables range independently over nonnegative integers. Compute exact forward differences at the origin through total order n−1; nonnegative Newton coefficients certify the whole chamber. Verify the fully activated tail vanishes identically. If a Newton coefficient is negative, subdivide or evaluate the chamber polynomial at integer points: only a negative value counts. Recompute any such (λ,μ,k,d) independently by (4.2)."
  }
}
