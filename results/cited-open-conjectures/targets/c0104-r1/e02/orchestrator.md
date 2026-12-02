{
  "action": "extremes",
  "reason": "The lowest x-layer was positive for the tested regular gaps, but that does not control the next two layers when the row and column gaps occur at different positions. Those layers admit a cheap exact test even at higher orders.",
  "hypothesis": {
    "idea": "Look for a negative coefficient one or two x-degrees above the minimum, or at a-degree one or two, in asymmetric gapped minors without P_0.",
    "why": "At x-degree r+1 or r+2, determinant terms distribute the excess degree among entries in different ways. Positivity at degree r does not settle those cancellations.",
    "compute": "For 0≤i,j<r, take I_i=i+u·1_{i≥k} and J_j=s+j+v·1_{j≥l}. Start with r=4,…,8, s∈{1,3}, u,v∈{1,3,8}, and distinct interior gap positions 1≤k,l<r. Set Q_n=P_n(x;a,1)/x and compute det[Q_{I_i+J_j}] by division-free arithmetic modulo the monomial x^3 a^3. This retains both thin bands: every coefficient [x^d a^p] with d≤2 or p≤2 is exact. With S=sum(I)+sum(J), a negative value certifies [x^(r+d) a^p b^(S-r-d-p)] of the original minor. Recompute the first negative independently from (8.1) before reporting it."
  }
}
