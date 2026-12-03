{
  "action": "deepen",
  "reason": "The missing step is control of all t-layers at once. The specialization at q=1 gives a way to bound the large-k search without assuming the signed layers are monotone. Start with the forced-root pair (8,7,3) → (3^6), where only the first two layers have been certified.",
  "hypothesis": {
    "idea": "For this pair, all possible negative coefficients can be confined to an explicitly computable finite range of k.",
    "why": "Let F=[s_λ]J_μ(q,t). Verify the q=1 specialization F(1,t)=c∏(1−t^b), where b=leg+1 over all cells and c=[s_λ]e_{μ′}>0. For d/k→x, the leading term of the normalized coefficient divided by k^17 is then c times the convolution of the interval indicators [0,b], evaluated at x. This is strictly positive for 0<x<31. Reciprocity puts the midpoint at d/k=15.5+17/k, so the entire range from d=k to the midpoint stays away from both zeros for large k.",
    "compute": "Compute F exactly. Write d=jk+h, 0≤h<k. For k>deg_q F, each term q^a t^i contributes its coefficient times binom(d−ki−a+17,17) when d≥ki+a, and zero otherwise; only i=j requires splitting the h-range at a. On each resulting interval, map h affinely to [0,1] and express the exact polynomial in the Bernstein basis. Raise the basis degree until every leading k-coefficient is positive, then use exact univariate root bounds to certify a cutoff. Check d<k directly from F(q,0) and scan the remaining finite k through the midpoint. Independently verify any negative entry by (2.1), (1.1), and SSYT conversion."
  }
}
