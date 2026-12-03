{
  "action": "deepen",
  "reason": "Test fully symmetric cubic marks at m=2. This is the first unsettled mark sector where three marks can occupy a zero-residue column: that placement costs two level increments, and the first operator that can delete all three marks is D_{q,(1,3)}, of order four. The settled hook and quadratic sectors cannot detect this interaction.",
  "hypothesis": {
    "idea": "A triple collision causes a formal rank increase in a mixed-parity G(2,n) block of bidegree (Σr_j+2B−3,3). Start with n=5 and r=(0,0,0,1,1), then cover the remaining mixed profiles for n=4,5 up to permutation.",
    "why": "The search is finite. For fixed mark counts t_j summing to three, shift b_j by δ_j=max(0,ceil((t_j−r_j)/2)). At q=0, pure deletions on the shifted levels give the ordinary S_n harmonic equations, so B≤binom(n,2)+Σδ_j≤binom(n,2)+3 whenever the classical kernel is nonzero.",
    "compute": "Index divided-power columns by Σb_j=B, Σt_j=3, with x-exponent r_j+2b_j−t_j≥0. Stack every positive order (2k−s,s), 0≤s≤min(3,2k). A feasible deletion in column j sends (b,t) to (b−k e_j,t−s e_j) with coefficient 1+q(r_j+2(b_j−k)). Screen at integer q modulo a prime. For any apparent jump, certify the full classical rank r by a pivot and matching rational kernel, then exhibit an (r+1)-minor nonzero modulo the prime at the specified q. For ties with nonzero classical kernel, use the pencil lift test rather than treating sampled equality as proof."
  }
}
