{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. The central band is worth testing with a stronger certificate: one inequality could establish positivity across the whole band without checking each residue class separately.",
  "hypothesis": {
    "idea": "Take d=2m−1, ℓ=m−1, h_t=g_t−g_{t−1}, and V_s=Σ_{r≤s} max(0,C_{r−1}−2C_r+C_{r+1}), extending coefficients by zero at negative indices. The exact lower bound d·u_k ≥ h_{k+ℓ}−ℓ(ℓ+1)V_{k+ℓ−1}/2 should certify central positivity for large m.",
    "why": "The length-d blocks centered at k−jd for j≥0 partition all indices through k+ℓ, so their C sums telescope to h_{k+ℓ}. Within each block, its sum minus d times its center value is a weighted sum of centered second differences of C, with weights between zero and ℓ(ℓ+1)/2. The blocks are disjoint, giving the bound.",
    "compute": "For n=1,…,80 and I=[T−floor(σ),T], compute the exact margin 2 min_{k∈I} h_{k+ℓ}−ℓ(ℓ+1)V_{T+ℓ−1}. A positive margin certifies u_k>0 throughout I. Record which n pass and how far the certified interval extends left. Where the bound fails, check u_k and then p_k exactly; a negative bound alone is not a counterexample."
  }
}
