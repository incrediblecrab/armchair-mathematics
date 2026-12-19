{
  "action": "extremes",
  "reason": "The census favors positivity, but it stops at size 12 and k=4. The first overlap of two q-layers tests larger shapes and arbitrarily large k without computing the full transition matrix at each k. It also distinguishes a negative contribution from a negative coefficient of the stated polynomial.",
  "hypothesis": {
    "idea": "Test staircase sources λ=(m,m−1,…,1) for m=5,6,7 against every strictly dominated μ with |λ|−|λ∩μ| equal to 2 or 3. Look for a sign failure where the second q-layer first contributes.",
    "why": "Write N=[P_μ(t)]J_λ(q,t), let i be its least q-exponent, and set H_j=([q^j]N)/(1−t)^|λ|. For 0≤r<k, the exact coefficient at degree (i+1)k+r is [t^(k+r)]H_i+[t^r]H_(i+1). No higher layer can change its sign.",
    "compute": "Recover the first two layers by q-truncated orthogonalization using the Gram entries ⟨P_α[(1−q)X;t],P_β[X;t]⟩_t and the integral-form diagonal. For each 0≤r≤2|λ|, test every k>r: once k+r reaches the numerator degree of H_i, its coefficient is a polynomial in k, so an exact root bound reduces the tail to a finite sign check. Verify any negative sum independently by (4.2) at the explicit (λ,μ,k,d)."
  }
}
