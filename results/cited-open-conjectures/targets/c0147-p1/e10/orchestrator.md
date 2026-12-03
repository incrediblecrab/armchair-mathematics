{
  "action": "deepen",
  "reason": "The persistent k=2 zeros have a structural explanation that also gives a faster search at larger rank. Test just beyond the vanishing boundary, where opposite-sign terms first survive, rather than extending the low-degree window.",
  "hypothesis": {
    "idea": "For μ=(s+r,s,…,s) of length v at k=2, Schur extraction reduces to a signed perfect-matching sum on β_i=λ_i+2v−i, padding λ to 2v parts. A pair is admissible only if β_i+β_j≥s+2v−1.",
    "why": "In the alphabet (y₁,qy₁,…,y_v,qy_v), the Schur alternant denominator cancels the finite Macdonald constant-term weight up to a monomial and scalar. Each pair leaves exponent β_i+β_j−(2v−1), which must be at least s because P_μ=(∏y_i)^s P_(r). For the persistent family, β=(4m+5,2m+4,2m+3,m+2,1,0) and the threshold is 2m+6. Both 0 and 1 can pair only with 4m+5, so no perfect matching exists. This predicts identical vanishing, not merely a long initial gap.",
    "compute": "Derive and check the exact Pfaffian formula: for i<j use entry (q^β_j−q^β_i)[β_i+β_j−s−2v+2] on admissible pairs and zero otherwise. Call its Pfaffian W_λ. Normalize by W_μ: the predicted N₂ is (W_λ/W_μ) times ∏_{c∈μ}[arm(c)+2(leg(c)+1)]. Check against direct orthogonalization on small shapes, then scan v=3,…,7 for targets just inside the matching boundary with surviving matchings of both signs. Test the exactly divided polynomial, not the Pfaffian alone; independently recover any negative coefficient using (2.1), (1.1), and SSYT conversion."
  }
}
