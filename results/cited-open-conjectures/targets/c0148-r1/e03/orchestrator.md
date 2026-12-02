{
  "action": "deepen",
  "reason": "At μ=(4,3,2) and k=−1, all three first-column cells satisfy arm=leg+1. Thus three factors in (1.1) vanish simultaneously. This rules out the leading Schur coefficient but does not determine the lower ones. Size nine is small enough to test every lower coefficient exactly.",
  "hypothesis": {
    "idea": "Test whether this three-row resonance produces a negative Laurent coefficient below μ=(4,3,2), starting at m=−k=1.",
    "why": "Unlike a test at q=1, the full Schur expansion detects a negative coefficient even when positive coefficients outweigh it. A generic computation of J before specialization avoids treating a pole of P as a zero of J.",
    "compute": "Recover the Schur coefficients of J exactly by monic Gram–Schmidt with the Macdonald scalar product at q=2,…,12 and t=2,…,18, multiplying by (1.1) before interpolating. This 11-by-17 grid suffices: inversion fixes P, so polynomiality of J bounds its bidegree by (Σ arm, Σ(leg+1))=(10,16). First divide each specialized numerator q^16[s_λ]J(q,q^−1) by (q−1)^9 and inspect every coefficient. If none is negative, reuse the arrays for m=2,…,10 and the complete block test for m>10, retaining the odd-size minus sign. Independently verify any negative at explicit (m,λ,d) by signed-row transfer, Vandermonde extraction and exact division; a negative Newton difference alone does not count."
  }
}
