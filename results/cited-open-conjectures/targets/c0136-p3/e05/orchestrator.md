{
  "action": "deepen",
  "reason": "The first KdV equation gives a second filter independent of the τ₂ reduction. At (g,p)=(22,7), a counterexample with the fewest marks can occur at only four mark counts. Since exponent 7 is already attained, this search decides the case either way.",
  "hypothesis": {
    "idea": "Once all lower genera satisfy the conjectured upper bound at p, a minimum-mark excess in genus g requires 2g+n−1 ≡ 0 mod p.",
    "why": "Let F_{g,n} be the labelled intersection polynomial and S=Σxᵢ. Applying dilaton and string to the left side of the first KdV equation F₀₁=F₀₀²/2+F₀₀₀₀/12 gives (2g+n−1)S F_{g,n}. On the right, the genus-drop term is bounded; positive-genus splits are bounded because q_h+q_{g−h}≤q_g; and any genus-g factor has fewer marks. String and dilaton handle exponents 0 and 1. Multiplication by S preserves the minimum coefficient valuation, since reduction modulo p is a polynomial domain. Thus a p-adic unit 2g+n−1 rules out a first excess.",
    "compute": "At (22,7), combine n≡6 mod 7 with the established τ₂ reduction: enumerate partitions of 63 into parts ≥2 of lengths 6, 13, 20, and 27. Add 1 to each part and evaluate by exact DVV. Report a reduced fraction if its denominator is divisible by 7⁸; otherwise report counts by length, which certify ν₇(D₂₂)=7 with the known witness. In the latter case the same argument applies at (23,7): use weight 66 and lengths 4, 11, 18, 25, and 32."
  }
}
