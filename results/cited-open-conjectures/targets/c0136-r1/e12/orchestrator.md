{
  "action": "deepen",
  "reason": "The genus-51 handle test failed because a join canceled it. Test profiles where every join coefficient is divisible by 5 before the DVV division by 30. Then a single lower-genus calculation can force a counterexample among an explicit list of genus-51 integrals.",
  "hypothesis": {
    "idea": "At (g,p)=(51,5), search profiles I=⟨τ₂∏τ_d^{m_d}⟩ with ∑m_d(d−1)=149 and 5 dividing m_d(2d+1)(2d+3) for every d. Start with at most three insertions above 2, so the handle reduces to the completed genus-50 layers.",
    "why": "Writing J_d for the join that replaces the distinguished τ₂ and one τ_d by τ_{d+1}, DVV gives H+S=30I−2∑m_d(2d+1)(2d+3)J_d, with H the handle and S the ordered stable separating sum. If I and every J_d have denominator exponent at most 25, then ν₅(H+S)≥−24. Thus ν₅(H+S)≤−25 forces an excess, without assuming the handle survives cancellation.",
    "compute": "Enumerate the indicated profiles; the coefficient filter is d≡1,2 mod 5 or 5∣m_d. Compute H+S jointly by string reduction and lower-genus recursion, including split multiplicities. For any profile with ν₅(H+S)≤−25, evaluate I and its distinct J_d by KdV and report the first explicit integral with its exact denominator valuation and scaled unit residue."
  }
}
