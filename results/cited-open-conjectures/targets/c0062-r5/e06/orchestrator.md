{
  "action": "extremes",
  "reason": "The evidence favors positivity. The lower edge at large k is still a useful place to look for failure: there the first nonzero q-layer can be tested exactly, without later layers masking its sign or a search over k.",
  "hypothesis": {
    "idea": "Test mixed three-row sources λ=(3h,2h,h), h=4,…,9, against strictly dominated targets μ of length at most four. These give sizes 24–54 outside the exhaustive census and differ from the rectangular sources already tested.",
    "why": "Write A(q,t)=⟨J_λ(q,t),Q′_μ(t)⟩ and let a be its least nonzero q-exponent. For every s≥0 and k>s, the coefficient at degree ka+s is exactly [t^s]([q^a]A)/(1−t)^{|λ|}. Thus a negative value gives an explicit k=max(2,s+1); a negative coefficient of the numerator alone does not.",
    "compute": "Use four-variable Macdonald branching, multiply by the integral-form factor, and invert the unitriangular Hall–Littlewood monomial matrix, all with exact q-truncation. Extend the truncation until the first nonzero layer B(t) is found; do not treat an unresolved zero as vanishing. Test s<deg B directly. For s≥deg B the coefficient is a polynomial in s by binomial convolution, so check its sign on integers by exact root isolation. Verify any negative hit independently by direct specialized Pieri extraction at the indicated k and degree."
  }
}
