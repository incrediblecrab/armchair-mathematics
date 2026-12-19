{
  "action": "deepen",
  "reason": "The equality example makes ²F₄(q) the natural family to finish. A single maximal-torus calculation can test every maximal stabilizer at q=8 and may exclude whole stabilizer families for q≥8, without character-table fusions.",
  "hypothesis": {
    "idea": "Test whether any maximal coset action of ²F₄(q), q=2^(2m+1)≥8, falls below 89/325. Start with the Suzuki parabolic, then reuse the torus data for the nonparabolic stabilizers.",
    "why": "For the Suzuki parabolic P, both q²−q+1 and q⁴−q²+1 are coprime to |P|=q¹²(q−1)²(q²+1). Thus every nonidentity element of the torus of the first order and of the two tori whose orders factor the second certifies derangements, even when the element is not regular.",
    "compute": "Verify the three twisted Weyl centralizer orders are 6,12,12. At q=8 the torus orders are 57,37,109; prove each is increasing thereafter. If verified, torus averaging gives δ≥(1/6+1/12+1/12)(1−1/37)=12/37>89/325 for P throughout. For each remaining maximal H, use all torus types: if T=∏C_d and e=exp(H), its fraction with order not dividing e is 1−∏(gcd(d,e)/d). Sum with twisted Weyl weights. For any subtotal below threshold, compute actual class intersection with H before claiming a counterexample."
  }
}
