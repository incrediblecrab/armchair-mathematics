{
  "action": "team",
  "reason": "The two ways the formula can fail need different certificates: one integral suffices for an excess, but a deficit requires controlling every integral at the chosen genus.",
  "hypothesis": {
    "idea": "Test three possibilities in parallel: a deficit where the predicted exponent first increases, an excess in the all-2 family, and an excess from a higher prime power in a DVV recursion divisor.",
    "why": "The dimension condition gives a complete finite search for deficits: the multiset of parts a_i−1 must partition 3g−3. For excesses, targeted families can reach beyond the genera where partition enumeration is practical. A recursion divisor is only a search signal; its prime factors may cancel.",
    "compute": "1. Enumerate partitions of 3g−3 for successive small genera, evaluate by exact DVV recursion, and compare the denominator LCM with the prediction, prioritizing (p−1) dividing 2g. 2. Test ⟨τ₂^(3g−3)⟩ at larger genera using the Painlevé I recurrence with the marked-point factorial restored. 3. Test ⟨τ_d τ₂^(3g−2−d)⟩ with 2d+1=p² and d≤3g−2. For any excess, report g, p, the tuple, and the valuation of the reduced rational; for a deficit, retain the exhaustive partition certificate."
  }
}
