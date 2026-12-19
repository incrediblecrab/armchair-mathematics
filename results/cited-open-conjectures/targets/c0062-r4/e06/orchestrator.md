{
  "action": "deepen",
  "reason": "The evidence favors positivity. A factorization at equal dominance prefixes could rule out whole classes in every degree and focus the search on pairs that can actually be smallest counterexamples.",
  "hypothesis": {
    "idea": "A smallest counterexample must have ℓ(λ)<ℓ(μ) and strictly positive prefix gaps at every i<ℓ(μ). Pad λ to length ℓ(μ), split both partitions wherever their prefix sums agree, and in each block subtract its last λ-part from every part of both shapes. The normalized coefficient should equal the product of the reduced block coefficients times ∏[k aλ(s)+lλ(s)+1]_t over the removed λ-cells.",
    "why": "At an equal prefix of length i, scale the first i variables by z and take the highest power of z. The Macdonald difference operator there separates into two block operators, predicting a product for the monic Macdonald leading term and, by specialization, for Hall–Littlewood. Full columns in each block then cancel as determinant powers. Every retained cell lies to the right of all lower blocks, so its original arm and leg are unchanged; the remaining normalized hook factors are positive.",
    "compute": "Prove the leading-term identity at generic q,t and use triangular basis comparison to verify the coefficient factorization. Then enumerate only the unreduced pairs satisfying the two necessary conditions, in increasing size, starting with degrees not fully certified in the log. Test all k by exact division and breakpoint polynomials. If a sign test is inconclusive, evaluate the full coefficient at an admissible integer (k,d); independently verify any negative by direct basis conversion."
  }
}
