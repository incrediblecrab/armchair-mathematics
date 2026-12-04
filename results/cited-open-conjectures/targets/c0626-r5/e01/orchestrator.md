{
  "action": "swarm",
  "reason": "A single sequence of length N = kn + D(G) - 1 avoiding a kn-term zero-sum, at any k ≥ ceil(D(G)/n), refutes the conjecture. Start with p-groups, where D(G) is exact, and test both coding-theoretic and direct constructions.",
  "hypothesis": {
    "idea": "For G = C₂ʳ, a counterexample is equivalent to a binary linear code of length N = 2k + r and dimension 2k with no word of weight 2k.",
    "why": "Use the sequence as the columns of an r × N parity-check matrix. Its kernel words index exactly the zero-sum subsequences, including choices among repeated columns. If the matrix has rank below r, its kernel still contains a dimension-2k subcode. Conversely, a parity-check matrix of any such subcode supplies the sequence, and D(C₂ʳ) = r + 1.",
    "compute": "Search the tight ranks r = 2k - 1 and 2k - 2 for k = 3, 5, 6 first. In parallel, test structured codes via direct sums and shortening, and search small mixed-exponent 2-groups such as C₄³ (D = 10, k = 3, N = 21) by column multiplicities. Verify any hit from its explicit columns gᵢ by computing [y^(kn) X⁰] ∏ᵢ(1 + y X^(gᵢ)) in ℤ[G][y]; the required coefficient is exactly zero."
  }
}
