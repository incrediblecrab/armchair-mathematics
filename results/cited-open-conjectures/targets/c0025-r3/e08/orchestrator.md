{
  "action": "team",
  "reason": "The evidence favors the inequality, but three small-field embeddings admit exact tests without a character-table library. In each case the stabilizer is a symmetric group or comes from a Weyl group, so its conjugacy classes are accessible independently of the much larger ambient group.",
  "hypothesis": {
    "idea": "Test three coset actions in parallel: Sp₈(2)/S₁₀, Ω₇(3)/Sp₆(2), and PΩ₈⁺(3)/Ω₈⁺(2).",
    "why": "The first stabilizer acts on the even-weight binary vectors of length 10 modulo the all-ones vector. The other two are the images of the derived Weyl groups of E₇ and E₈ on their root lattices modulo 3, taking the projective image for E₈. These constructions give explicit matrices for testing which ambient classes meet the stabilizer.",
    "compute": "For each H-class representative h, compute |C_G(h)|. First sum 1/|C_G(h)| without deduplicating: if the sum is at most 236/325, the action is ruled out because fusion can only decrease the fixed-point proportion. Otherwise resolve G-conjugacy exactly, accounting for splitting in Ω and identification of opposite lifts in the projective group. A counterexample requires the deduplicated sum to exceed 236/325; certify it with the distinct class representatives and their ambient centralizer orders."
  }
}
