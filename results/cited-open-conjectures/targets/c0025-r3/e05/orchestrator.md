{
  "action": "team",
  "reason": "The equality case and both 2/7 examples occur at small field sizes. Three untested classical actions have the same useful benchmark: on three letters the Weyl-group derangement proportion is 1/3, close enough to justify computing the finite-field corrections.",
  "hypothesis": {
    "idea": "Test PSp₆(q) on nondegenerate symplectic planes, PSU₃(q) on nonsingular lines, and PΩ₈⁺(q) on unordered orthogonal decompositions into two nondegenerate 4-spaces. In the last family, treat each orbit separately.",
    "why": "The relevant triples are the three symplectic coordinate planes, the three unitary coordinate lines, and the three pairings of four hyperbolic planes. The S₃ calculation is a search heuristic, not a bound: a Weyl-group fixed point need not give a rational summand of the required type.",
    "compute": "Start with q=2,3,4,5, skipping nonsimple groups and actions already covered by marks. For each orbit use its coset permutation character, or fuse its stabilizer classes into the simple group. Sum 1/|C_G(g)| over exactly the missing classes and compare by cross multiplication with 89/325. For the orthogonal action use the setwise stabilizer: an element swapping the two summands fixes the decomposition."
  }
}
