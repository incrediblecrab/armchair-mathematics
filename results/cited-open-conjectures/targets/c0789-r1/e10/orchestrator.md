{
  "action": "deepen",
  "reason": "Test the mixed factor indexed by {R₀,C₀} under F₃² translations alone. Its nine translates force an exact edge-difference profile before any of the 4,941 short pairs is considered. The quarter-turn obstruction did not test this family.",
  "hypothesis": {
    "idea": "A surviving short pair extends to a signable 105-factor support without quarter-turn symmetry. Enumerate the mixed orbit once, then match it against the short pairs.",
    "why": "The mixed seed contains uR₀ and uC₀ but cannot contain an R–R edge: the three translations fixing the row labels would put that edge and uR₀ together in three distinct factors. Likewise it has no C–C edge. Its remaining 14 edges therefore lie in 11 regular translation classes. Within each class, count unordered seed-edge pairs by the direction of their translation difference. Summed over classes, the counts must be exactly (1,1,2,2) for the two axes and two diagonals: each nonzero translate must share two edges with the seed, and an axial translate already shares one edge at u.",
    "compute": "Enumerate degree-two seeds with those four exact counts. For signing, translation-invariant flag bits lose no solutions here: XORing the nine translates of any solution preserves every rectangle equation because nine is odd. Thus the unique same-class pair in each axial direction must have opposite signs, while the two pair products in each diagonal direction must cancel. Match surviving mixed orbits to the 4,941 short pairs, enforcing factor intersections, point-pair multiplicities and joint XOR consistency. Extend survivors through the ten remaining long orbits. Claim a counterexample only after lifting and checking both sums and NNᵀ=15I+J−P on the explicit 242×242 matrix."
  }
}
