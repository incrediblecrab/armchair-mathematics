{
  "action": "deepen",
  "reason": "The three-slice bound uses a common output subgroup K. Test whether that symmetry is forced by collision avoidance or whether changing K permits all twelve slices. This can be decided for the eight known packet types without assuming their output labels agree.",
  "hypothesis": {
    "idea": "A twelve-slice four-pin patch exists using independent input and output relabelings of the eight five-pin packets.",
    "why": "For distinct preimage slices, deleting label 11 from a center difference lowers its transposition length by exactly one. Thus a forbidden difference becomes a single transposition in S11. Compatibility of two relabeled packets reduces to the exact test qP_a r ∩ T11 P_b = ∅, which depends only on HqH and KrK.",
    "compute": "Tabulate that test for all packet pairs and double-coset pairs with qr odd, including r outside the normalizer of K. If none of those new pairs survive, the three-slice bound extends to independent output relabelings. Otherwise normalize one anchor and search for twelve mutually compatible slices using consistent relabelings, not independently chosen table entries. For any witness, verify 1,995,840 distinct even centers, 239,500,800 distinct T16 products, and exactly 1,512 centers in every seven-image fiber refining the four pins. Even a passing patch is not a counterexample without a full 14!-center certificate."
  }
}
