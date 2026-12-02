{
  "action": "deepen",
  "reason": "Target a genuinely mixed-prime group at the tight boundary M=D(G). An exact pairing argument eliminates all but two parity profiles before search, without assuming sparse support or a particular construction.",
  "hypothesis": {
    "idea": "Test G=C₂⊕C₂ₘ⊕C₂ₘ for odd m, starting with m=3. Here n=2m and the known Davenport constant is 4m, so a sequence of length 8m−1 with no 4m-term zero sum would refute the conjecture at k=2.",
    "why": "Write G=C₂³⊕Cₘ² and pair terms with identical binary labels. If at most three of the eight labels have odd multiplicity, there are at least 4m−2 disjoint pairs. Since s₂ₘ(Cₘ²)=4m−2, some 2m pair sums vanish in Cₘ²; their 4m terms also vanish in C₂³. Thus a witness must have exactly five or seven odd binary multiplicities, and every maximal pairing must avoid a 2m-term zero sum among its pair sums.",
    "compute": "For m=3, enumerate the surviving binary multiplicity profiles of length 23 up to affine symmetry. For each, search for C₃² labels: whenever a 12-index subset sums to zero in both components, constrain its ternary sum to be nonzero and resume. Use pairings to find violations cheaply, but certify any survivor by the full indexed coefficient [z¹²[0]]∏ᵢ(1+z[gᵢ]). Report the explicit sequence if that coefficient is zero; distinguish exhausted profiles from timeouts."
  }
}
