[
  {
    "idea": "Local state equivalence gives an explicit counterexample: P = WWBBBWWWBB is primitive of length 10, but its denominator degree is at most 5.",
    "why": "Write b_i = 1 for B and 0 for W, and label an original row by its offset d_i = i-b_i. After playing offset d, the next offset e is legal exactly when e <= d+2: every surviving row gained one, and the played row's size became the new partition length. At any fixed depth, newly created ones are too small to play for sufficiently large k. The two successive blocks of P have offset lists (1,2,2,3,4) and (1,2,3,3,4), up to translation. The next block starts at 6, so entry requires playing the unique 4. Once a path returns to the old block, it cannot cross again.",
    "compute": "Let F count nonempty paths starting at the 1 of a fresh block. Enumerate distinct offset words, respecting multiplicities. A crossing path splits into a prefix ending at 4, a fresh-block path, and an optional word on unused old offsets. Both block types give F = x+2x^2+5x^3+9x^4+9x^5 + (2x^3+6x^4+9x^5)F. For each of the ten rotations, count the empty path and allow first offsets d <= 2-b_0, where b_0 is the preceding bead, excluding d_1 because that move stays on the recurrent cycle.",
    "progress_signal": "The exact certificate from summing those rotations is (1-2x^3-6x^4-9x^5)H_P = 10+7x+16x^2+10x^3-18x^4-49x^5+18x^6+6x^7. No coprimality test is needed: 5 < 10, and the unique white run of length 3 certifies primitivity."
  },
  {
    "idea": "Global cancellation can occur even when the local states are inequivalent. Take U = W^2B^4, V = W^4B^2, and the primitive length-24 necklace P = UUVV.",
    "why": "The block offset lists are (1,2,2,3,4,5) and (1,2,3,4,4,5). Their no-crossing polynomials A_U and A_V differ: their x^3 coefficients are 6 and 5. But their crossing multiplier Y is identical: reflecting offsets and reversing each of the pre-crossing and post-return words preserves legality and exchanges the blocks.",
    "compute": "Enumerate the two six-token lists to obtain Y = x^3+5x^4+13x^5+18x^6. Iterate F_j = A_j+Y F_(j+1) around UUVV. Before reduction the denominator is 1-Y^4. For every starting block the numerator is a cyclic ordering of A_U,A_U,A_V,A_V weighted by 1,Y,Y^2,Y^3.",
    "progress_signal": "Each numerator is divisible by 1+Y: each block type occurs once at an even and once at an odd position. Every rotation's series is a polynomial plus a polynomial times a fresh-block F_j, so (1-Y)(1+Y^2) is a denominator certificate of degree 18 < 24. Unlike the first example, the cancellation uses the order of four blocks, not equality of their local series."
  },
  {
    "idea": "Search for a pole lost only when the rotations are summed. Test the single-defect necklaces P = (BW)^m B for m = 2,3,5,6,8, of prime lengths 5,7,11,13,17.",
    "why": "The repeated alternating stretches give many related rotation contributions, but the unique BB prevents a shorter bead period. A pole present in an individual rotation could have zero total contribution to H_P. This is distinct from a factor already absent in every fresh-block series.",
    "compute": "Cut once per period at the missing offset immediately after the BB run; its exit offset has multiplicity one, so it cannot be crossed twice. Use a dynamic program keyed by remaining offset multiplicities and last offset to enumerate within one period. Reduce the fresh-block series to F = X/D, then compute each pruned rotation series as h_s = A_s+B_s F, taking the first cut beyond the initial legal moves. Compare gcd(D,sum_s B_s) with gcd(D,B_1,...,B_p) over Q[x].",
    "progress_signal": "A strictly larger degree for the first gcd certifies loss specifically upon summation. Report P and the exact denominator D/gcd(D,sum_s B_s), alongside an individual rotation retaining the lost factor. Equal gcds rule out this mechanism for the tested parameter."
  }
]
