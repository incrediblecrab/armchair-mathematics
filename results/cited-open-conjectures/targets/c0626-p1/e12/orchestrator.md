{
  "action": "deepen",
  "reason": "The seven independent doubles give 105 necessary tests in dimension four for the remaining fifteen-odd case in C₃⁷. Each test is an exact integer equation, and all 105 constrain the same sixteen singletons. This is stronger than testing the 23 coset profiles separately.",
  "hypothesis": {
    "idea": "No admissible singleton set W fails all 105 tests. In the zero-total sequence T, leave one doubled point unpaired and match the other six into three pairs (a,b). Quotient by their three independent differences a−b, obtaining Q≅C₃⁴. Remove the twelve terms in those pairs, leaving R of length 18. An avoider requires that R have no partition into two nine-term parts with equal sums in Q.",
    "why": "For each matched pair, split its four copies two per side. Putting aa, ab, or bb on the first side makes the difference of the two side sums range over the entire line spanned by a−b. Thus any equal-sum partition of R in Q lifts to an equal-sum 15–15 partition of T. Since T has total zero and multiplication by two is invertible, both halves sum to zero.",
    "compute": "For each matching and each of the 40 hyperplane directions h of Q, compute b_h, the number of indexed nine-subsets of R whose h-sum equals h(ΣR)/2. This is a binomial sum from the three coset counts. A nonzero discrepancy lies in 13 hyperplanes and zero lies in all 40, so the exact number of balanced nine-subsets is (Σ_h b_h−13·binom(18,9))/27. Impose its vanishing for all matchings using shared integral singleton occupancies, the cap and total-sum constraints, and the 23 remaining profiles. For any survivor, delete the marked zero and compute the original indexed N₁₅ directly; only explicit coordinates with N₁₅=0 certify a counterexample."
  }
}
