{
  "action": "team",
  "reason": "The first uncovered second-row length is 9. Test that boundary exhaustively, while separately testing whether a gap in a four-row shape or a larger interval outside the certified range produces a negative linear coefficient.",
  "hypothesis": {
    "idea": "Split into three searches: (1) all connected cores (10,9,ν)/μ with at least five occupied rows, under arbitrary first-row extension L; (2) four-row shapes (a,b,c,d)/(m) with b−c>1 or c−d>1; (3) finite intervals in staircases of widths 10 upward for which both the shape and its antidiagonal reflection escape the known certificates.",
    "why": "The first search controls an unbounded parameter exactly. The second isolates the gaps excluded by the four-row telescoping result. The third can reach larger second rows without paying for a symbolic extension at every core; reflection reverses the cell poset and preserves the filling polynomial by entry complementation.",
    "compute": "For (1), prioritize ν₁≥6 and compute the extension polynomial P(L) from the refined chain counts. If its coefficients have mixed signs, isolate its nonnegative real roots and test the integer ranges where P is negative. For (2), retain independent c,d in the corner-column telescope and check the resulting H against strict-chain counts. For (3), fix μ and iterate Z−I on its indicator to obtain C_k for all outer endpoints together. For any hit, report explicit λ,μ, the full C_k vector, and the negative integer Σ_k (−1)^(k−1)C_k·lcm(1,…,d)/k, where d is the cell count."
  }
}
