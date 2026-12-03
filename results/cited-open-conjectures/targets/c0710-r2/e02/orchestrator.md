{
  "action": "deepen",
  "reason": "A 13-square window of span at most 56 must contain a pair of squares at most four indices apart. Factoring their difference makes it possible to search every residue and translate for each tested step without scanning a full root period.",
  "hypothesis": {
    "idea": "Test exhaustively whether any positive step q ≤ 10^6 admits 13 squares in 57 terms, without restricting q to multiples of 24.",
    "why": "The 12 successive index gaps sum to at most 56. At least one gap is ≤4, since 12·5 = 60. At least four gaps are ≤5, since even three gaps of 1 and nine of 6 sum to 57. These give two necessary filters that cannot discard a witness.",
    "compute": "For each q and d = 1,…,5, enumerate same-parity factor pairs bc = dq with b < c. They give every positive root pair u = (c−b)/2, v = (c+b)/2 separated by d indices. Group pairs by r = u² mod q and record their index endpoints in r + iq. Test every 57-term window containing a d ≤ 4 pair and at least four distinct recorded pairs. Count squares by exact integer square roots. For a hit, report (a,q,57) and the square indices and roots against Q(57;24,1) = 12; otherwise report the completed q range as a finite exclusion."
  }
}
