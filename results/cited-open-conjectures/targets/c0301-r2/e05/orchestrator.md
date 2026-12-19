{
  "action": "deepen",
  "reason": "Rank 4, level 8 is the first case with positive endpoints and three distinct positive interior charges: 8 = 1+1+2+3+1. The earlier rank-4 scans did not reach this regime.",
  "hypothesis": {
    "idea": "Test whether the order of three unequal interior charges causes a coefficient mismatch for a boundary (1,a,b,c,1), where (a,b,c) permutes (1,2,3).",
    "why": "The six boundaries keep the level and product modulus fixed while varying which charges are adjacent. Agreement at lower levels does not test all three charge values interacting in one array.",
    "compute": "For each boundary, compare every coefficient through degree 96, four periods of M=24. Count arrays by diagonal transfer: at vertex (r,i), add its frequency to the larger valid predecessor score from (r−1,i±1), starting row 1 at its frequency. Reject scores above 8; include boundary labels in scores but not weight. Expand the product independently, counting residue 12 twice whenever a theta exponent is 12. At the first mismatch, exhaustively enumerate arrays of exactly that weight and check paths directly before reporting the boundary, degree, and two coefficients."
  }
}
