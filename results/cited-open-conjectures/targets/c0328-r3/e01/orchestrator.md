{
  "action": "team",
  "reason": "A counterexample search reduces to one exact sign test. By symmetry take a≤b≤c. The case a=b gives zero, and a=1 subtracts 1 from every coefficient, preserving unimodality and nonnegativity. Only a=2,3 with a<b need testing.",
  "hypothesis": {
    "idea": "Look for a degree k where the coefficient of the b×c Gaussian polynomial grows less than that of the a×d polynomial.",
    "why": "Both polynomials are symmetric about bc/2. Their difference D has constant coefficient zero, so it is nonnegative and unimodal exactly when [q^k](1−q)D≥0 for every 1≤k≤⌊bc/2⌋. One negative integer is a complete certificate.",
    "compute": "In parallel: (1) scan a=2,3, a<b≤c, a dividing bc, and bc≤1200 using exact q-Pascal recurrence; (2) analyze b=a+1 near the midpoint by extracting coefficients directly from the product formula, retaining parity and residue classes; (3) check Zanello’s theorem for exceptions or a distinction between positivity and unimodality. For any hit, report (a,b,c,d), k, and the coefficients at k−1 and k in each Gaussian polynomial."
  }
}
