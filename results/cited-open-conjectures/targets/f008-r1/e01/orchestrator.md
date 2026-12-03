{
  "action": "deepen",
  "reason": "An explicit rank-5 candidate gives a strict failure: after removing a common positive factor, its three consecutive coefficients are 81, 25, 8, and 25² < 81·8.",
  "hypothesis": {
    "idea": "Use the octagon seed (a,b,c,d,f)=(p04,p13,p14,p46,p06) and the cluster monomial p27·p35^24. The diagonals 27 and 35 are nested, hence compatible. Fix the Laurent exponents of (a,b,d,f) at (-8,7,-16,7) and vary the exponent of c through -9,-8,-7.",
    "why": "With boundary edges set to 1, Ptolemy gives p27=U/(abcf) and p35=V/(acd), where U=(a+d)(1+c+ab)+fc(1+c) and V=d+abd+ac+fc. The common denominator of the product is a^25 b c^25 d^24 f, so the proposed row is exactly the coefficient of a^17 b^8 d^8 f^8 in U·V^24 at c-degrees 16,17,18.",
    "compute": "Independently verify the Ptolemy formulas and extract those three coefficients. Writing M=24!/(8!)^3, at degree 16 the terms a and a²b of U contribute M and 8M; at degree 17 the terms ac, abd, fc contribute M, 8M/9, 8M/9; at degree 18 only fc² contributes, giving 8M/9. Thus the exact row is (M/9)·(81,25,8), violating Definition 3.1 at c-exponent -8 since 625 < 648."
  }
}
