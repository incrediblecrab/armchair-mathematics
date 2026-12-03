{
  "action": "deepen",
  "reason": "The previous searches tested mixed rows and unequal residues separately. The block with both features is small enough for an exact rank comparison, and the earlier equal-residue results give a useful choice of degrees.",
  "hypothesis": {
    "idea": "For G(2,4) with two rows and column residues (0,0,1,1), a classical harmonic in a mixed bidegree may fail to lift to formal q.",
    "why": "In divided powers, lowering to a column of total degree t has coefficient 1+qt. The two residue classes have different coefficients at the same quotient level, while distinct lowering directions can reach the same target. Neither prior search tested that combination.",
    "compute": "Search positive bidegrees (a,b) with a≥b and a+b=8,10,12, prioritizing those nearest balance. Include total degree 12 because the quotient level K=(a+b−2)/2 is then 5, matching the earlier equal-residue degree-10 test. Split by the four characters of the residue stabilizer S2×S2. Compute each classical rank r exactly over Q using lowering orders 2,4,6,8; skip blocks of zero nullity. For the others, test orders 2,4 at q=1,2 modulo 65537. If a rank exceeds r, record the bidegree, character, basis convention, and row and column indices of a nonzero (r+1)-minor with its determinant residue. This certifies a formal rank jump; matching sampled ranks do not certify equality."
  }
}
