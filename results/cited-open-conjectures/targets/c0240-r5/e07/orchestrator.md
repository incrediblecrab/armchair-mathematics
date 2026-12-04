{
  "action": "synth",
  "reason": "The existing binary certificates at lengths 13, 14 and 15 imply bounds at 26, 28 and 30 by a two-point fibre construction. Combined with the logged odd cases, this moves the first possible counterexample to n=31 without a separate search at each even modulus.",
  "hypothesis": {
    "idea": "Lift certificates from Z/m to Z/(2m) by separating occupied fibres from doubly occupied fibres. For a mask B, let U be its projection modulo m and V the residues where both lifts belong to B. Take certifying columns a_j for U and c_j for V. Assign columns (a_j,0) and (a_j,c_j) to j and j+m, respectively.",
    "why": "On B+t, add the two columns in each double fibre to obtain (0,c_j) for j in V+t. These form a basis of the lower block. One remaining column per occupied fibre projects to a_j for j in U+t, a basis of the upper block. Thus the rank is |U|+|V|=|B| for every shift, even when translation swaps the two lifts.",
    "compute": "Record the lift against the exhaustive base certificates, then spend the search budget at n=31. Screen affine classes by the full mean and minimum-witness tail bounds, testing complement orientations separately. For survivors, try binary certificates and branch on realizable minimum signatures. Report a counterexample only with maximal omissions, a covering shift for every pair including self-pairs, and an exact downset count greater than 2^(31−|B|)."
  }
}
