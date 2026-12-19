{
  "action": "deepen",
  "reason": "Varying b₃ crosses all four predicted infinity zeros in the two-parallel-pair coextension. One polynomial comparison tests their exact multiplicities and the remaining factor, neither of which the ten cyclic shifts determine.",
  "hypothesis": {
    "idea": "The unbounded-tope determinant may vanish at a predicted infinity zero but with the wrong multiplicity. Test the logged explicit seed with b₃=t.",
    "why": "For S equal to U or the full feasible tope set, sorting by sign at 3 gives diagonal blocks A,D independent of t and off-diagonal blocks tC,tCᵀ. Thus det V[S,S] is a polynomial P_S(x) in x=t² of degree at most min(dim A,dim D). The entire slice can be checked without inverting V at a predicted zero.",
    "compute": "Use label order (1,2,3,4,5,6,7,8,1′,2′) and weights (1/2,1/3,t,1/7,1/11,1/13,1/17,1/19,1/23,1/29). Rebuild U from covectors and N/Q from flats. Compute P_U Q − P_full N, first modulo 1000000007 by interpolation to the stated determinant degree bounds, then over the rationals if it vanishes modulo the prime. If nonzero, select an integer t where the discrepancy, P_full and Q are all nonzero; record the reconstructible chirotope, infinity label, weights and exact values or unit-denominator residues. If zero over the rationals, report equality on this slice only."
  }
}
