[
  {
    "idea": "Test three overlapping path violations at n=5 with boundary (t,t,t,t,t,t+1), for t=3,4. The proposed product predicts an exact zero at the weight of their overlap.",
    "why": "Let X_j denote a size-1 part in row 2j and Y_j a size-2 part in row 2j+1. For j=1,2,3, the monomial X_j^t Y_j X_{j+1}^t violates a path bound by one: the path skips two boundary labels t and collects 2t+1 instead. The three monomials have least common multiple of weight D=4t+6. Divide the generating function F by the unrestricted coloured-partition series U. With T=t+1, the product for F/U has modulus 12T; its factor degrees are 0 or ±1 modulo T, and every nonmultiple is at least 3T−1. Two nonmultiples already exceed D, so the predicted coefficient at D=4T+2 is zero.",
    "compute": "At cutoffs D=18,22 respectively, enumerate each path meeting columns 1 through D, allowing eight zero columns beyond D. If its boundary labels sum to B, generate the monomials of weight at most D placing exactly k−B+1 parts on its positive vertices. Retain the divisibility-minimal generators. Compute F/U by inclusion–exclusion, merging equal least common multiples and discarding weights above D.",
    "progress_signal": "A nonzero signed total at degree 18 or 22 refutes the explicit formula. Include all generators, not just the three displayed ones: cancellation with other overlaps is precisely what the product predicts."
  },
  {
    "idea": "Test whether the negative Euler exponent at the midpoint of modulus 18 persists through eight occurrences for the rank-two boundaries (1,5,1), (2,3,2), and (3,1,3).",
    "why": "All three have k=7. Their second theta argument is q^9, so its two progressions coincide. At every degree 9 modulo 18 the numerator contributes two factors and the denominator only one: the prediction is e_9=e_27=...=e_135=−1 in the convention F=∏(1−q^r)^(−e_r). The negative sign is not itself a contradiction.",
    "compute": "Use the proved rank-two recurrences (4.8) and (4.9) modulo q^136, independently of the product. At z=q^136 every series is 1 to this precision. Descend through z=q^(2j) to j=0: at each step use (4.9) for middle label zero, then (4.8) in increasing middle label. Extract Euler exponents from the resulting integer coefficients by successively stripping factors.",
    "progress_signal": "Any midpoint exponent other than −1 refutes the displayed formula. Two consecutive midpoint exponents that differ for the same boundary also refute Primc’s weaker period-18 claim; report their indices and exact values."
  },
  {
    "idea": "Look for a parity mismatch at n=6 with palindromic boundary (1,0,1,1,1,0,1), using only arrays fixed by row reversal.",
    "why": "Nonfixed arrays occur in equal-weight pairs. In a fixed array the middle row is row 6 and carries odd parts, so odd-degree tests are not automatically vacuous. For a middle vertex i, let h_i be the largest path sum on rows 1–5 ending adjacent to i. The maximum full path sum through i is exactly 2h_i+f_i^(6): a maximizing half-path can be reflected to attain it.",
    "compute": "Through degree 44, enumerate rows 1–5 with their positive-part weights doubled. For each half-array enforce 2h_i+f_i^(6)≤5, including the prescribed middle boundary f_−1^(6)=1 and zero padding through column 54. At each positive middle vertex independently sum the allowed multiplicities. Accumulate modulo 2 and compare with a separate expansion of the modulus-22 product over the same field.",
    "progress_signal": "The first degree with opposite coefficient parities is an exact certificate against the explicit formula: give the degree, the fixed-array parity, and the product parity. It does not by itself rule out a different period-22 product."
  }
]
