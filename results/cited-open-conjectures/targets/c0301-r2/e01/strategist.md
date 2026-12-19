[
  {
    "idea": "Test two rank-four boundary conditions with identical products: U=(k-3,3,0,0,0) and V=(k-2,1,0,0,1), for k≥3.",
    "why": "For both tuples, the twelve theta exponents before taking complements are exactly [1,1,2,2,3,4,4,5,6,7,8,9]. Thus the conjecture predicts equal counts in every degree, although reversing the seven rows does not exchange U and V.",
    "compute": "For k=3,4,6, enumerate parity-allowed frequency arrays through weight 20, testing each under both boundaries. Compute the maximum path sum ending at each cell by adding its frequency to the maximum over its valid predecessors at columns i-1 and i+1. Columns -1 through 26 suffice: a seven-row path touching a nonzero cell travels at most six columns from it.",
    "progress_signal": "At the first degree N where the two counts differ, expand their common product modulo q^(N+1) to identify a specific failing tuple. Different admissible arrays alone do not count; their degree totals must be compared."
  },
  {
    "idea": "Look for a late discrepancy in rank two when a theta residue equals its own complement. Test (k0,k1,k2)=(1,5,1),(2,3,2),(3,1,3).",
    "why": "All three have modulus 18 and a theta factor at residue 9. Its two progressions coincide, leaving a net numerator factor (1-q^d) at every d≡9 mod 18 even after denominator cancellation. The other theta residue varies across the three tests.",
    "compute": "Compute through degree 180 by a transfer over outer-row frequencies (a,b) at size 2s, starting at (k0,k2). For the next outer pair (A,B) and middle frequency u at size 2s+1, the exact path test is u+max(a,A)+max(b,B)≤7: the two outer vertices can be chosen independently. Weight the transition by q^((2s+1)u+(2s+2)(A+B)), padding with zeros beyond the cutoff. Compare with direct integer product expansion modulo q^181.",
    "progress_signal": "Record the first unequal degree and both integer coefficients. Agreement through 180 tests ten full periods; the doubled residue itself is not a counterexample."
  },
  {
    "idea": "Test level two with separated interior boundary units: set k_a=k_b=1 and all other labels zero for (n,a,b)=(8,2,6),(10,2,7),(12,2,9).",
    "why": "At row a+b, a path through both boundary units can reach size b-a-1, forbidding even a singleton there. At size b-a+1 in the same row, a path can reach neither unit, so an isolated double is admissible. This gives a sharp interaction to test that is absent at level one.",
    "compute": "Enumerate level-one arrays separately for charges a and b. Form all entrywise sums of combined weight at most 24 and deduplicate by positive frequencies. This is exhaustive: in any admissible level-two array, let h be the maximum path sum ending at a cell of frequency f. Assign its units the ranks h-f+1 through h. Each rank occurs at most once per path, and the path visiting the entire boundary forces the two charges to have ranks 1 and 2 respectively. Conversely, every sum of the two level-one arrays is admissible.",
    "progress_signal": "Check the forbidden singleton and allowed double first. Then compare the deduplicated counts, not the number of decompositions, with the theta product modulo q^25. A certificate is a specific (n,a,b,N) and unequal integer coefficients."
  }
]
