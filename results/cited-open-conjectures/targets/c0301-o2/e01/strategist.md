[
  {
    "idea": "Test a rank-four collision: the product predicts identical counts for A=(k-2,2,0,0,0) and B=(k-1,0,0,1,0), although their boundary arrays are not reversals.",
    "why": "For both tuples the twelve theta arguments have exactly the same exponent multiset: 1,1,2,2,3,3,4,4,5,6,7,8. Thus a difference between the two partition counts would expose a symmetry imposed by the product but absent from admissibility.",
    "compute": "For k=2,3,4,5, enumerate both sets of frequency arrays through weight 24. Include the nonzero boundary vertices. The maximum path sum is the maximum weight of a chain of occupied vertices: (c,i) can precede (d,j) exactly when d>c and |i-j|<=d-c, since parity is automatic. Prune as soon as a chain exceeds k.",
    "progress_signal": "At the first degree where A and B differ, expand their common product to that degree and report the specific tuple, degree, path count and product coefficient that disagree. This refutes the explicit formula, not necessarily Primc's periodicity claim."
  },
  {
    "idea": "Look for a late failure of period 16 at n=2, k=6, without assuming the proposed theta factors.",
    "why": "The three-row array admits a small exact transfer matrix, so all boundary triples can be tested across twelve periods. Unlike a mismatch with one proposed product, a failure of Euler-exponent periodicity rules out every product of the stated modulus.",
    "compute": "Start the outer-row pair at (a,b)=(k0,k2) at size zero. From the pair at size 2t to (a',b') at size 2t+2, sum over middle multiplicities u>=0 satisfying u+max(a,a')+max(b,b')<=6, with weight q^((2t+1)u+(2t+2)(a'+b')). The path through size -1 already sums to 6. Compute each series F through degree 192. Starting with R=F, extract e_r=[q^r]R and replace R by R(1-q^r)^e_r in increasing r.",
    "progress_signal": "Report a boundary triple, r, the exact coefficient prefix, and unequal e_r and e_(r+16). Uniqueness of the Euler exponents makes this a certificate against Primc's original claim as well. If the exponents repeat, still compare the first period with the displayed product; agreement through 192 is evidence, not proof."
  },
  {
    "idea": "Test whether overlapping path restrictions break the independent multiplicity-cap prediction for (k0,...,kn)=(1,2,...,2,1), k=2n.",
    "why": "Here the modulus and every theta exponent are triple their k=0 values. Cancelling the zero-level numerator gives the explicit RHS product over allowed cells of (1+q^i+q^(2i)): each cell independently has cap two. The actual sets already differ at weight six. Three size-2 parts in row 1 are admissible because a path visiting them loses boundary weight 1+2. Conversely, two size-2 parts in row 1 and two size-1 parts in row 2 obey the caps but give a path of weight k+1.",
    "compute": "For n=3,4 through degree 20 and n=5,6 through degree 14, count both set differences by total weight: admissible arrays violating a cap, and capped arrays violating a path. Test paths with the boundary labels included. Focus on degrees 12 and above, where two weight-six configurations can occur together.",
    "progress_signal": "Unequal set-difference counts at the same weight give the exact signed discrepancy between the two coefficients. Report n, the degree and both counts. A single array on only one side, such as either weight-six example, is not a counterexample."
  }
]
