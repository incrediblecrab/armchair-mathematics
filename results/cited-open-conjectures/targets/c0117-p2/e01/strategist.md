[
  {
    "idea": "Test the off-diagonal family m=k+1, d=2k, n≥2k, where d is the coefficient degree. The split (k,k) can contribute a negative integer.",
    "why": "Since P_{k,k}=1 and P_{k+1,k}=k², this split contributes P_{n+1,k}−k²P_{n,k}. At k=2, n=4 it contributes 41−4·13=−11, although the full coefficient is +40. The question is whether the other splits still compensate at larger k.",
    "compute": "For 2≤k≤16 and max(18,2k)≤n≤180, compute columns 1 through 31 up to row 181 by differencing adjacent cumulative counts from Gessel’s determinant (2.4). Use primes above 400 with CRT modulus exceeding 181!. Sum all splits of degree 2k in D=P_{m−1}P_{n+1}−P_mP_n.",
    "progress_signal": "Record the centered contribution and the sum of the remaining contributions separately. Only a negative total certifies (k+1,n,2k); otherwise the scan excludes this finite family."
  },
  {
    "idea": "Look near the mode of the summed LIS distribution for nearly equal sizes: 18≤n≤45 and m∈{n−2,n−1,n}.",
    "why": "At m=n the left product has only (n+1)/n times the total mass of the right product. Thus a relative drop of more than 1/(n+1) in the normalized probability of one degree suffices for failure. This tests a shift in the bulk distribution rather than a particular negative split.",
    "compute": "Build complete rows through size 46 by Young-lattice branching: start with f(empty)=1, sum f over removable-corner predecessors, and add f(λ)² to P_{|λ|,λ₁}. Convolve the exact rows and check every degree for each pair.",
    "progress_signal": "Return (m,n,d) and both integer convolution coefficients if the left is smaller. Otherwise record the smallest left/right ratio within four degrees of the right product’s mode, avoiding the automatic equality at the top degree."
  },
  {
    "idea": "Test fixed distances below the top degree on infinite families: n=cm, d=m+n−r, c∈{1,2,4}, 2≤r≤16, m≥2r+1.",
    "why": "Write A_j(s)=P_{s,s−j}. For s≥2j every partition of j fits below the first row, and the hook-length formula makes A_j a polynomial of degree 2j. The degree-2r leading terms of the two convolutions therefore cancel. The sign of the remaining polynomial can be decided without a cutoff on m.",
    "compute": "Set A₀=1. Recover each A_j exactly from its 2j+1 values at s=2j,…,4j by summing squared hook-length dimensions of shapes (s−j,μ) over partitions μ of j. Form the polynomial Σ_{i=0}^r (A_i(m−1)A_{r−i}(cm+1)−A_i(m)A_{r−i}(cm)) and isolate its real roots exactly.",
    "progress_signal": "A negative interval containing an integer m≥2r+1 yields a witness by exact evaluation at that integer. If no such interval exists, the entire stated (c,r) family is excluded, not just the interpolation points."
  }
]
