[
  {
    "idea": "A diagonal failure near the peak of the LIS convolution: m=n=r with 18≤r≤45, just beyond the paper's verified range.",
    "why": "At x=1, the ratio of the two products is only (r+1)/r. Near the peak, where adjacent LIS lengths have comparable counts, the total can increase even if an individual coefficient decreases.",
    "compute": "Generate partitions through size 46. Set f(empty)=1 and compute f(lambda) by summing f over distinct shapes obtained by removing a corner. By RSK, P_{s,k} is the sum of f(lambda)^2 over shapes of size s with first row k. For each r, compute every coefficient of P_{r-1}P_{r+1}-P_r^2 by integer convolution; checking all degrees costs little once the rows are available.",
    "progress_signal": "For a negative coefficient, report (r,r,d) and both integer convolution totals at degree d. If none is negative, the entire diagonal block is excluded, not just its peaks."
  },
  {
    "idea": "A low-degree failure at large indices: test d=2k for 3≤k≤6 and 60≤m≤n≤180.",
    "why": "For fixed LIS length k, P_{s,k} has exponential growth rate k². In the equal split (k,k), transferring one unit from m to n therefore cancels the leading exponential factor. The sign can depend on finite-size curvature and on unequal splits; testing off-diagonal pairs measures both effects.",
    "compute": "Only LIS lengths through 2k-1≤11 contribute. Use Gessel's determinants through series degree 362 for widths 1 through 11. For speed, work modulo primes greater than 362, multiply the degree-2s coefficient by (s!)² modulo each prime, and reconstruct u_j(s) once the prime product exceeds 181!. Difference successive widths to get exact P_{s,j}, then compute the two degree-2k convolutions over the integers.",
    "progress_signal": "Record the equal-split contribution separately from the sum of the unequal splits. Only a negative total certifies (m,n,2k); a negative equal-split term offset by the others identifies cancellation, not a counterexample."
  },
  {
    "idea": "An upper-edge failure where the shorter permutation loses an admissible tableau shape: take degree d=m+n-h with 2≤h≤12, h+1≤m≤2h, and n≥2h.",
    "why": "At defect i below the top degree, the shapes are (s-i,lambda) with lambda a partition of i and lambda_1≤s-i. Shortening m can remove a shape exactly at this cutoff. On the longer side the cutoff is inactive, making it possible to test every n on each proposed ray.",
    "compute": "Let A(s,i)=P_{s,s-i} and compute it by summing squared hook-length dimensions over those shapes. The target coefficient is C(n)=sum_{i=0}^h (A(m-1,i)A(n+1,h-i)-A(m,i)A(n,h-i)). For s≥2i each relevant tableau dimension is a polynomial in s of degree i by the hook formula, so C has degree at most 2h for n≥2h. Interpolate it exactly at n=2h,...,4h. Nonnegative forward differences at 2h exclude the whole ray; otherwise isolate the real roots and test an integer in each negative interval that contains one.",
    "progress_signal": "Recompute any negative C(n) directly from the hook sums and report (m,n,m+n-h) and its signed integer value. If no negative interval contains an admissible integer, that excludes the ray for arbitrarily large n."
  }
]
