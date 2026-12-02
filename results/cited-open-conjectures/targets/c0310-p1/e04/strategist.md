[
  {
    "idea": "Test two unequal gaps at fixed rank, shift, and degree. Take I=(0,...,12) and J=48+({0,...,15} minus {u,u+1,21-2u}), for u in {4,5,6,8,9,10}.",
    "why": "The existing evidence favors positivity, but these six minors combine two stresses previously tested separately: a dense rank-13 block far from the origin and column gaps of sizes 2 and 3. Every minor has degree 800, so moving the gaps does not change the coefficient range.",
    "compute": "Set f_n(q)=P_{n+1,1}(q,1) from (8.4). On each 1024-point modular interpolation grid, row-reduce the common 13-by-16 matrix [f_{48+i+j}] once per node and extract all six maximal minors from that reduction. Reconstruct signed coefficients by CRT with modulus product greater than 2·13!·76^800.",
    "progress_signal": "Check k=0,...,400; palindromy covers the rest. For any negative, report (u,J,k) and independently recompute the integer [q^k]det[f_{i+j}] from the defining products. It is exactly the coefficient of a^k b^(800-k)."
  },
  {
    "idea": "Test two pairs of adjacent columns at widely different scales: I=(0,1,2,3,4), J=(0,m,m+1,m²,m²+1), for m in {16,24,32}.",
    "why": "Each pair creates a separate cancellation. For rows u<v and columns x,x+1, write T=f_{x+u}f_{x+v+1}-f_{x+u+1}f_{x+v}. At q=0, T is exactly (v-u)/(x+v+1) times its first product. Thus both pairs undergo strong cancellation, at different rates, without shifting the whole minor.",
    "compute": "Build the required f_n by integer polynomial product trees. Expand along the two column pairs: there are only 30 signed products, each consisting of one f_i, one T at x=m, and one T at x=m². Scan every ordinary coefficient of the resulting degree-(2m²+2m+12) polynomial.",
    "progress_signal": "Check the T polynomials as well as the final sum: a negative coefficient of T is itself a valid rank-2 witness with rows (u,v) and columns (x,x+1). For either rank, retain the two index lists, exponent, and exact negative integer; a negative signed summand alone does not count."
  },
  {
    "idea": "Look near the coefficient edge at growing rank: test solid minors H[r,s]=det[f_{s+i+j}] for r in {24,30,36}, s in {0,1}, and ceil(r/2) ≤ k ≤ r.",
    "why": "This probes degrees growing with rank but still far below the midpoint, unlike a fixed six-coefficient tail. Cancellation is already severe at the edge: H[r,0](0) divided by the identity-permutation term is exactly the product of 1/binom(2i,i) for i=0,...,r-1. The positive factorial determinant settles k=0, not this growing range.",
    "compute": "Work modulo q^37 over the integers. Start with H[0,s]=1 and H[1,s]=f_s. Use H[r+1,s]H[r-1,s+2]=H[r,s]H[r,s+2]-H[r,s+1]^2. Recover the quotient coefficient by coefficient by exact integer division by H[r-1,s+2](0)>0. The whole grid needs only f_0 through f_71.",
    "progress_signal": "Inspect the quotient coefficients themselves. Recompute any negative by direct truncated determinant elimination and report (r,s,k,value). If all are nonnegative, this rules out the specified growing edge ranges, not higher ranks or the untested interiors."
  }
]
