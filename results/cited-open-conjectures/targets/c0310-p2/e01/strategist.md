[
  {
    "idea": "Look for a negative shoulder coefficient in a 2-by-2 minor with large, nearby column indices.",
    "why": "Write f_n(t)=P_{n+1,1}(t,1). The normalized coefficients of f_n form a probability distribution with variance V_n=((n+1)-1/(n+1))/6, directly from the linear factors. In Q=f_m f_{n+1}-f_{m+1}f_n with m<n, both products have the same mean, but the subtracted product has larger variance. For fixed n-m their total-mass ratio tends to one, making the coefficients away from the center worth comparing.",
    "compute": "Cache f_j(t)=product_{h=1}^j(j+1-h+h*t) in Z[t]. For 12<=m<=128 and n-m in {1,2,4,8,16}, subtract the two products exactly and scan through degree floor((m+n+1)/2); symmetry covers the rest.",
    "progress_signal": "A negative integer [t^k]Q certifies I=(0,1), J=(m,n), monomial a^k b^(m+n+1-k). A clean scan excludes the entire stated grid, not just selected parameter values."
  },
  {
    "idea": "Test the first eight mixed coefficients of high-order consecutive minors, where the pure coefficient is known exactly.",
    "why": "For H(r,s)=det[f_{s+i+j}(t)] with 0<=i,j<r, the constant term is product_{j=0}^{r-1} j!(s+j)!, since f_n(0)=n!. This positive value does not determine the signs of its perturbations. Sokal's (6.13) also puts a negative coefficient one step from an edge, although it is a production-matrix minor and is not itself a certificate.",
    "compute": "Work modulo t^9. Start with H(0,s)=1 and H(1,s)=f_s. Use H(r,s)H(r-2,s+2)=H(r-1,s)H(r-1,s+2)-H(r-1,s+1)^2, dividing series exactly over Q; the divisor has nonzero constant term. Test 12<=r<=40 and s in {0,1,4,12}.",
    "progress_signal": "A negative coefficient at k=1,...,8 gives rows 0,...,r-1, columns s,...,s+r-1 and monomial a^k b^(r(s+r-1)-k). The factorial constant term checks the indexing at every recursion step."
  },
  {
    "idea": "Search the full coefficient arrays of minors with two isolated columns beyond a consecutive block.",
    "why": "There is a reason to put the gaps on one side: the Schur alternant identity and Littlewood–Richardson rule express every Hankel minor as a nonnegative integer combination of minors with consecutive rows starting at zero. Thus any failure has a consecutive-row witness, but its columns need not be consecutive. Two isolated columns test shapes missed by a scan of shifted contiguous blocks.",
    "compute": "Take r in {4,6,8,10}, I=(0,...,r-1), J=(0,...,r-3,L,M), with L in {r,r+4,r+12}, M-L in {2,7,16}, and M>=12. Expand along the last two columns, caching the complementary (r-2)-row minors of the fixed block once per r. Scan every coefficient in Z[t], including the middle degrees.",
    "progress_signal": "For D=sum(I)+sum(J), report I,J,k and the exact negative integer [t^k]det[f_{i+j}], which by homogeneity is the coefficient of a^k b^(D-k). Positive results exclude these two-gap shapes only; the reduction does not bound the number of gaps a witness might need."
  }
]
