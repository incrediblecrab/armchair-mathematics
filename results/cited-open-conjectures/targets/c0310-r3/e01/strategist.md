[
  {
    "idea": "Test the central coefficient of an odd-shifted consecutive minor of order r = 2 mod 4.",
    "why": "Write c_n=P_{n+1,1}, S=a+b and U=ab. Already c_1 c_3-c_2^2=2S^4+4S^2 U-U^2: the negative term affects only the central monomial, whose coefficient is still 19. The same cancellation persists at higher orders. At (a,b)=(1,-1), odd moments vanish, so sorting the indices by parity makes the odd-shifted determinant minus a square when r = 2 mod 4.",
    "compute": "For r in {6,10,14} and d in {1,3,5,9}, form F=det[c_{d+i+j}] for 0<=i,j<r and put D=r(d+r-1). Pair factors h and n+1-h in (8.4) to write c_n=S^n Q_n(U/S^2). Compute det[Q_{d+i+j}(z)]=sum_j g_j z^j over the integers. The exact central coefficient of F is sum_j g_j binom(D-2j,D/2-j).",
    "progress_signal": "A negative binomial sum certifies [a^(D/2)b^(D/2)]F<0. A negative g_j or a negative evaluation at (1,-1) alone does not."
  },
  {
    "idea": "Search low-order minors with two gaps in the column list, rather than enlarging a square leading block.",
    "why": "Consecutive rows are sufficient if columns are unrestricted: the two Schur factors for arbitrary row and column lists expand by the Littlewood-Richardson rule into a nonnegative integer sum of single Schur factors. Thus any negative minor coefficient forces one at the same order with rows (0,...,r-1), but not necessarily with consecutive columns.",
    "compute": "Use r in {3,4}, I=(0,...,r-1), and J=d+(0,j_2,...,j_r) with d in {0,3,12}, j_r<=24 and at least two successive gaps greater than one. Cache f_n(t)=c_n(1,t)=product_{h=1}^n(h+(n+1-h)t), then expand the minors over Z[t], reusing cofactors for shared column prefixes.",
    "progress_signal": "Record I,J,k and the signed integer [t^k]det[f_{i+j}(t)]. By homogeneity this is exactly the coefficient of a^(D-k)b^k for D=sum(I)+sum(J), so no bivariate reconstruction is needed."
  },
  {
    "idea": "Test the first eight mixed coefficients of consecutive minors far out in the Hankel matrix.",
    "why": "At b=0 the entries c_n(1,0)=n! give a strictly positive determinant. Yet for large shift d, dividing entry (i,j) by (d+i)! d^j makes the constant matrix approach the all-ones matrix. This targets cancellation among nearly proportional rows without assuming that positivity at b=0 controls any derivative there.",
    "compute": "For d in {32,64,128,256} and r in {4,7,10}, compute det[f_{d+i+j}(t)] modulo t^9 directly from the product above. Use truncated-series Bareiss elimination with exact coefficient division. Every leading pivot has nonzero constant term: the order-m factorial determinant is product_{j=0}^{m-1} j!(d+j)!.",
    "progress_signal": "A negative coefficient at k=1,...,8 gives the certificate I=(0,...,r-1), J=(d,...,d+r-1), monomial a^(r(d+r-1)-k)b^k, and its exact integer coefficient. If none is negative, the same computation excludes the opposite eight edge coefficients by a,b symmetry, but not the interior."
  }
]
