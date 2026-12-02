[
  {
    "idea": "Test the lowest possible x-degree of shifted minors, where a single negative coefficient of a cumulant minor would suffice.",
    "why": "Every positive-index entry contributes at least one x. Thus the x^r coefficient of an order-r shifted minor uses only the linear term of each entry. Theorem 8.5 guarantees nonnegative values at fixed shapes, not nonnegative coefficients in a and b.",
    "compute": "For r=5,...,9, s=0,...,4 and e=1,2, take rows I=(0,...,r-1) and columns J=(s+1+ej) for j=0,...,r-1. From (8.1) form C_n(t)=product_{h=1}^n(ht+n+1-h). Compute H(t)=det[C_{s+i+ej}(t)] over Z[t] by fraction-free elimination. Put T=rs+(1+e)r(r-1)/2. By homogeneity, [t^p]H is exactly [x^r a^p b^(T-p)] of the original minor.",
    "progress_signal": "The control r=2,s=0,e=1 gives H=t^2+3t+1. Any negative coefficient in the search gives the certificate (I,J,r,p,T-p,value); symmetry also requires coefficients p and T-p to agree."
  },
  {
    "idea": "Look near the highest x-degrees of consecutive minors at arbitrarily large index shifts, without imposing a shift cutoff.",
    "why": "At x=1 and a=b=0 the matrix has rank one, so high-x coefficients involve cancellations. At fixed total shape degree d, their dependence on the shift is polynomial: a degree-j coefficient of P_n(1;a,b) has degree at most 2j in n by Newton identities and power sums.",
    "compute": "Take I=(0,...,r-1), J=(s,...,s+r-1), with r=3,4,5 and s>=1. For d=binom(r,2)+2,...,binom(r,2)+6 and 1<=p<=floor(d/2), compute F(s)=[a^p b^(d-p)]det[P_{s+i+j}(1;a,b)] at s=1,...,2d+1, truncating products above degree d. Interpolate F exactly: its degree is at most 2d. Isolate its real roots and test whether any interval where F is negative contains a positive integer.",
    "progress_signal": "A negative F(s) at an integer certifies the monomial x^(rs+r(r-1)-d) a^p b^(d-p). If none exists, the computation rules out that entire coefficient family for every positive shift, not just the interpolation points."
  },
  {
    "idea": "Search the interior of asymmetric, nonprincipal minors containing P_0, rather than either extreme of x-degree.",
    "why": "Distinct gaps in the row and column lists test minors missed by consecutive-block searches. The P_0=1 corner makes them inexpensive: subtracting the first row times P_i exposes the cancellations P_{i+j}-P_i P_j exactly.",
    "compute": "Take I=(0,1,u,u+1), J=(0,v,v+1,v+2), independently for 3<=u,v<=14. Set Q_n=P_n(1;a,b) from (8.1). Compute the 3-by-3 determinant of Q_{i+j}-Q_i Q_j over the positive indices in I,J; it equals the original 4-by-4 minor at x=1. With S=2u+3v+5, inspect [a^p b^q] for min(p,q,S-p-q)>=ceil(S/6). Homogeneity makes this an individual coefficient, not a sum caused by setting x=1.",
    "progress_signal": "Report u,v,p,q and the signed integer, verifying any negative hit directly in the 4-by-4 determinant at x^(S-p-q) a^p b^q. A clean scan is evidence for positivity in this interior region only; it does not settle the conjecture."
  }
]
