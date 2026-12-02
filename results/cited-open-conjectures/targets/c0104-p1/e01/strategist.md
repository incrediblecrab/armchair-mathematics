[
  {
    "idea": "Look for a negative coefficient in the lowest x-degree of a shifted minor, where only connected trees contribute.",
    "why": "For n>0, [x]P_n=c_(n-1) from (8.4). Thus [x^r] of an order-r minor with all entry indices positive is exactly a determinant of the c_n. The fixed-shape theorem controls its values at nonnegative a,b, not its individual coefficients.",
    "compute": "For r in {6,8,10}, s in {0,4}, and A={0,...,r}, form C[p,q]=c_(s+p+q)(1,t). Delete each possible row u and column v with u<=v. Interpolate all resulting determinants from integer evaluations at t=0,...,r(s+r+1), a degree bound. One adjugate per evaluation gives all deletions; remove the cofactor sign (-1)^(u+v).",
    "progress_signal": "Take I=A minus {u}, J={s+1+q : q in A, q!=v}, and S=sum(I)+sum(J). A negative [t^j] is exactly the coefficient of x^r a^(S-r-j) b^j in that P-minor. Report I, J, j, and the integer."
  },
  {
    "idea": "Test the b² coefficient of high-order principal minors near the rising-factorial case b=0.",
    "why": "At a=1,b=0 the moments are (x)_n. In a basis diagonalizing this gamma moment matrix, b² is the first order at which squares of off-diagonal first-order perturbations enter the determinant with a minus sign.",
    "compute": "Use I=J=(h,...,h+r-1) for h in {0,1} and r in {8,12,16}; set S=2 sum(I). At a=1 and each integer x=1,...,S+1, expand (8.1) modulo b³ to get H=H0+bH1+b²H2. With A=H0^(-1)H1, compute [b²]det(H) exactly as det(H0)*(tr(H0^(-1)H2)+((tr A)^2-tr(A²))/2). Interpolate in x; H0 is invertible at every node.",
    "progress_signal": "A negative x^k coefficient of the interpolant is the exact coefficient of x^k a^(S-k-2) b² in the original principal minor. Positive values at the interpolation nodes are not a sign test."
  },
  {
    "idea": "Search the high-x layers of a nonprincipal minor with two separated index clusters, testing every integer gap rather than imposing a cutoff.",
    "why": "At x=1,a=b=0 the matrix has rank one, so the first shape-degree layers undergo determinant cancellation. At fixed shape degree, each coefficient is polynomial in the index gap, making even a late sign change detectable.",
    "compute": "For g>=3 take I=(0,1,g,g+1), J=(0,2,g+1,g+4). For 8<=d<=14 and 4<=p<=floor(d/2), compute F(g)=[a^p b^(d-p)] det[P_(i+j)(1;a,b)] from (8.1), truncating at total degree 14. F has degree at most 2d in g: by power sums and Newton's identities, the degree-m part of each entry has degree at most 2m in its index. Interpolate at g=3,...,2d+3 and use exact real-root isolation to find any negative interval containing an integer g>=3.",
    "progress_signal": "At a candidate gap, recompute F(g) directly. With S=sum(I)+sum(J), its negative integer value certifies the coefficient of x^(S-d) a^p b^(d-p). If no negative interval contains an eligible integer, those layers are ruled out for the entire gap family."
  }
]
