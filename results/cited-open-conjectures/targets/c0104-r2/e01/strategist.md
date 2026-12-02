[
  {
    "idea": "Test the lowest x coefficient of shifted minors, where a counterexample would also disprove the shifted-cumulant conjecture.",
    "why": "Every entry P_{i+j+1} is divisible by x. Thus [x^r] det[P_{i+j+1}] equals det[c_{i+j}], where c_n=[x]P_{n+1}. The fixed-shape theorem makes this determinant nonnegative at every a,b≥0, but does not determine its mixed coefficient signs.",
    "compute": "Take I=(0,...,r−1), J=(s,...,s+r−2,s+r−1+g), with r=3,...,10, s in {0,3,8}, g in {0,3,7}. Set S=sum(I)+sum(J). Evaluate det[c_{i+j}(t,1)] at t=0,...,S using c_n(t,1)=product_{h=1}^n(ht+n+1−h), then interpolate in ordinary powers of t. The degree is at most 177.",
    "progress_signal": "A negative [t^k] is exactly the coefficient of x^r a^k b^(S−k) in the original minor with rows I and columns J+1. As an indexing check, r=2,s=g=0 gives t²+3t+1."
  },
  {
    "idea": "Look for a negative coefficient in the first four powers of b away from the rising-factorial specialization.",
    "why": "At a=1,b=0, P_n=(x)_n and the leading order-r determinant is exactly the product of j!(x)_j for 0≤j<r. This positive constant term can mask a negative perturbation coefficient. Starting at b², perturbations of two different rows contribute with competing determinant signs.",
    "compute": "For r=5,...,12 let H=det[P_{i+j}(x;1,b)] for 0≤i,j<r and S=r(r−1). At each integer x=1,...,S+1, compute H modulo b^5 using (8.1) and exact elimination; the rising-factorial formula guarantees nonzero constant pivots. Interpolate each of [b]H through [b^4]H in x.",
    "progress_signal": "By homogeneity, a negative [x^k b^j]H certifies the original coefficient [x^k a^(S−k−j)b^j] with no mixing from setting a=1. A clean run rules out the entire tested strip, not just its sampled values."
  },
  {
    "idea": "Test interior coefficients of bordered, nonprincipal 3×3 minors with adjacent indices after a large gap.",
    "why": "For K_{u,v}=P_{u+v}−P_u P_v, the forest interpretation leaves exactly forests with a component meeting both label blocks. Although each K has nonnegative coefficients, the minor with rows (0,p,p+1) and columns (0,q,q+1) is the difference of two neighboring products: K_{p,q}K_{p+1,q+1}−K_{p,q+1}K_{p+1,q}. The off-diagonal product could dominate at an individual interior monomial.",
    "compute": "Take p in {3,6,12,18} and q−p in {1,4,12,24}. Put S=2p+2q+2 and compute both products exactly in Z[t] after substituting x=t, a=t^(S+1), b=1. Since every term has total degree S and x-degree at most S, exponent k+(S+1)u uniquely encodes x^k a^u b^(S−k−u).",
    "progress_signal": "Compare the two integer coefficients at each encoded exponent with k≥4 and both shape exponents ≥5. Any strict off-diagonal excess gives the negative coefficient and explicit index lists; equality is cancellation, not a counterexample."
  }
]
