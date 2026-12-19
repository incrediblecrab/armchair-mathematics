[
  {
    "idea": "Test one distant column against a consecutive block: I=(0,…,r−1), J=(0,…,r−2,N), with r∈{7,9,11} and N∈{2r,3r,5r,8r}.",
    "why": "Moving only N changes one column while leaving every cofactor in its Laplace expansion fixed. This isolates a possible failure mechanism: as N grows, a negative cofactor term could overtake the positive terms at an off-center exponent without making the numerical determinant negative.",
    "compute": "Set c_n(t)=∏_{h=1}^n(h+(n+1−h)t). For each r, compute A_i(t) by deleting row i from the first r−1 columns of [c_{i+j}(t)]. Form D_N(t)=Σ_i(−1)^(i+r−1) A_i(t)c_{N+i}(t) by integer polynomial convolution. Scan through degree floor(S/2), where S=(r−1)^2+N.",
    "progress_signal": "A negative [t^k]D_N is exactly the coefficient of a^(S−k)b^k for the stated I,J. If none is negative, symmetry excludes all coefficients of these 12 minors."
  },
  {
    "idea": "Test whether redistributing several gaps at fixed total degree causes a sign change. Use m∈{4,5,6}, r=2m and I=(0,…,r−1). In each of m disjoint column blocks independently choose its outer or inner pair.",
    "why": "Both choices have the same column sum, so every switch preserves S and the midpoint. This compares 112 minors with distributed gaps, including irregular mixtures, without confounding gap placement with a change in degree or common shift.",
    "compute": "Start L₀=0, cycle widths w_h through (4,7,5,6), and set L_(h+1)=L_h+w_h+1. In block h choose (L_h,L_h+w_h) or (L_h+1,L_h+w_h−1). For each resulting J let S=sum(I)+sum(J), N=max(I)+max(J). Compute the integer determinant at (a,b)=(1,B) by Bareiss elimination, using a power of two B>2r!(N+1)^S. Recover individual coefficients as balanced base-B digits: the bound follows because each unsigned permutation product has coefficient sum at most (N+1)^S.",
    "progress_signal": "A negative balanced digit gives J and k directly, with no residue-class ambiguity. Recompute that digit by polynomial arithmetic modulo t^(k+1). If all digits are nonnegative, the entire 112-minor family is excluded."
  },
  {
    "idea": "Look for a band of negative interior coefficients in solid minors where rank and shift grow together: r∈{12,16,20}, s∈{r+5,r+9}, I=(0,…,r−1), J=(s,…,s+r−1).",
    "why": "A positive evaluation can hide a negative band. Weighting coefficient d_k by k(S−k)x^k times a polynomial square ignores both endpoints and lets different positive rational x probe different interior regions. A negative weighted sum then has a rigorous implication, unlike a negative evaluation at t=−1.",
    "compute": "Let D(t)=det[c_(s+i+j)(t)] and S=r(s+r−1). At x∈{1/8,1/2,1}, compute M_j=((t d/dt)^j D)(x) for j=0,…,8 using exact Taylor arithmetic through order 8 at x. Test all principal minors of the 4×4 matrix W_uv=S M_(u+v+1)−M_(u+v+2), indexed from zero. Its quadratic form for a cubic q is Σ_k d_k k(S−k)x^k q(k)^2.",
    "progress_signal": "If W is indefinite, that specific minor must have a negative interior coefficient. Interpolate D exactly at S+1 integer points to identify and report k and d_k; do not report W alone as the certificate. If every W is positive semidefinite, the screen is inconclusive. The existing individual-coefficient evidence still favors the conjecture."
  }
]
