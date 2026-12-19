{
  "action": "deepen",
  "reason": "A finite exact computation can settle the top-degree deficits 2 through 14 for every m,n, rather than merely extending the scan beyond n=300. The existing certificates already cover the small-m cases.",
  "hypothesis": {
    "idea": "For each 2≤r≤14, set m=2r+1+u and n=m+v. The polynomial H_r(u,v)=D(m,n,m+n−r)/(v+1) has nonnegative coefficients in the basis binom(u,i)binom(v,j), with positive constant term.",
    "why": "In this range Q_a(t)=P_{t,t−a} is a hook-length polynomial of degree 2a for every a≤r. Thus F_r(m,n)=Σ_a Q_a(m)Q_{r−a}(n) is symmetric of degree at most 2r. Its shifted difference F_r(m−1,n+1)−F_r(m,n) has degree at most 2r−1 and vanishes at n=m−1 by symmetry. Dividing by v+1 therefore leaves degree at most 2r−2.",
    "compute": "Evaluate H_r exactly by hook-length sums on the integer triangle u,v≥0, u+v≤2r−2. Compute every mixed forward difference Δ_u^i Δ_v^j H_r(0,0) for i+j≤2r−2; these are all its binomial-basis coefficients. Nonnegativity and a positive constant certify strict positivity throughout the quadrant. Combine with the existing m≤32 certificates. If a basis coefficient is negative, distinguish that failure of the certificate from an actual counterexample, which requires an explicit negative D."
  }
}
