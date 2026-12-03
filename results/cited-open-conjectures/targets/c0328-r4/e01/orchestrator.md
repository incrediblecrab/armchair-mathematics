{
  "action": "extremes",
  "reason": "Both Gaussian polynomials are symmetric of degree N=bc, and their difference D has constant term zero. Thus nonnegativity and unimodality together are equivalent to [q^k](1-q)D ≥ 0 for every 1 ≤ k ≤ floor(N/2). A single negative value is an exact certificate.",
  "hypothesis": {
    "idea": "Test the smallest admissible rectangles exhaustively, then extend the narrowest nontrivial families, b=a+1, where the two coefficient sequences may be close.",
    "why": "The case a=1 follows by subtracting 1 from every coefficient, and b=a gives identical rectangles. By symmetry we may take a<b≤c, leaving only a=2,3.",
    "compute": "Enumerate a=2,3 and a<b≤c with N=bc≤600 and a dividing N, in increasing N. Set d=N/a. Compute R(r,s)=[r+s choose r]_q exactly by R(r,s)=R(r,s-1)+q^s R(r-1,s), with R(0,s)=R(r,0)=1. Scan every first-half adjacent pair of D=R(b,c)-R(a,d). For a drop, report (a,b,c,d,k) and the two exact coefficients from each rectangle at k-1 and k. If none occurs, extend (a,b)=(2,3),(3,4) through c=600."
  }
}
