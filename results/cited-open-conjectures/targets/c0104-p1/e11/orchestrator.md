{
  "action": "extremes",
  "reason": "The evidence favors positivity. The lowest powers of x give an independent way to test high ranks: their middle a,b coefficients lie beyond both the quartic certificates and the proved high-x layers.",
  "hypothesis": {
    "idea": "Test the lowest four x layers at ranks 8–20, starting with consecutive columns as controls and then using three independently varied gaps.",
    "why": "At a=1, put Q_n(x,b)=P_n(x;1,b)/x for n≥1. For consecutive rows and m=r−1_{min J=0}, factor x from each column with j>0. At x=0 the residual determinant is det[Q_{i+j}(0,b)] if min J>0; if min J=0, delete row and column zero first. Thus the entire lowest layer is accessible without expanding a full minor.",
    "compute": "Take j_i=i+c+u·1_{i≥⌊r/3⌋}+v·1_{i≥⌊2r/3⌋}+w·1_{i=r−1} for 0≤i<r, c∈{0,1}, and u,v,w∈{0,1,3}. Compute the factored determinant modulo x⁴ from (8.1), scanning all b coefficients, not just central ones. For layer x^{m+k}, exact interpolation in b needs at most S−m−k+1 nodes by homogeneity. Verify any negative at b^p independently as [x^{m+k}a^{S−m−k−p}b^p] of the specified original minor."
  }
}
