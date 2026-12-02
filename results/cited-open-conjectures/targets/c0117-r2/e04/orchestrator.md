{
  "action": "deepen",
  "reason": "A mixed Newton certificate can settle every index pair at a fixed deficit r=m+n−d, rather than just selected rays. The stable polynomial also has a gap factor that reduces the required grid.",
  "hypothesis": {
    "idea": "For each 2≤r≤32, the stable difference D divided by n−m+1 has nonnegative mixed Newton coefficients in h=m−(2r+1) and g=n−m.",
    "why": "In the stable range, D is the difference of two translates of the same tail convolution of total degree at most 2r, so its degree is at most 2r−1. At g=−1 the two products coincide identically. Thus Q=D/(g+1) is a polynomial of total degree at most 2r−2. Nonnegative mixed Newton coefficients imply D≥0 for every h,g≥0.",
    "compute": "For each r, evaluate Q exactly on h,g≥0 with h+g≤2r−2 and compute every Δ_h^i Δ_g^j Q(0,0) with i+j≤2r−2. For 2≤m≤2r, test the univariate Newton coefficients of D at n=2r through order 2r−1, then check m≤n<2r directly. Report which deficits are fully certified. A negative Newton coefficient only defeats the certificate; verify any actual D<0 independently by hook-length convolution and report (m,n,d,A,B)."
  }
}
