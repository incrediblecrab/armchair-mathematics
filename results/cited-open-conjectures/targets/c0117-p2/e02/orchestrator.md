{
  "action": "team",
  "reason": "The full-degree scan stopped at n=45 and covered only three gaps. A second target is the diagonal at fixed even degree: there the dominant split predicts a relative margin of order 1/n², smaller than the 1/n scale near the mode.",
  "hypothesis": {
    "idea": "Search for a sign change as the degree moves from the fixed lower tail into the bulk, while independently checking whether the stable upper tail can be excluded for every gap.",
    "why": "At m=n and d=2k with fixed k≥2, the split (k,k) has exponential base k⁴, while (k−j,k+j) has smaller base (k²−j²)². That separation weakens when k² becomes comparable to n. This gives a specific transition to test rather than treating every ratio approaching 1 as suspicious.",
    "compute": "1. Generate exact LIS rows through 151 by Gessel's formula, check row sums against s!, and scan every degree for every 2≤m≤n≤150. 2. Extend the lower-tail scan to n=1000 for gaps 0,1,2 and degrees 2k−1,2k,2k+1 with 2≤k≤16. Use full convolutions and rank positive even-degree margins by n²D/[x^{2k}](P_mP_n). 3. For each upper-tail deficit 2≤r≤16, expand D at m=2r+1+t, n=m+g in the bivariate binomial basis; nonnegative coefficients certify every integer t,g≥0. A negative basis coefficient is not a counterexample. For any actual D<0, report (m,n,d) and both exact product coefficients."
  }
}
