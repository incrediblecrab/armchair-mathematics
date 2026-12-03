[
  {
    "idea": "For a=2, look for an even-degree plateau in a narrow Gaussian rectangle.",
    "why": "Write G(r,s)=[r+s choose r]_q and D_k=[q^k](G(b,c)−G(a,d)). Since D_0=0 and D_k=D_{bc−k}, the claim fails exactly when D_k<D_{k−1} for some 1≤k≤floor(bc/2). For a=2, the coefficient of G(2,d) rises by one at every even k≤d and is flat at odd k. Thus an even plateau of G(b,c) is necessary and sufficient.",
    "compute": "Enumerate 3≤b≤7 and b≤c≤1000 with bc even; set d=bc/2. Build exact coefficient arrays by G(r,s)=G(r−1,s)+q^r G(r,s−1), with boundary values 1. Compare adjacent coefficients of G(b,c) at every even 2≤k≤d.",
    "progress_signal": "An even plateau certifies D_k−D_{k−1}=−1; report (2,b,c,d,k) and both D values. The control (2,3,4,6) gives D=q³+q⁴+⋯+q⁹: a plateau of the difference itself is not a failure."
  },
  {
    "idea": "For (a,b,c,d)=(3,4,3t,4t), test whether a residue class of t produces a drop near the midpoint.",
    "why": "These are the closest distinct short sides for a=3. At t=2 the exact difference has D_10=D_11=4 and D_12=5. The margin can therefore vanish near the center, and the dependence on t can be checked for all t rather than sampled.",
    "compute": "Let H_r(n)=[q^n]∏_{i=2}^r(1−q^i)^(−1), zero for n<0, and F_r(s,k)=H_r(k)−Σ_{i=1}^r H_r(k−s−i). For k=6t−j≥1, 0≤j≤23, the exact slope is F_4(3t,k)−F_3(4t,k): no pair of numerator shifts fits. Check 2≤t<16 directly. For t≥16 all arguments are nonnegative; at fixed j and t mod 12 the slope is a polynomial of degree at most two, since H_3 and H_4 are quasipolynomials of period dividing 12. Interpolate from three exact values and test for negativity on the entire residue class.",
    "progress_signal": "A negative value gives an explicit t, k and exact slope. If every residue polynomial stays nonnegative, the central 24 ranks are ruled out for this infinite family."
  },
  {
    "idea": "For a=3 and b≥5, look for an interior drop where the width c starts excluding partitions from G(b,c) but the width d does not yet constrain G(3,d).",
    "why": "Through k=c the slope difference is H_b(k)−H_3(k)≥0. After c, numerator corrections reduce the first slope while the second retains its full value. Unlike the a=2 mechanism, this can test for a drop even when both Gaussian coefficients are increasing.",
    "compute": "Enumerate 5≤b≤24, b≤c≤1000 and 3 dividing bc; set d=bc/3. For c<k≤min(d,2c+2), compute D_k−D_{k−1}=H_b(k)−Σ_{i=1}^b H_b(k−c−i)−H_3(k). This is exact because the first pair of numerator shifts has degree 2c+3. Tabulate H_b by integer partition DP and use prefix sums for the correction.",
    "progress_signal": "Report any negative slope with (3,b,c,d,k) and the three integer terms. A clean scan is bounded evidence for the statement, not a proof. No search is needed for a=1: G(1,bc)=1+q+⋯+q^{bc}, so subtracting it preserves unimodality and leaves nonnegative coefficients."
  }
]
