REPORT:

**No counterexample.** For each \(r=1,2,3\), I computed all 1,001 numerator coefficients \(C_u(m)\) with \(|u|\le10\) and tested all 1,980 coordinate triples contained in that cutoff. For each \(r\), 670 determinants were nonzero polynomials, of degree at most 18. Exact real-root isolation showed that **none is negative at any integer \(m\ge1\)**. Some are negative at \(m=3/2\), so testing real rather than integer multiplicities would produce false candidates.

There were also **no internal gaps** in any slice restricted to the cutoff. Checking support at \(m=1,\ldots,10\) suffices: the expansion in \(\binom mh\) has nonnegative coefficients and uses only \(h\le10\), so support stabilizes by \(m=10\). Thus every tested slice is unimodal as well as log-concave.

For one reproducible check, take \(r=3,m=2\) in the stated seed \((p_{02},p_{26},p_{36},p_{35})\). The three consecutive \(c\)-direction coefficients centered at Laurent exponent \((-6,-5,-7,-2)\) are \((336,888,768)\), giving determinant \(888^2-336\cdot768=530496\). At the same numerator offsets \((1,2,k,1)\), \(k=1,2,3\), the symbolic determinant is \(9m^5(72m^3+228m^2+173m+8)\).

The proposed late-sign-change hypothesis is **ruled out throughout the cutoff**, not merely up to a sampled power. This agrees with the all-offset argument in the notes; it does not settle seed independence in general.
