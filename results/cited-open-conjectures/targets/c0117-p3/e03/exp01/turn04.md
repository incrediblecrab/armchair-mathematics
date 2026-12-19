REPORT:
No counterexample was found. For all **41,600 pairs** with \(45\le n\le300\) and \(2\le m\le n-9\), the difference \(C(m-1)-C(m)\) was strictly positive in every interior degree \(3\le d<m+n\): **12,590,720 positive, 0 zero, 0 negative**. At both endpoints, \(d=2\) and \(d=m+n\), the two coefficients equal 1.

For every scanned pair, the smallest interior difference was attained at \(d=m+n-1\), where \(P_{t,t-1}=(t-1)^2\) gives a difference of \(2(n-m+1)\). The overall minimum was **20**; for example, at \((m,n,d)=(36,45,80)\), the two coefficients are \(34^2+45^2=3181\) and \(35^2+44^2=3161\).

The scan used exact integer convolutions of LIS rows reconstructed through size 301 by the Toda recurrence from Gessel’s determinant. Every row through size 18 also agreed with an independent Robinson–Schensted hook-length sum. Thus the fixed-sum coefficients strictly decrease at every tested interior step toward the midpoint. This establishes Conjecture 1.3 on the scanned range, not in general.
