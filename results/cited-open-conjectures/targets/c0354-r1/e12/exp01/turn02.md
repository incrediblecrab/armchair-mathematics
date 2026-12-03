REPORT:
No counterexample. The specified seven-point Hilton–Milner core fell strictly below the best product in all 27 cases. The **smallest cardinality deficit was 31,910,090,192 sets**, at \((n,p,q,s)=(44,2,10,32)\): the class maximum was \(401,400,074,832\), versus \(433,310,165,024\) for the \(6+38\) product.

The same radius rule was uniquely optimal throughout the sweep. Put \(r=s/2-2\). For each of the 42 allowed traces \(T\), the optimal outside radius is
\[
b_T=r-\mathbf 1_{\{4\in T\}}.
\]
I checked that the minimum intersection of two core traces is 2 and computed all 12-by-12 maximum orbit distances, including the diagonals. After parity and distance bounds, 980 of 5,184 radius vectors were feasible and only five \(h\)-vectors were componentwise minimal. Evaluating all five by exact binomial sums gave the rule above in every case.

**Why it loses:** write \(B_j=\sum_{i=0}^j\binom{n-7}{i}\). There are 19 allowed traces omitting point 4 and 23 containing it, so the exact class maximum is \(19B_r+23B_{r-1}\). The product requiring at least four of the six points in \([7]\setminus\{4\}\) and at most \(r\) of the remaining points has size \(22B_r+22B_{r-1}\). Thus even this single split beats the class optimum by
\[
3B_r-B_{r-1}=2B_r+\binom{n-7}{r}>0.
\]
The extra trace when 4 is present cannot offset the three lost traces when 4 is absent, where the outside radius is larger.

Against the best of **all** Katona splits, the closest relative result was at \((n,p,q)=(60,2,12)\), still short by \(1,840,003,356,805,751/26,488,670,409,292,102\) of the product size (about \(6.95\%\)). The smallest uniform-measure deficit was \(3,195,884,071,950/2^{52}\), at \((52,2,14)\). This rules out the proposed orbit-radius class on the tested grid, not a counterexample outside it.
