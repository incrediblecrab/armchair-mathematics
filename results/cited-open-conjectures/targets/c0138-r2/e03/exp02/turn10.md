REPORT:

No counterexample exists in the \(s=4,\ d=+1\), odd-\(q\) branch for **\(q\le 4\cdot10^{17}\)**, with no cap on \(k\). Any remaining witness must simultaneously have \(w>400{,}000{,}000\), \(uv>10^9\), \(\min(u,v)\ge4097\), and \(p>10000000069999999985000\).

The exact test was \(R=M^2/P^3=q^9/[p^3(p^4-1)]>1\). For odd \(q\le10^6\), CRT enumeration covered 8,906,261 nontrivial root classes. The largest \(R\) was \(371293/1559595226560\), at \((p,q,k)=(239,13,114240)\). Among the 2,656,828 classes using **all three blocks**, the maximum occurred at \((u,v,w)=(3,7,5)\), \(q=105\), \(p=7128568\), giving
\[
R=\frac{105^5}{7128568^3\cdot21244767893861860127}<2\cdot10^{-30}.
\]
The three-block maximum fell in each successive \(q\)-band.

The larger exclusion used \((uv)^4\mid p^2-1\), which gives \(R^4<w^{36}/p^{10}\). Thus a hit needs \(p^5<w^{18}\): of 127,323,838 roots tested through \(w=400{,}000{,}000\), only 91,747 passed this filter, and none passed the exact cofactor test. Complementary CRT and Pell searches excluded \(uv\le10^9\) without a cap on \(w\); the final search for \(\min(u,v)\le4095\) left 1,592 exact cofactor tests and zero hits.

The three-block allocation looks unpromising as a source of counterexamples. The evidence favors the bound but does not prove it, even in this branch.
