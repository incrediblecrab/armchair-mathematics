REPORT:
No counterexample emerged. Exact integer interval arithmetic certified \(c_j(s)>0\) at all **11,985** pairs with \(s=i/16\), \(-192\le i\le512\), and \(0\le j\le16\). The Tracy–Widom density therefore predicts no negative entry at these grid points through \(L^{17}\).

At every depth, the unique grid minimum occurred at \(s=32\), and it roughly doubled with each iteration. For \(j=0,8,16\), respectively, the certified values of \(\lfloor10^{12}c_j(32)\rfloor\) were \(175814179147\), \(44889645560367\), and \(11491631983862713\).

The hypothesis looks **unpromising in the tested window**. No sampled sign change supplied a candidate \((n,k,t)\), so no finite permutation row was reconstructed. The certificate covers the grid points, not the intervals between them or the exact finite-\(n\) counts; Conjecture 1.2 remains unresolved.
