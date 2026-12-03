REPORT:

**No delayed failure is possible for \(51\le n\le60\).** All ten rows are infinitely log-concave. Each first met the stopping inequality at depth 4. Combined with Proposition 6.4, this verifies Conjecture 1.2 for every \(n\le60\); it does not settle larger \(n\).

I computed \(P_{n,k}=\sum_{\lambda\vdash n,\ \lambda_1=k}(f^\lambda)^2\) by the hook-length formula, checked each row sum against \(n!\), and applied \(L\) with integer arithmetic and zero boundaries. Every entry at indices \(1\le k\le n\) remained positive through depth 4.

For an exact uniform certificate, let \(a=L^4P_n\), \(s=a_k^2\), and \(p=a_{k-1}a_{k+1}\). For \(n=51,\ldots,60\) in order, the values of \(\left\lfloor1000\min_{k:p>0}(s/p)\right\rfloor\) were
\[
6399,\ 6176,\ 5963,\ 5767,\ 5586,\ 5413,\ 5256,\ 5104,\ 4964,\ 4832.
\]
The weakest ratio occurred at \((n,k)=(60,37)\). Thus every interior ratio was at least \(604/125>(3+\sqrt5)/2\); the boundary inequalities hold because \(p=0\). Lemma 6.3 preserves this inequality under \(L\), ruling out a negative entry at **any** later depth in these rows.
