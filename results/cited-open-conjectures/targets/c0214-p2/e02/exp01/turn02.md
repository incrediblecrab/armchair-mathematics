REPORT:
The proposed shape \((p,p-1,p-2)/(1)\) was the **unique minimizer** of the linear coefficient at every width \(3\le p\le30\). All 62,930 admissible shapes had strictly positive linear coefficients, and every coefficient agreed exactly with the supplied two-minor formula.

I counted strict inclusion chains of shifted diagrams from \((b)\) to \((p,q,h)\). If \(c_k\) counts chains with \(k\) strict inclusions, choosing the \(k\) distinct labels used by a filling gives \(\Omega(t)=\sum_k c_k\binom tk\). For example, \((4,3,2)/(1)\) has chain counts \((1,12,56,136,189,152,66,12)\), giving \([t]\Omega=\sum_k(-1)^{k-1}c_k/k=13/210\).

The two-minor formula also explains the minimum for arbitrary \(p\). The first weight is negative only at \(q=p-1\), where it equals \(-W(p-1)\); its multiplier \(\max(h-b+1,0)\) reaches \(p-2\) only at \(h=p-2,\ b=1\). The second weight is bounded below by \(-W(p-2)\) and attains that bound at \(h=p-2\). Thus the same shape uniquely attains both bounds, giving
\[
L_{\min}(p)=\frac{2}{p(p-1)(p-2)}
\left(1-\frac{p^2+2}{\binom{2p}{p}}\right).
\]
The fraction subtracted from \(1\) decreases from \(11/20\) at \(p=3\) and is asymptotic to \(\sqrt{\pi}\,p^{5/2}4^{-p}\). Increasing the width therefore moves the negative correction *farther* from changing the sign. This rules out a linear counterexample in the proposed family, not a counterexample to the conjecture in general.
