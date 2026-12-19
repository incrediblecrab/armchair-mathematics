REPORT:
No counterexample was found. **The logged seed cannot produce one:** for every feasible rank-eight integral endpoint \(e\equiv a\pmod 2\) on \(W=0\), the midpoint \(C=(a+e)/2\) has at least four LR tableaux. This exclusion has no endpoint-size bound.

The certificate uses row multiplicities \(E_{ij}\) of an endpoint tableau. In one-based indices,
\[
0=W(e)=(E_{11}-E_{22})+\sum_{i=3}^{8}E_{i1}.
\]
Every summand is nonnegative, so each vanishes. Together with the prescribed row and letter parities, this leaves 15 free parity bits. For each of the \(32{,}768\) masks, the computation counted integer corrections \(Z\) for which \(\lfloor E/2\rfloor+Z\) satisfies the midpoint LR inequalities. Parity alone certified four distinct tableaux in \(29{,}309\) masks. Branching on exact identities among tableau slacks certified another \(3{,}410\); telescoped identities closed the final 49.

**The two-endpoint variant remains open beyond the tested range.** With normalized input widths at most four, exactly \(323{,}287\) parity-matched pairs had four tableaux at each endpoint. The minimum midpoint count was **four**, attained by 178 pairs. One example is \(C_t=(\lambda,\mu_t,\nu_t)\), where
\[
\lambda=(4,4,4,4,2,2,1,0),\quad
\mu_t=(2+t,2,2,2,1,1,0,0),\quad
\nu_t=(6+t,6,5,5,3,3,2,1).
\]
Here \(W(C_t)=t\), and the LR counts at \(C_0,C_1,C_2,2C_1\) are respectively \(4,4,4,10\). The stretch clears the required threshold; the midpoint misses the base count by one.

A broader exact screen checked every \(W=1\) midpoint with \(\lambda_8=\mu_8=0\) and maximum input width at most five, plus width six when the smaller input width was at most three. Of **7,016,274** triples with \(F(1)=3\), exactly **3,272** had \(F(2)=5\) and **7,013,002** had \(F(2)=6\). None had the \(F(2)\ge7\) forced by two four-tableau endpoints. This rules out that construction throughout the screened midpoint range, regardless of endpoint size. The evidence favors the conjecture but does not establish either stretching law for all \(M\).
