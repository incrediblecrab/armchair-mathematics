REPORT:

**No counterexample among the 12 specified shapes.** Deleting \(y=(5,4)\) strictly **increased** the linear coefficient in every case: \([t]\Omega_P>[t]\Omega_Q>0\). All 876 positive-degree coefficients of the shifted polynomials \(\Omega_P(t)=|\mathrm{ShPP}_{\lambda/\mu}(t-1)|\) were strictly positive.

| \(s\) | \([t]\Omega_Q\), all \(e\) | \([t]\Omega_P\), \(e=-2\) | \([t]\Omega_P\), \(e=0\) and \(e=2\) |
|---:|---:|---:|---:|
| 4 | 1/101745 | 3727231/286514985900 | 1582/121610775 |
| 8 | 1/1186680 | 35309305234859/35551809247843685160 | 222071102009/223596284577633240 |
| 12 | 1/6108795 | 415429299276255059505917/2255797694727638260649796376800 | 2166278004892570027/11762976126357156507760800 |
| 16 | 1/20935530 | 1900075530874999140007199/36289694570102202287773839164040 | 268289194881769704480251/5124076796165301290149884446760 |

A sign reversal requires \([t](\Omega_Q-\Omega_P)/[t]\Omega_Q>1\). At each fixed \(e\), this ratio moved toward zero as \(s\) increased, but **from below**. Its largest value was \(-4918635239670907568009831/51153806490618960668362628\), attained at \((s,e)=(16,0)\) and \((16,2)\). Thus the negative linear coefficient belongs to the **difference**, not to the shifted filling polynomial.

For each shape, with \(n=6s+13-e\), I summed the pinned determinants for \(P\) and used the unpinned determinant for \(Q\). I checked the two-label evaluations against direct counts of intermediate partitions and recovered the linear coefficients by the exact signed sum \(\sum_{k\ge1}(-1)^{k-1}\Delta^k\Omega(0)/k\). The integer evaluations through \(t=n+2\) and the strict-chain counts for \(P\) were saved in `one-cell-evaluations-kvcbrrod.json`. The sign-reversal hypothesis fails on this grid; the results support, but do not prove, the conjecture.
