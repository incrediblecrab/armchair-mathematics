REPORT:
**No counterexample through degree 180.** For all three triples, the admissible-array count and the product coefficient agree at every degree \(0\le N\le180\): **0 mismatches in 543 exact comparisons**.

| \((k_0,k_1,k_2)\) | Other theta residue | Common \([q^9]\) | Common \([q^{171}]\) | Common \([q^{180}]\) |
|---|---:|---:|---:|---:|
| \((1,5,1)\) | 6 | 67 | 10,398,226,115,995 | 25,645,392,235,368 |
| \((2,3,2)\) | 4 | 59 | 8,073,923,633,658 | 19,891,158,059,354 |
| \((3,1,3)\) | 2 | 40 | 4,596,276,020,453 | 11,305,058,498,137 |

The transfer started at the unweighted boundary pair \((k_0,k_2)\). At each odd size \(d\), it counted a transition \((a,b)\to(A,B)\) with middle frequency \(u\) exactly when \(u+\max(a,A)+\max(b,B)\le7\), adding weight \(du+(d+1)(A+B)\). The independent integer product expansion modulo \(q^{181}\) retained **both** numerator factors at every \(d\equiv9\pmod{18}\), leaving one after denominator cancellation.

All ten occurrences of the doubled residue, from 9 through 171, are therefore accounted for. The proposed discrepancy does not occur in the tested range; this supports Conjecture 4.2 for these parameters but does not prove it.
