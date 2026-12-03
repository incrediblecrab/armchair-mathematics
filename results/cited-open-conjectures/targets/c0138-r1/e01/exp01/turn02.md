REPORT:

**No counterexample in the specified range.** For \(4\le s\le10\), \(2\le k\le5000\), and \(q\le10^7\), the scan tested 352,538 eligible convergents across 34,974 irrational \((s,k)\) cases. None had \(M^2>P^3\), and none passed even with \(M\) replaced by the larger term. Adjacent dyadic bounds certified each continued-fraction prefix through the first denominator above \(10^7\); all comparisons used integers.

| \(s\) | Maximizing \(k\) | \(p/q\) | Next coefficient | Exact maximum \(R=M^2/P^3\) |
|---:|---:|---:|---:|---:|
| 4 | 5 | 3/2 | 53 | 32/135 |
| 5 | 109 | 23/9 | 77,733 | 4,782,969/10,609,624 |
| 6 | 63 | 2/1 | 189 | 1/504 |
| 7 | 17 | 3/2 | 230 | 2,048/610,929 |
| 8 | 255 | 2/1 | 1,021 | 1/2,040 |
| 9 | 511 | 2/1 | 2,300 | 1/4,088 |
| 10 | 1,023 | 2/1 | 5,116 | 1/8,184 |

The **overall maximum** was the Reyssat control: \(23^5-109\cdot9^5=2\), with \(M=6,436,341\), \(P=45,126\), and exact margin \(M^2-P^3=-50,466,109,792,095\). Its next coefficient was \(77,733\). The scan found a still larger coefficient of \(191,739\) at \((s,k,p,q)=(10,3548,8549,3775)\), yet even the degree-10 maximum was only \(1/8184\). Exceptional coefficients did not yield a witness in this range; the computation does not settle the unrestricted conjecture.
