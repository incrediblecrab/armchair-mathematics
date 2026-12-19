REPORT:
No counterexample. Every one of the **477,702 distinct minor–coefficient pairs** tested had a strictly positive integer coefficient. The compact-column search does not look promising as a source of counterexamples in the tested ranges. This favors the conjecture but does not prove it.

| Sweep | Minors | Degrees \(k\) tested | Positive coefficients |
|---|---:|---|---:|
| All three-column deletions, \(r=8,12,16\), \(s=2^u\), \(u=5,7,9\) | 4,767 | \(2\le k\le ru\) | 463,197 |
| All partitions of 18 with at most \(r\) parts, \(r=6,8\), \(s=0,32\) | 974 | \(2\le k\le16\) | 14,610 |

The sweeps overlap in seven minors at \(r=8,s=32\), accounting for 105 repeated coefficient tests.

I computed \(c_k=[t^k]\det[f_{i+j}(t)]\) from \(f_n(t)=\prod_{h=1}^n(n+1-h+ht)\). For the deletion batches, reducing the first \(r\) columns to the identity gave every retained determinant from a complementary minor of size at most three. After restoring the factorial factors, every constant term matched \(\prod_{j\in J}j!\prod_{x<y\in J}(y-x)\). A reproducible fixed-degree result is \(I=(0,1,2,3,4,5)\), \(J=(0,1,2,3,4,23)\), for which
\[
[a^2b^{46}]\det[P_{i+j+1,1}(a,b)]_{i\in I,j\in J}
=66253618466614169067016606848122880000.
\]

Every deletion minor also had \(c_k>c_{k-1}\) throughout its tested range. Using the log’s diagonal-product normalization \(R_k\), every deletion had \(R_2>R_0\). The closest case by that measure was at \(r=8,s=512\), deleting offsets \((0,1,2)\), with \(\lfloor10^6R_2/R_0\rfloor=1{,}002{,}213\). Shape mattered more at small shifts: for the order-six partition sweep, the extrema of \(\lfloor10^6R_{16}/R_0\rfloor\) were \(1{,}654{,}177\) and \(1{,}914{,}510\) at \(s=0\), but \(1{,}132{,}680\) and \(1{,}139{,}818\) at \(s=32\). None crossed the edge ratio.
