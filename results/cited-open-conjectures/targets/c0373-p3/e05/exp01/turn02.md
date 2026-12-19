REPORT:
**No counterexample was found.** At all 342 distinct site-depth pairs tested before protection, the ratio gap \(R-1\) grew by **more than 2**, exceeding the proposed factor \(3/2\). Every tested site reached protection, with no unresolved signs. This supports the growth hypothesis in these windows; it does not prove Conjecture 1.2.

For \(n=m^2\), I tested every \(1\le k\le n\) within distance 2 of \(3.5m\), \(4m\), or \(5m\), counting overlaps once. There were no such sites for \(m=1,2\). With \(R_h=(L^hP_n)_k^2/[(L^hP_n)_{k-1}(L^hP_n)_{k+1}]\) and \(G=(R_{h+1}-1)/(R_h-1)\), the exact results were:

| \(m\) | Sites | Growth steps | First protection depths | \(\lfloor10^{12}\min G\rfloor\) |
|---:|---:|---:|:---|---:|
| 4 | 5 | 6 | 0–2 | 2289239161531 |
| 8 | 14 | 56 | 4 | 2069296977311 |
| 16 | 15 | 75 | 5 | 2024455490766 |
| 32 | 15 | 95 | 6–7 | 2010419956403 |
| 64 | 15 | 110 | 7–8 | 2004820882952 |

The minimum decreased toward 2 across these tests. Its **unique** location was \((n,k,h)=(4096,322,0)\), with
\[
\left\lfloor10^{30}G\right\rfloor
=2004820882952838054742233282891.
\]

To rebuild this certificate, compute the stated alternating occupation sum \(U\) at \(n=4096\) for \(j=320,\ldots,324\). Enclose each count in \([\max(1,n!U-D_j),n!U]\), where \(t=2j+2\) and \(D_j=(n!/t!)\binom nt\operatorname{Catalan}(t)\), taken as zero if \(t>n\). Call the five entries \(a,b,c,d,e\); set \(B=b^2-ac,\ C=c^2-bd,\ E=d^2-ce\). Then \(G=(C^2-BE)bd/(BEC)\). Both rational enclosure endpoints give the displayed floor.

Before scanning, I checked the occupation sum and its error bound against squared hook-length counts at all 171 sites for \(1\le n\le18\); 64 had \(n!U>P_{n,k}\), so the check included cases where the correction matters. The scan propagated the count intervals through simultaneous \(L\)-steps and tested protection against \((3+\sqrt5)/2\) by integer comparison.
