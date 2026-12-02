REPORT:
No counterexample was found. **Every hook on either named core, and every hook on a connected core of outer width at most 10 with its top-right cell present, has a strictly positive linear coefficient for all integers \(p,r\ge0\).** This rules out the proposed negative-kernel mechanism on those families.

Here are the exact certificates for the two named cores. Write \(K(x)=\sum_j B_jx^j(1-x)^{d-j}\); omitted coefficients are zero.

| Core \(\lambda/\mu\) | \(d\) | Nonzero \(B_j\), in consecutive index order | Direct \([t]\Omega\) at \(p=r=2\) |
|---|---:|---|---:|
| \((9,8,7,6,5,3,1)/(5,3,1)\) | 16 | \(j=5,\ldots,10:\ (1,9,36,192,16,2)\) | \(16063/232792560\) |
| \((16,15,14,8,6,5,3,1)/(9,8,7)\) | 21 | \(j=12,13,14:\ (50,12,2)\) | \(389/637408200\) |

Exact root isolation found no interior roots. The endpoint multiplicities at \(0,1\) are respectively \((5,6)\) and \((12,7)\). The displayed coefficients certify positivity without root isolation: every summand is positive on \(0<x<1\). Thus every hook moment \(\int_0^1 x^p(1-x)^rK(x)\,dx\) is positive. Both displayed moments agreed with independent strict-chain counts on the extended diagrams.

The width-\(\le10\) computation tested **143,439** connected marked cores, excluding the twelve previously certified. Every kernel was nonzero and had nonnegative \(B_j\) at its actual degree; the largest degree was 18. To reproduce the test, split the ideal inclusion matrix at the mark as \(\left(\begin{smallmatrix}A&X\\0&B\end{smallmatrix}\right)\), with unmarked ideals first. The marked-chain sum gives \((1-x)AK+xKB=X\). Thus its monomial coefficient matrices satisfy \(H_0=A^{-1}X\) and \(H_{i+1}=H_i-A^{-1}H_iB\). For an entry of degree \(d\), its displayed-basis coefficient is \(B_j=\sum_{i=0}^j\binom{d-i}{j-i}(H_i)_{\mu,\lambda}\).

**Higher coefficients are also nonnegative throughout these hook families.** For the width-16 core, I checked every wider marked subinterval after removing common leading rows: all 15 blocks had nonnegative coefficients in the same basis elevated to degree \(2w-2\). Widths \(w\le10\) were already covered. A connected subinterval meeting both the hook and the core must contain their attachment cell, so it is itself a hook on one of the checked subcores. A connected subinterval confined to the added cells is a hook on a single cell; disconnected intervals have zero linear coefficient. Consequently every relevant entry of \(L=\log Z\) is nonnegative, and \([t^j]Z^t=L^j/j!\) gives the claim. This supports the conjecture but does not settle it for general skew shifted shapes.
