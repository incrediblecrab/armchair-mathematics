REPORT:

The combined screen is valid: **any counterexample other than an even-order path must have both \(\Delta\ge5\) and cycle rank \(c=m-n+1\ge9\)**. In particular, a rank-six search cannot find one. No counterexample was found; the result supports \(R\ge\mathrm{rad}\) but does not prove it in the remaining range.

Write \(h=n-2\mathrm{rad}\), \(F=n-2R\), and \(M=\max(t,\Delta)\), where \(t\) is the leaf count. A violation requires \(h<F\le U=A_\Delta t+B_\Delta(c-1)\). For \(\Delta\ge3\) and \(c-1\le k\), using \(h\ge M-2\) gives the necessary condition
\[
f_k(x)=\sqrt2\,x-2+\frac{4(k+1)}{x+2}<k+2,\qquad x=\sqrt{2M}.
\]
For \(k=3\), \(f_3(\sqrt6)-5=2\sqrt3+8\sqrt6-23>0\). For \(k=7\), \(f_7(\sqrt{18})-9=(48\sqrt2-67)/7>0\). Both functions have positive, increasing derivative from their respective test points onward. Thus \(c\le4\) is excluded, and a violation with \(5\le c\le8\) needs \(M\le8\).

For \(3\le\Delta\le4\), the induced-path bound gives \(c\le(\Delta-1)(h+1)\le(h+1)^2\), so \(c\ge5\) forces \(h\ge2\). Retaining the outside-leaf correction in that bound gives
\[
h-F\ \ge\ (17\sqrt2-24)+(6\sqrt2-8)(h-2)>0.
\]
Degrees below three give only paths and cycles, already settled by their exact edge sums.

For the remaining **144 triples** \(5\le c,\Delta\le8,\ 0\le t\le8\), I compared \(U-J\) using rational enclosures of the radicals certified by integer squares. The rank-wise maxima increased with \(c\), lying respectively in \((-560,-559)\), \((-472,-471)\), \((-247,-246)\), and \((-22,-21)\), all divided by \(1000\). The unique overall maximum was at \((c,\Delta,t,J)=(8,5,4,3)\):
\[
\max(U-J)=4A_5+7B_5-3
=20-\frac{26\sqrt{10}+8\sqrt5}{5}<0.
\]
This closest triple is not a candidate graph: even its upper bound gives \(F\le U<J\le h\), the opposite of a violation.
