REPORT:
No counterexample. All three adjacent inequalities passed exact testing through row 401. They imply Conjecture 1.3 for every \(n\le400\), and the branching bounds extend this to every \(m\le106\) with **no upper bound on \(n\)**. The hypothesis looks promising; the three inequalities are not proved uniformly.

Using \(A(s,k)=F_k(s)-F_{k-1}(s)\) from Gessel’s determinant and \(B(s,k)=A(s+1,k)-A(s,k-1)\), I tested \(L=B/A\) by integer cross-multiplication. Counts below are **positive / zero / negative**, excluding the TP2 support edge.

| Adjacent comparison | Through row 201 | Through row 401 |
|---|---:|---:|
| TP2 minor | 19,900 / 0 / 0 | 79,800 / 0 / 0 |
| \(L(s,k+1)-L(s,k)\) | 19,900 / 0 / 0 | 79,800 / 0 / 0 |
| \(L(s+1,k)-L(s,k)\) | 19,700 / 200 / 0 | 79,400 / 400 / 0 |

Every additional TP2 support-edge minor was \(1\). The size-rate equalities were exactly \(k=1\) and \((s,k)=(2,2)\). The diagonal rate is \(L(k,k)=k^2-(k-1)^2=2k-1\).

The useful uniform RSK bounds were
\[
\max\!\left(2k-1,\frac{(s+1)k^2}{s+k^2}\right)\le L(s,k)\le 2s-1.
\]
In particular, writing \(v=m-1,\ w=n\), every unpaired split \(j>v\) has \(L(w,j)\ge2j-1>2v-1\ge L(v,i)\). For the extension to \(v\le105\), every large-row rate with \(w\ge400,\ j\ge21\) is at least \(176841/841>210\). Columns \(1\) through \(20\) satisfy the adjacent tests at all sizes. In a mixed pair \(i\le20<j\le v\), if \(L(w,i)<L(v,j)\), then throughout \(400\le s<w\),
\[
\frac{A(s+1,i)}{A(s,i)}
=L(s,i)+\frac{A(s,i-1)}{A(s,i)}
<2v\le210<L(s,j).
\]
Here the low-column fraction is \(<1\) at row 400 and nonincreasing thereafter by TP2. Thus the mixed TP2 minor propagates from row 400; otherwise both ordered terms are already nonnegative. At the interface \(n=400,\ 2\le m\le106\), direct full convolutions gave **47,355 positive coefficients and 210 endpoint zeros**.

The obstruction to a simple branching proof is real, but is **not** a counterexample: at \(k=2\), adding a box below the first row from shape \((1)\) to \((2)\) decreases the local rate by \(1/2\). After averaging, \(L(4,2)-L(3,2)=40/13-3=1/13>0\), and the actual coefficient is \([x^4](P_3P_5-P_4^2)=226-187=39\).

Combining the certified regions, any negative full coefficient must have **\(m\ge107,\ n\ge401,\ 22\le d<2(m-1)\), and \(r=m+n-d>(n+1)/2\)**. No candidate negative full coefficient emerged.
