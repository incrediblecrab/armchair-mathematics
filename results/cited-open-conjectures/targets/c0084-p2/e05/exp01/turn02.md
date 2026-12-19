REPORT:

**The assertion is false in affine \(\widetilde A_3\).** Take \(J=\{s_1,s_2\}\) and the windows
\[
x=(3,2,1,4),\qquad z=(3,1,0,6),\qquad w=(6,4,-9,9).
\]
Both \(x,w\in M_J\): their first three entries are strictly decreasing. The full-interval degrees are
\[
d_w(x)=14=\ell(w),\qquad d_w(z)=15.
\]
Thus \(q_w(x)=0\) but \(q_w(z)=1\).

**Every eligible upward reflection neighbor of \(x\)** is listed below. The right reflection \(R_{ab}(k)\) replaces \((x_a,x_b)\) by \((x_b+4k,x_a-4k)\); its endpoint is also a left-reflection neighbor by conjugation.

| \((a,b,k)\) | \(y=xR_{ab}(k)\) | \(\ell(y)\) | \(d_w(y)\) |
|---|---|---:|---:|
| \((3,4,-2)\) | \((3,2,-4,9)\) | 10 | 14 |
| \((3,4,-1)\) | \((3,2,0,5)\) | 4 | 14 |
| \((1,4,0)\) | \((4,2,1,3)\) | 4 | 14 |
| \((1,3,1)\) | \((5,2,-1,4)\) | 6 | 14 |

**Independent subword certificate.** A reduced word for \(w\) is \((3,0,1,2)^3(0,1)\), with \(s_0\) acting on the right by \((a,b,c,d)\mapsto(d-4,b,c,a+4)\). Positions \(3,6,7,8,11\) give a reduced word for \(z\); the last three of those give a reduced word for \(x\). Hence \(x\le z\le w\).

Starting with \(I=\{e\}\) and updating \(I\leftarrow I\cup Is_j\) along the word for \(w\) gave all **420** elements of \(I_w\). For each degree above, I counted every \(v\in I_w\) differing from the tested window \(u\) in exactly two positions \(a<b\), with \(v_a\equiv u_b\pmod4\) and \(v_a+v_b=u_a+u_b\). These conditions characterize a reflection exactly. Filtering the neighbors of \(x\) by \(\ell(v)>\ell(x)=3\) and \(v_1>v_2>v_3\) gave the four rows, all of defect zero.

For contrast, for \(J=\{s_1,s_3\}\) and \(\ell(w)\le28\), all 19,016 zero-defect starts with positivity above had an eligible positive neighbor. It is the **adjacent** pair that yields the counterexample; this is not the maximal-parabolic setting of Corollary 1.6.
