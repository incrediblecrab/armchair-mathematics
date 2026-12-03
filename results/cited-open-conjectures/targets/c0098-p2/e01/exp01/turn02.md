REPORT:

**The moment–secant obstruction proves \(D\ge p+2\).** Thus Conjecture 6.2.7 is true, and no counterexample exists. The stronger bound is attained.

Let \(A\) be a nonplanar \(p\)-set. Normalize four affinely independent points to \(0,e_1,e_2,e_3\). By Lemma 7.2, there is a least \(1\le r\le p-2\) for which \(M_r=\sum_{a\in A}(a\cdot X)^r\ne0\). Let \(G=\prod_{[v]}(v\cdot X)\), with one factor per determined direction, so \(\deg G=D\). If \(G(u)\ne0\), the \(p\) projections \(a\cdot u\) are distinct and hence exhaust \(\mathbb F_p\). Thus \(M_r(u)=\sum_{t\in\mathbb F_p}t^r=0\).

Consequently \(M_rG\) is a **nonzero polynomial** vanishing on \(\mathrm{PG}(2,p)\). By the vanishing ideal (7.17), write
\[
M_rG=\det(X^{[p]},X,U),\qquad \deg U_i=e=r+D-p-1.
\]
Nonvanishing forces \(e\ge0\). For any secant direction \(v\), choose an \(\mathbb F_p\)-basis \(b,c\) of \(v^\perp\). Substituting \(X=sb+tc\) gives the polynomial identity
\[
0=(s^pt-st^p)\det(b,c,U(sb+tc)).
\]
The first factor is a nonzero polynomial, so the second vanishes identically. Hence \(v\cdot X\mid v\cdot U\). Now if \(D\le p+1\), then \(e\le r\), and Lemma 7.3 applies directly: it gives \(U=qX\), making the determinant zero. This contradicts \(M_rG\ne0\). For \(p=2,3\) there is no nonplanar \(p\)-set.

**Exact sharpness check.** For any prime \(p\equiv1\pmod3\), put \(m=(p-1)/3\), let \(H=\{h\in\mathbb F_p^\times:h^m=1\}\), and take
\[
A=\{0\}\cup\{he_i:h\in H,\ 1\le i\le3\}.
\]
It contains the affine frame and has \(1+3m=p\) points. Its directions are exactly the three axes and \([e_i-he_j]\) for \(i<j,\ h\in H\): the ratio of two elements of \(H\) runs through \(H\), and the three coordinate pairs have distinct supports. Thus \(D=3+3m=p+2\).

Direct pair enumeration at \(p=7,13,19,31\) gave \(D=9,15,21,33\), respectively. Exact polynomial arithmetic gave \(r=m\) and \(e=r+1\) in each case: equality occurs **one degree beyond** Lemma 7.3’s cutoff. Independently, exhausting all 121 possible fifth points extending the normalized frame at \(p=5\) gave direction counts \(8,9,10\) with frequencies \(30,24,67\), respectively.
