REPORT:

No counterexample. **The large-gap hypothesis holds with \(C=18\)** and natural logarithms. For every \(m\ge2\) and \(n\ge18m^{3/2}\log(2m)\),
\[
[x^d]\bigl(P_{m-1}P_{n+1}-P_mP_n\bigr)>0
\qquad(3\le d<m+n).
\]
The coefficients at \(d=2\) and \(d=m+n\) are exactly zero. This proves an unbounded region of Conjecture 1.3, not the full conjecture. For example, the exact cutoff from the certificate below gives positivity for **\(m=107\) and every \(n\ge55{,}573\)**.

**One split pays for all losses.** Write \(v=m-1,\ w=n,\ J=\lceil2\sqrt m\rceil\), and \(A(s,k)=P_{s,k}\). Using the branching bounds for \(L\) in the research log, if \(w\ge4m\) and \(j\ge J\), then
\[
L(w,j)\ge\frac{(w+1)j^2}{w+j^2}\ge2m> L(v,i).
\]
Thus for \(v+J<d<m+n\), every supported split is strictly positive. For \(3\le d\le v+J\), take \(h=\min(d-1,J)\) and \(i=d-h\). This split contributes at least \(A(w,h)\): if \(h=J\), the displayed bound gives a gap of at least one; otherwise \(i=1\), so \(L(v,i)=1\) while \(L(w,h)\ge2h-1\ge3\).

Every losing split has \(j<h\). Its total loss, summed over all such splits, is at most
\[
2v\,v!\,(h-1)^{2w}.
\]
Indeed \(L(v,i)\le2v-1\), the distinct \(i\)'s have total weight at most \(v!\), and \(A(w,j)\le j^{2w}\): by RSK, each of the two transposed tableaux is encoded by the row containing each label.

**Hook certificate.** Take the balanced \(h\)-row partition \(\lambda\) of \(w\), whose row lengths differ by at most one. Its multinomial coefficient is maximal, hence at least \(h^w/(w+h)^{h-1}\), since there are at most \((w+1)^{h-1}\) weak compositions. In the hook formula
\[
f^\lambda=\binom{w}{\lambda_1,\ldots,\lambda_h}
\frac{\prod_{i<j}(\lambda_i-\lambda_j+j-i)}
{\prod_{i=1}^h\prod_{a=1}^{h-i}(\lambda_i+a)},
\]
the numerator product is at least one and the denominator has \(\binom h2\) factors, each at most \(w+h\). Transposing the shape gives
\[
A(w,h)\ge(f^\lambda)^2\ge
\frac{h^{2w}}{(w+h)^{(h-1)(h+2)}}.
\]
Consequently, putting \(K=2v\,v!\) and \(E=(J-1)(J+2)\), it suffices that
\[
\left(\frac J{J-1}\right)^{2w}>K(w+J)^E. \tag{1}
\]
Replacing \(J\) by any \(2\le h\le J\) only improves this inequality.

**Universal cutoff.** Once (1) holds at \(w\ge4m\), it persists: \((\log K+E\log(w+J))/w\) is strictly decreasing there. For \(m\ge16\), set \(w_0=18m^{3/2}\log(2m)\). Then \(J\le9\sqrt m/4\), \(E\le11m/2\), and \(w_0+J\le(2m)^{5/2}\), the last bound following from \(\log(2m)\le m/4\). The log of the left side of (1) at \(w_0\) is at least \(2w_0/J\ge16m\log(2m)\). The log of the right side is at most
\[
m\log(2m)+\tfrac{11}{2}m\cdot\tfrac52\log(2m)
=\tfrac{59}{4}m\log(2m)<16m\log(2m).
\]

For \(m=2,\ldots,15\), exact integer comparison in (1) gave these first winning \(w\ge4m\), in order:
\[
50,\ 164,\ 168,\ 387,\ 392,\ 753,\ 759,\ 767,\ 1309,\ 1318,\ 1328,\ 2092,\ 2104,\ 2115.
\]
Each is below \(w_0\), checked without floating point by squaring and using the rational lower bound
\[
\log(2m)\ge \frac{56b}{81}+\frac{2(2m-2^b)}{2m+2^b},
\qquad b=\lfloor\log_2(2m)\rfloor.
\]
At \(m=3,n=163\), (1) still fails although \(163>17m^{3/2}\log(2m)\). Thus \(18\) cannot be reduced to \(17\) **for this sufficient inequality**; that failure is not a negative polynomial coefficient.

As a direct check from RSK hook counts, all **528** balanced-shape bounds through \(w=32\) passed. Among **396** tested interior degrees with \(d\le v+J,\ 4m\le w\le31\), **192** had negative splits, but the designated split beat their combined loss in **all 396**. The endpoint equalities for \(m\ge2\) follow from the unique decreasing and increasing permutations. For \(m=1\), with \(P_0=1\), appending the maximum separately gives \(P_{n+1}\ge_x xP_n\).
