REPORT:
**No counterexample found.** All 1,251 tested parameter choices had an exact sign-distribution certificate bounding the projected score by \(1\), including all 450 tests varying \(c\) and \(d_3\) independently near the planar boundary. The search returned ten distinct LP vertices. After expanding their orbits, every one had \(\beta_C=1\) by enumeration of all 32 Alice signs modulo negation, and every one was exactly a convex combination of normalized CHSH matrices. Thus **none of those ten matrices can violate Eq. (20), even with different vectors**.

**On a four-parameter region, the third direction provably gives no gain.** Write \(B=\sqrt{d_1^2+d_2^2}\), \((d_1,d_2)=B(\cos\rho,\sin\rho)\), and \((a,b)=\sqrt{1-c^2}(\cos\alpha,\sin\alpha)\). An exact 1,162-cell cover gave
\[
\max_{\beta_C(M)=1,\,V}\langle W,U^TMV\rangle_F=B
\]
whenever \(\tan(\alpha/2),\tan(\rho/2)\in[1/4,1/2]\) independently, \(0\le c\le1\), and \(0\le d_3/B\le1/5\). The two axis columns \((e_1\pm e_2)/2\) attain \(B\). Thus throughout this region the optimal projected score is **strictly below \(1\)** for \(d_3>0\).

**Compact replayable certificate.** On the matched slice
\[
(a,b,c)=\left(4\ell/5,3\ell/5,\sqrt{1-\ell^2}\right),\qquad
W=\frac{\operatorname{diag}(4,3,g)}{\sqrt{25+g^2}},
\]
the exact projected optimum is \(5/\sqrt{25+g^2}\) for **every** \(0\le\ell\le1\), \(0\le g\le3\). To replay the upper bound, divide \(W\) by that optimum and check \(g=3\); decreasing \(g\) only decreases each ray norm.

Order the four corner rows by \((y,z)=(--,-+,+-,++)\). Fix the first Alice sign to \(+1\), encode the five-sign tail in binary with \(-=0\), and order the coordinate-flip orbits by their least tail: \(0,1,3,4,5,6,7,12,13,15\). Use the following total orbit masses divided by 500, uniform within each orbit, and interpolate linearly between knots:
\[
\begin{array}{c|rrrrrrrrrr}
\ell=0   &42&1&24&2&263&2&28&80&57&1\\
\ell=1/2 &15&0&0&2&192&0&68&38&150&35\\
\ell=1   &12&0&9&3&0&0&25&68&178&205
\end{array}
\]
For \(h=(i,j,(h_{yz}))\), put \(P=\sum h_{yz}\), \(Q=\sum y h_{yz}\), \(T=\sum z h_{yz}\). With these masses the exact check was
\[
625\bigl(\mathbb E|s^Th|\bigr)^2\ \ge\
(20i+16\ell P)^2+(15j+9\ell Q)^2+225(1-\ell^2)T^2 .
\]
I independently regenerated all 3,254 primitive rays from the \(\binom{32}{5}=201{,}376\) five-hyperplane subsets. On each half-interval the squared gap is quadratic, so endpoints and any interior minimum suffice. Of the 6,508 ray–interval minima, 25 were zero; the least positive squared gap after division by 625 was exactly \(23643/10015625\). Chamber splitting extends the bound from rays to arbitrary columns.

The proposed gain near planar CHSH equality looks unpromising: in the certified region the axis pair remains exactly optimal, not merely numerically close. These are bounds for the specified projections; they do not settle the rest of the six-row family or Eq. (20) in general.
