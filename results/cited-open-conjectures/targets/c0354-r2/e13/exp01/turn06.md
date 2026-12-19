REPORT:

**No counterexample. Every one-top rectangle in the hypothesis is bounded by the better of two adjacent products, at every odd slack.** The bound allows arbitrary boundary families: it does not assume shifting, whole hole ranks, or a star. This rules out the proposed construction, not the general conjecture.

The exact scan covered **10,424,400** rectangles with ordered \(p,q\ge2\), odd slack at least 9, and \(n\le180\). The rank-by-rank bound left 99 survivors; none of the 58,226 rectangles at a tied product maximum survived. In all 99 cases, the joint boundary optimum was exactly the second-block star. The smallest survivor had \((n,p,q,x,k)=(153,7,31,11,47)\). Its rankwise bound exceeded \(M\), but its exact rectangle maximum was
\[
4{,}984{,}407{,}406{,}993{,}655{,}818{,}371{,}254{,}042{,}987{,}074{,}299{,}524{,}048
<
4{,}984{,}646{,}700{,}636{,}899{,}013{,}209{,}740{,}381{,}225{,}136{,}100{,}472{,}208=M.
\]

**Joint boundary certificate.** On the \(W\) possible hole sets, start at \(H\), draw a rank \(j\) with probability \(\binom aj/W\), then choose a uniform \(j\)-set disjoint from \(H\). This transition is symmetric: for disjoint sets of sizes \(h,j\), its entry is \(\binom aj/[W\binom{a-h}j]\), unchanged by exchanging \(h,j\). Put
\[
T=\frac{\mathbb E[j]}{a-x},\qquad z=\frac{k}{b-k}.
\]
All nonconstant eigenvalues of the hole transition have absolute value at most \(T\). Indeed, for two inputs differing by one swap, couple the outputs by that same swap. At output rank \(j\) they differ with probability \(j/(a-h)\), and then by just one swap. Thus the maximum within-rank change of any function contracts by at least the factor bound \(T\); functions constant on each rank are sent to constants. The identical argument gives bound \(z\) for the disjointness transition on second-block \(k\)-sets.

The product transition moves only between forbidden boundary pairs. Hence for a permissible boundary of density \(d\), its indicator has zero inner product with its transition, giving
\[
0\ge d^2-\max(T,z)d(1-d).
\]
If \(T\le z\), this gives \(d\le k/b\), attained by the second-block star. Including the bulk gives exactly the local product \(P_x\). In the \(n=153\) example, the comparison is \(719818657/1280103228<47/77\).

**Why the other case cannot win.** Write \(A_t(i)=\sum_{j=0}^i\binom{t+2i}{j}\) and \(P_i=2A_p(i)A_q(m-i)\). If \(T>z\), then \(x>0\). Set
\[
R=\binom{a-1}{x}/W,\quad u=p/a,\quad g=(1-T)/(1+T),\quad c=\frac{p-1}{a-1}R.
\]
Binomial counting gives \(R=1-2\mathbb E[j]/a\ge u\), so \(T=(1-R)/(1+u)\) and
\[
g=\frac{u+R}{2+u-R}\ge\frac{u+R}{2}\ge\sqrt{uR}\ge\sqrt c.
\]
Successive downward binomial ratios from \(\binom bk=D\) are less than \(z<T<1\). Summing the geometric bound gives \(1+2L/D\le1/g\). Pascal’s identity now gives the exact comparison
\[
P_{x-1}-\left(WL+WD\frac{T}{1+T}\right)
=\frac{WD}{2}\left[g-c(1+2L/D)\right]\ge0.
\]
Thus even when the second-block star is not certified optimal, the entire rectangle is bounded by \(P_{x-1}\le M\).
