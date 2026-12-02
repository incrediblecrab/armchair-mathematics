REPORT:

**No counterexample.** For every \(m\ge2,\ c\ge5\), the KOH summands with largest part at most three, excluding \((3^m)\), supply **strictly more** than the residual gain \(R(k)\) at every rank \(c<k\le mc+2m-2\). In fact, two families of partitions already give a lower bound that never falls short, although it can tie.

The exact scan covered **1,071,856 ranks in 1,798 rectangles**: \(2\le m\le32\) and \(c\in\{5,\ldots,60,97,128\}\). The minimum restricted surplus was \(1\), attained at \((m,c,k)=(2,5,6)\). There the restricted gain is \(3\) and \(R(6)=2\). The adjacent coefficients of the full Gaussians are \((7,10)\) for \(G(6,5)\) and \((5,7)\) for \(G(3,10)\), giving full margin \((10-7)-(7-5)=1\).

**Residual identity.** Direct cancellation in the Gaussian product gives
\[
(1-q)^2\bigl(G(3,t)-q^6G(3,t-4)\bigr)
=(1-q+q^2)(1+q^{3t})-q^{t+1}-q^{2t+1}.
\]
After division by \(1-q\), the coefficients through \(\lfloor3t/2\rfloor\) are one on \([0,t]\setminus\{1\}\) and zero elsewhere. Telescoping with \(t=d-4j\), shift \(6j\), and \(d=mc\), gives exactly the stated \(R(k)\).

**Uniform interval bound.** Put \(A=\lfloor(3m-1)/2\rfloor\) and \(B=\lfloor3m/2\rfloor-2\). Each partition below contributes at least one unit of gain throughout its indicated integer interval:

| Partition | Indices | Interval |
|---|---:|---:|
| \((2^j,1^{3m-2j})\) | \(1\le j\le A\) | \([2j,cj]\) |
| \((3,2^j,1^{3m-3-2j})\) | \(0\le j\le B\) | \([6+2j,(j+1)c+2]\) |

These intervals follow from (23): multiplying by \(1-q\) cancels the longest geometric factor, whose negative endpoint is beyond the midpoint. In the second row, for \(j\ge1\), the remaining polynomial through the midpoint is
\[
q^{6+2j}[x+1]_q[y+1]_q,\qquad x=c-4,\quad y=c-4+(c-2)j.
\]
For \(j=0\) it is \(q^6G(2,c-4)\), which covers \([6,c+2]\).

Let \(N(k)\) count the table intervals containing \(k\). If \(c<k<6+2B\), the second-row intervals cover \(k\) without gaps, and \(A\ge\lfloor k/2\rfloor-1\). Hence
\[
N(k)\ge\lfloor k/2\rfloor-\lceil k/c\rceil+1
\ge\lfloor k/6\rfloor+1\ge R(k),
\]
where the middle inequality uses \(\lfloor k/2\rfloor-\lfloor k/6\rfloor\ge\lfloor k/3\rfloor\ge\lceil k/c\rceil\).

If \(k\ge6+2B\), all the intervals have started, so counting those not yet ended gives
\[
N(k)\ge3m-\lceil k/c\rceil-\lceil(k-2)/c\rceil.
\]
For \(k\le d\) this is at least \(m\ge R(k)\). For \(k=d+e\), \(1\le e\le2m-2\), it is at least \(m-\lceil e/2\rceil\ge R(k)\), since
\[
\lceil e/c\rceil+\lceil(e-2)/c\rceil
\le\lceil e/4\rceil+\lceil(e-2)/4\rceil=\lceil e/2\rceil.
\]

**Equality does not signal a failure.** The interval count tied \(R(k)\) at 66,711 tested ranks; an infinite family of ties is \(k=d,\ c\ge6\), where \(N(d)=R(d)=m\). But the displayed product for each \(j\ge1\) supplies a second unit beyond its table count on \([7+2j,(j+2)c-2]\). These intervals together cover \([9,\lfloor3m/2\rfloor c-2]\). The only rank \(k\ge9\) in the requested window they miss is \((m,c,k)=(3,5,19)\), where the exact restricted gain is \(5\) against \(R=1\). At the remaining low ranks \(6,7,8\), \(R\le2\): for \(m\ge3\) at least three table intervals contribute; for \(m=2\), two cover rank \(7\) where \(R=1\), and the omitted partition \((2^3)\) supplies an extra unit at ranks \(6,8\).

Thus the restricted-summand hypothesis holds throughout the proposed range, not just in the scan. Above that range \(R=0\) through the midpoint; below it, at \(k\le c\), the Gaussian product gives nonnegative margin by inclusion of partitions with parts in \(\{2,3\}\) among those with parts in \(\{2,\ldots,3m\}\). This rules out the entire \(c\ge5\) family as a source of counterexamples.
