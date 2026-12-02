REPORT:

**The maximum gain is exactly zero for both proposed constructions, for every allowed parameter.** No counterexample results. The obstruction is stronger than a failed matching search: there are at least \(|E|\) star members that **every** exception loses. This rules out the hypothesis, not a counterexample from some other construction.

Write \(D=G\setminus B\). Call \(Q\subseteq D\) *private* if \(D\) is the only distinct translate of \(D\) containing \(Q\). Every exception \(e\not\subseteq D\) conflicts with every private \(Q\): no translate contains \(Q\cup e\). Thus if the private count \(P(D)\ge |E|\), every nonempty \(X\subseteq E\) has \(|N(X)|\ge |E|\ge |X|\), and \(X=\varnothing\) attains gain zero.

**Singleton exceptions.** Put \(d=|D|\), \(b=n-d\), and assume \(D-D=G\). A least frequent nonzero difference has multiplicity \(m\le\lfloor d(d-1)/(n-1)\rfloor\). Fix a pair realizing it. At most \(m-1\) other distinct translates contain that pair; adding one point of \(D\) outside each makes the resulting subset private. Counting its supersets gives \(P(D)\ge 2^{\lceil db/(n-1)\rceil-1}\).

A second bound comes from unordered differences up to sign. At least \(u=\max(0,n-1-\binom d2)\) pairs have a unique difference up to sign, excluding the self-inverse difference. Each such pair is private. Counting their supersets separately at each size gives
\[
P(D)\ge\sum_{j=2}^{d}\left\lceil
\frac{u\binom{d-2}{j-2}}{\binom j2}\right\rceil .
\]
Only six \((n,d)\) escape both bounds. The parameter check is finite: \(b\le(d-1)^2\), and the first bound suffices when \(b\ge d\ge20\), when \(d>b\ge8\), or when \(b\le7\) and \(n-1>b(b-1)\). For the six cases I enumerated all difference bases containing \(0,1\), which covers every base up to translation, and counted private subsets directly:

| \((n,d)\) | \((7,4)\) | \((10,5)\) | \((11,5)\) | \((11,6)\) | \((15,6)\) | \((16,6)\) |
|---|---:|---:|---:|---:|---:|---:|
| Minimum \(P(D)\) | 4 | 11 | 14 | 16 | 31 | 34 |
| \(|E|=n-d\) | 3 | 5 | 6 | 5 | 9 | 10 |

**Thickened Singer exceptions.** Normalize the unit step to \(1\), with \(n=q^2+q+1\) and \(D=A+\{0,\ldots,r-1\}\) for a Singer base \(A\). For \(r\ge2\), choose \(r+1\) points from each endpoint layer \(A,A+r-1\), including their common point in both choices. These at most \(2r+1\) points form a private subset: a translate missing either endpoint layer meets it in at most \(r\) points, and the only length-\(r\) window containing both endpoint indices is the original one. Hence \(P(D)\ge2^{|D|-2r-1}\).

For \(5\le q\le16\), exact evaluation using \(|D|\ge r(q+1)-\binom r2\) and \(|E|\le n2^{r-1}\) gave a minimum certified surplus of **2** over all allowed \(r\ge2\). For \(q\ge17\), \(2^q\ge n^2\), so \(2r\le q\); the endpoint layers alone give \(|D|\ge2q+1\), hence \(P(D)\ge2^q\ge |E|\). For \(q=2,3,4\), exhaustive normalized-base enumeration gave minimum exact surpluses \(P(D)-|E|\) of **0, 41, 325**, respectively, over \(r\ge2\). The case \(r=1\) is the singleton construction.

The Fano example is a genuine tie: for \(D=\{0,1,3\}\pmod 7\), all four outside singletons have the same full neighborhood, consisting of the three pairs in \(D\) and \(D\) itself. Taking all four leaves exactly eight family members, of density \(8/128=2^{-4}\), not more.
