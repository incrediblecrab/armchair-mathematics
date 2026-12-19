REPORT:

**The anchored neighbor-hit trade is ruled out.** For every \(r\ge1\), \(1\le u\le h\), and \(m\ge\max(3r+5,2h+1)\), it removes strictly more anchor members than it admits outsiders. Thus neither this quotient rule nor its full-fibre lifts give a counterexample. This does not settle the conjecture for other families.

Write \(k=3r+3\), \(L=k+2\), and \(B=\{0,\ldots,L-1\}\setminus\{r,2r+2\}\) in \(\mathbb Z/m\mathbb Z\). Let \(C=2^{m-k}\) be the canonical size, \(A\) the outsiders admitted, and \(R\) the anchor members removed. The tested family has size \(C+A-R\). It is translate-intersecting: two anchor members share \(B\), and for any other pair the required neighbor-hit counts sum to more than \(2h\).

**Exact trace results.** All **17,530** parameter tuples with \(1\le r\le8\), \(1\le h\le16\), \(1\le u\le h\), and \(\max(L,2h+1)\le m\le L+2h\) had \(A<R\). The largest family was \(3/4\) of canonical size. For each tested \(r\), the largest \(A/R\) was \(1/(2^{r+2}-1)\), attained at \((m,h,u)=(4r+5,r,r)\): exactly **one** outsider was admitted and **all but one** of the \(2^{r+2}\) anchor members were removed. Beyond \(m=L+2h\), each extra coordinate doubles every count without changing the ratios.

**Certificate for the remaining parameters.** Put \(d_s=|(B+s)\setminus B|\) and \(q_s=2^{-d_s}\). Conditional on the anchor, the neighbor-miss events are positively correlated. An outsider needs at least \(h+1\) hits, producing at least \(\lfloor h^2/4\rfloor\) hit pairs on the same side of the anchor. Hence
\[
\frac RC\ge\prod_{s=1}^h(1-q_s)^2,\qquad
\left\lfloor h^2/4\right\rfloor\frac AC
\le 2\sum_{s=1}^{h-1}(h-s)q_s .
\]
For \(r\le9\) and \(r\le h<2(k+10)\), the finite computation certified **353,702** threshold cases through \(m=L+2h\): 9,821 had no possible admission, 339,992 had strict loss by these rational bounds, and the remaining 3,889 had strict loss by exact cyclic trace.

The following bounds close the infinite ranges:

- **No admissions:** A missing point of \(B\) must be avoided by at least \(h+1\) neighbor shifts. Only \(m-k\) shifts in the whole group avoid that point, so admission requires \(m\ge L+h-1\). It also requires \(h\ge r\): otherwise the point belongs to an interval of \(h+1\) anchor positions, giving at least \(h+1\) shifts among \(-h,\ldots,h\) that contain it. When \(A=0\), the loss is strict because \(B\) itself is removed: its unique longest cyclic run rules out a nonzero period.
- **\(r\ge10,\ r\le h<2(k+10)\):** With admission possible, only the last positive shift can wrap, by at most one position. Thus \(d_s=s+2\) for \(s<r\), and \(d_s\ge r\) thereafter by counting the shifted terminal run (at \(s=r\), both internal holes are also hit). Consequently \(Q=\sum_{s=1}^h q_s\le 1/4+(5r+26)2^{-r}\le83/256\). The pair bound gives \(A/C\le Q\), whereas the union bound gives \(R/C\ge1-2Q\ge90/256\).
- **\(h\ge2(k+10)\):** No positive shift wraps and every \(d_s\ge3\), so \(R/C\ge(7/8)^{2h}>2^{-h/2}\). If \(H\) counts neighbor hits in a uniform subset, each coordinate occurs in at most \(k\) tested translates. Read-\(k\) Hölder gives \(\mathbb E[2^H]\le(2-2^{-k})^{2h/k}\). Since admission requires \(H\ge h+1\), this yields \(A/C\le2^{k-h-1+2h/k}<2^{-h/2}\).
