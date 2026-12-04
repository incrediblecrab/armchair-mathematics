REPORT:

The root bounds close the entire \(k=5,\ n-s=13\) slice. For every \(s\ge4\),
\[
\operatorname{sat}(s+13,K_s\vee P_5)=\binom{s}{2}+13s+11.
\]
There is no counterexample in this slice. The computation does not settle the unrestricted conjecture.

Theorem 2.1 gives \(\operatorname{sat}(13,P_5)=11\). I also checked an attaining graph directly: take two disjoint double stars with leaf counts \((2,2)\) and \((2,3)\) at their respective pairs of centers. It contains no \(P_5\), and **all 67 missing-edge additions** create one. Proposition 2.3 gives the join upper bound, so an improvement requires \(m=e(\overline G)\ge68\). After universal-vertex reduction, the omission bound leaves \(D=8,9,10,11\).

**\(D=8,9\).** Exact integer enumeration of the root bounds gave only these tuples, in the log’s notation:

| \(D\) | Required \(X\) | Surviving \((h,S,q,b,T)\) |
|---|---:|---|
| 8 | \(\ge32\) | \((0,0,16,16,32)\), \((1,8,12,20,24)\) |
| 9 | \(\ge23\) | \((1,7,10,13,20)\) |

Every tuple violates the unique-cover bound \(b+T\le pD\). Each attains \(b=S+(p-h)p\), so every \(p\)-cover is independent and each nonmandatory member has degree \(p\). For distinct covers \(C,C'\), a vertex in \(C\setminus C'\) must therefore have all \(p\) neighbors in \(C'\setminus C\). The covers are disjoint, ruling out both \(h=1\) tuples.

The remaining \(D=8\) tuple forces \(H=K_{4,4}\) plus isolates. No isolate belongs to a four-cover, so none can cross; isolate-free reduction forces \(s=4\). For any repair let \(R\) be the eight omitted vertices and \(Y\) the nine retained ones. Writing \(i=e(F[R])\) and \(z=\sum_{v\in R}(8-d_F(v))\), omission slack gives \(i+z\le3\). Thus there are at most \(8+2i+z\le14\) host edges across the cut. At least \(8-2i-z\ge2\) omitted vertices have degree eight in \(F\) and no internal complement edge. Each such vertex has only one host neighbor in \(Y\); each of its eight nonneighbors in \(Y\) needs at least three common host neighbors in \(R\). That requires **24 distinct cut edges**, contradicting 14.

**\(D=10\).** The required \(X\) is 13. Both \(b\le2\) and the star case give \(X\le12\). At minimum cover size two, a tight vertex must start a \(P_4\) in \(J\): on its root repair neither endpoint can center, and neither spare vertex of \(B\) sees all centers. Thus \(J\) has no singleton, and if \(u\) vertices cannot start a \(P_4\), then \(X\le b+q-u\). The unique-cover case has \(q\le7\); intersecting covers give \(q\le8\); disjoint covers cannot support all \(s+2\ge6\) vertices of \(H\). I enumerated all isolate-free unlabeled \(J\) on ten vertices in this range: **1, 3, 17, 83** at \(q=5,6,7,8\), respectively. Combining the exact \(P_4\)-start counts with the cover bounds gave maximum upper bounds of **9** for unique covers and **10** for intersecting covers. Neither reaches 13.

**\(D=11\).** Here \(X\ge2\) is required. The \(p=1\) bounds give \(X\le1\) for empty \(H\) and for a spanning star; a single-edge \(H\) leaves complement isolates. This excludes the last degree.
