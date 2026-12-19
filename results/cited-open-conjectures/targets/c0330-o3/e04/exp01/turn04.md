REPORT:

**No counterexample.** The two edge charges are valid and disjoint, including when a repaired copy can use the root. The integer inequalities alone do **not** eliminate every profile: three profiles survive at \(t=2\), and three triples survive at \(t=4\). The residual graph arguments eliminate all six. Using the supplied \(s=3\) theorem and upper bound, the audit therefore gives a proof of the conjectured equality, not just a bounded search with no hits.

**Reduction.** Write \(B(j)=\binom j2\), \(m=n-s\), and \(q=m-\operatorname{sat}(m,P_k)\). Fix \(k,m\) and take the least \(s\) admitting a strict win \(G\); then \(s\ge4\). Its complement \(J\) has no isolate. Indeed, deleting a universal vertex preserves saturation for the target with one fewer center: in a repaired copy, a universal vertex on the path can exchange roles with a center, and if it is outside the copy one can simply discard a center. Deletion also preserves the edge deficit. The case \(m=k\) is impossible: any repaired copy is spanning, so at least \(s-2\) centers were already universal before repair.

Every missing edge needs an \(s\)-clique in the common \(G\)-neighborhood of its endpoints, because the new edge must occur in the repaired copy and every target edge belongs to a \(K_{s+2}\). Root \(J\) at a maximum-degree vertex \(v\), put \(A=N_J(v)\), \(d=|A|\), and let \(W\) be the remaining \(s+t\) vertices, where \(t=m-1-d\). Repair of \(va\) gives an independent \(s\)-set in \(F=J[W]\) avoiding the mask \(N_J(a)\cap W\). Thus \(t\ge0\), and every mask is contained in a size-\(t\) vertex cover of \(F\).

Let \(f=e(F)\), \(h\) be the sum of mask sizes, and \(b=e(G[A])\). Strict improvement means \(e(J)\ge B(m-1)+q\). Since \(e(J)=B(d+1)-b+h+f\), and each row's \(G[A]\)-degree is at least its mask size by maximality of \(d\),
\[
R=(t-1)d+B(t)+q,\qquad h/2\le b\le f+h-R.
\]
Let \(M\) be the intersection of all size-\(t\) covers, \(L=t-|M|\), and \(P=\sum_{w\in M}d_F(w)\). Each vertex outside \(M\) is omitted by some cover, so \(\Delta(F-M)\le L\); also \(F-M\) has a cover of size at most \(L\). Hence \(f\le P+L^2\). At \(w\in M\), write \(p=d_F(w)\) and \(x=|N_J(w)\cap A|\). Then \(p+x\le d\), and each row uses at most \(L\) slots outside \(M\). Consequently
\[
h\le td-P,\quad P\ge 2R-td-2L^2,\quad
(L-2)d+t(t-1)+2q\le2L^2.
\]
Keeping one mandatory vertex's \(p+x\) explicit rather than bounding it by \(d\) gives \(b\le p+x+L^2-B(t)-q\).

**The pivotal charge.** Fix that vertex \(w\), its spoke set \(X=N_J(w)\cap A\), and \(r=p+1-t\ge1\). There are only \(s-r\) vertices in \(W\) adjacent to \(w\) in \(G\). For each \(a\in X\), repair of \(wa\) cannot use \(v\) in its common clique, since \(va\notin E(G)\). It therefore charges at least \(r\) edges from \(a\) to \(A\setminus X\). These \(rx\) crossing edges are distinct.

For \(r\ge2\), repair an incident \(F\)-edge at \(w\). Its common clique needs at least \(r\) vertices outside \(W\). It cannot use \(v\): that would require also using a vertex of \(A\), incompatible with \(v\). Thus it charges a clique of order \(r\) **inside** \(A\setminus X\), disjoint from the crossing charges. For \(r=1\), the root really can be essential, but the internal charge is \(B(1)=0\). This proves
\[
b\ge B(r)+rx,\qquad
B(p-t)+(p-t)x\le t+L^2-B(t)-q. \tag{*}
\]
The exact local test at \(s=4,t=2,d=5\) attained \(B(r)+rx\) for every \(1\le r\le4\) and \(0\le x\le5-r\). In the \(r=1\) test, all **3,264** accepted local configurations needed the root for the designated incident repair. Excluding the root unconditionally would have been an error.

**Path inputs and degree threshold.** Only lower bounds on \(q\) are needed: \(q\ge1\) throughout, \(2q\ge m-3\) for \(k=3,4\), and \(q\ge2\) for \(k=5,m\ge8\). For \(k\ge6\), the supplied \(q=\lfloor m/a_k\rfloor\) gives \(q\ge1\) starting **at** \(m=a_k\); also \(a_k\ge10\). For small \(k\), matchings, a triangle plus a matching for odd-order \(P_4\), and \(K_2\) plus a double-star with at least two leaves per side for \(P_5,m\ge8\) give the needed bounds. Exact enumeration gave \(q=1\) for \(P_4\) at \(m=5\) and for \(P_5\) at \(m=5,6,7\). At \(m=8\) the six-edge \(P_5\) construction repaired **22/22** missing edges. The threshold trees at \((k,m)=(6,10),(7,14)\) repaired **36/36** and **78/78**, respectively.

A repaired copy omits \(m-k\) vertices and contains at most \(B(k-1)+1\) original complement edges. Thus
\[
(d-k+1)(d-k+2)\ge t(t-1)+2q-2.
\]
For \(t\ge2\), \(m>k\) gives \(d\ge k-t\), excluding the negative branch. Hence \(d\ge k+t-2\), strictly if \(q>1\). The path bounds give \(d\ge t+2\) throughout and \(d\ge t+4\) for \(k\ge5\); at \(k=5\) the initial bound already forces \(m\ge8\). For \(t=2,3\), \(q=1\) requires \(k\ge6\) and \(d\ge7\), using \(m\ge10\) at \(t=2\).

**Unbounded integer exhaustion.** For \(t\ge4,L\le1\), the lower bound on \(P\) exceeds \((t-L)(t-1)\), forcing \(p\ge t\), while the right side of (*) is negative. For \(2\le L<t\), feasibility requires
\[
2L^2-(L-2)(t+1)-t(t-1)-2q\ge0.
\]
This convex quadratic is negative at both endpoints: its values are \(8-t(t-1)-2q\) and \(5-t-2q\).

Thus \(L=t\), and \(f\ge R-td/2>t(t-1)\). Since \(\Delta(F)\le t\), the minimum cover size must be \(t\). In this situation \(s\le t\): an \(F\)-isolate could occur in no minimum cover, receive no spoke, and would be a \(J\)-isolate. The maximum independent sets therefore have union \(W\) and empty intersection: the union is \(W\) because \(M=\varnothing\), and each vertex has a neighbor belonging to some maximum independent set. Hajnal's inequality gives \(2s\le|W|=s+t\). This same implication applies at \(t=2,3\) whenever \(L=t\) and the minimum cover size is \(t\).

Summing degrees on \(W\) now gives \(2R\le2f+h\le(s+t)d\), so
\[
t(t-1)+2q\le2d,\qquad (t-2)d\le t^2+t-2q.
\]
For \(k\le4\) these imply the incompatible \(d\ge t^2-2\) and \((t-1)d\le t^2+2\). Otherwise \(d\ge t+4\) forces \(t\le8-2q\). The **complete** residual list \((t,d,q)\) is \((4,8,1),(4,9,1),(4,8,2)\), all with \(s=4\).

For \(t=2,3\), I independently eliminated \(d,f,h,b\) and all mandatory spoke multiplicities by exact rational Fourier–Motzkin elimination, **without bounding \(d\)**. The degree tuples are finite by (*), and \(2q\le P+2L^2-t(t-1)-(t-2)d\). When \(L=t\), \(s>t\) forces a cover of size at most \(t-1\), hence \(f\le t(t-1)\). Of 34 degree/deficit tuples tested, none survived at \(t=3\). At \(t=2\) the only survivors had \(q=1\):

| \(L\) | Mandatory \(F\)-degrees | Forced \((f,h,b)\) |
|---:|---|---|
| 0 | \(2,2\) | \((4,\,2d-4,\,d-2)\) |
| 1 | \(2\) | \((3,\,2d-2,\,d-1)\) |
| 2 | none | \((2,\,2d,\,d)\) |

**Residual graphs.** At \(t=0\), \(W\) consists of \(J\)-isolates. At \(t=1\), nonempty \(F\) must be a spanning star: a singleton cover cannot contain an isolate. Its hub violates (*). If \(F\) is empty, the \(h\) nonempty rows each miss one color in \(W\), and all \(s+1\) colors occur. Differently colored rows must be within distance two in \(G[A]\) by the common-clique test. Hence all colored rows are in one component, and \(h-1\le b\le h-q\) forces a tree on precisely those rows. Diameter endpoints at distance at least three must have the same color; at most two vertices lie within distance two of both, allowing at most three colors. In the remaining star, choose two leaves of distinct colors different from the center's. Their only possible common neighbors are \(s-1\) vertices in \(W\) and the center, which misses its own color among those vertices. There is no common \(s\)-clique.

At \(t=2\), each table row fails for a different reason:

- **\(L=0\):** At each mandatory vertex, \(b=x=d-2\). Its \(x\) distinct crossing charges exhaust all edges of \(G[A]\), so each spoke row has degree one. The two spoke sets cannot overlap, since row degree is at least mask size. This requires \(2(d-2)\le d\), but \(d\ge7\).
- **\(L=1\):** Outside the mandatory vertex there is one \(F\)-edge. Every cover's remaining slot is one of its endpoints. Only those two endpoints and the mandatory vertex's two \(F\)-neighbors can avoid isolation outside \(M\), but there are \(s+1\ge5\) vertices there.
- **\(L=2\):** \(F\) is \(P_3\) plus isolates. Every mask is a two-cover and \(G[A]\) is 2-regular. Some row uses both leaves, since the hub can receive at most \(d-2\) spokes. Each of the \(s-1\) isolates requires a distinct row pairing it with the hub. Such a row has a disjoint mask from the both-leaves row. If they were nonadjacent, at most \(s-2\) common vertices could come from \(W\), requiring two *adjacent* common row neighbors. Each would then have degree at least three. Thus the both-leaves row needs at least \(s-1\ge3\) neighbors, also impossible.

Finally, at \(t=s=4\), \(15\le f\le16\) and \(\Delta(F)\le4\). Exact enumeration with a fixed four-cover gave **96** labeled graphs with an internal cover edge, all with a *unique* cover, contradicting \(M=\varnothing\). The remaining **17** were \(K_{4,4}\) and its 16 single-edge deletions; their only four-covers are the two sides. Assign each mask to a containing side. Total omissions are \(4d-h\le4d-2(R-f)\le2\). On each side choose a never-omitted vertex of \(F\)-degree four. Their edge has **only \(v\)** as a common \(G\)-neighbor: every row misses at least one endpoint, and no vertex of \(W\) sees both. Across all **629** labeled graph/omission-set pairs, the minimum number of such obstructed edges was **three**.

No feasible numerical profile yields a saturated host. The strict-win hypothesis is eliminated under the paper's missing-edge definition.
