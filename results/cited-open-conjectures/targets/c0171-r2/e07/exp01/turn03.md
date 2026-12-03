REPORT:

**No counterexample.** The capped-component argument follows from Lemma 16 as printed. The exact integer screen leaves precisely the four reported triples, and every one forces \(R>\mathrm{rad}\). This verifies the proposed hypothesis; the earlier minimal-counterexample reduction, particularly \(M<11/2\), is an input to this audit.

**Bridge replacement.** Lemma 16 states \(R\ge \mathrm{diam}/2+\sqrt2-1\) for simple, undirected, connected graphs of order at least two. It has no parity or nonpath exception. Attaching a path of length \(L>\max(2,\mathrm{diam}(A))\) at \(x\) gives such a graph of diameter \(L+h\): its new tip is exactly \(L+h\) from a deepest vertex of \(A\). Write \(q=1/\sqrt2\) and \(a=1/\sqrt{d_x}\). Counting the cap edges gives \(R_{\rm cap}=W+aq+(L-2)/2+q\). Subtracting the lemma’s bound gives exactly
\[
W+aq-h/2-q\ge0.
\]
For \(h=0\) this is equality and replacement changes nothing. For \(h\ge1\), replacing the shallower side of a bridge by a path of depth \(h\) gives an old-minus-new \(R\) equal to this slack plus \((q-a)(q-1/\sqrt{d_y})\ge0\), since both bridge endpoints have degree at least two. Radius is preserved: eccentricities on the opposite side depend on the replaced side only through \(h\), and the minimum eccentricity on the replaced side is \(1+\mathrm{ecc}_B(y)\) both times.

**Order cutoff.** In the BFS tree rooted at a degree-\(d\) vertex, a path on \(2r\) vertices has at most two vertices per level. Select \(w=\max(0,2r-7)\) of its vertices at levels at least four. At most \(e=n-d-2r+2\) vertices lie outside both the path and the root’s closed neighborhood. For each selected \(v\), a vertex attaining the maximum degree \(U_v\) in \(N[v]\) has at most six path vertices in its own closed neighborhood. Each extra vertex can count for at most ten selected vertices: five levels, two per level. Thus \(\sum U_v\le5w+10e\). For \(w>0\), this is \(10(n-d)-5w-50\); since \(M\ge\sum 1/U_v\), Cauchy–Schwarz gives \(w^2<10M(n-d)\). This last inequality also holds for \(w=0\).

Now \(n^2\le2RdM<6d(w+7)\), using \(R<r\), \(2r\le w+7\), and \(M<6\). The identity
\[
4n^3-27d^2(n-d)=(2n-3d)^2(n+3d)
\]
then gives \(n<42+\sqrt{320n}<42+18\sqrt n\). In fact \(n\le403\): \((n-42)^2-324n\) is already \(148>0\) at \(404\) and increases thereafter. Hence the screen through \(511\) is sufficient.

**Exact replay.** Of 1,210,630 triples passing the initial scalar filters, 8,418 passed the local \(M\) bound. Requiring **one \(k\) to work for every \(j\)** rejected 790, 3,660, and 3,964 triples at their first successful \(k=0,1,2\), respectively. The four survivors have these rational certificates:

| \((n,d,r)\) | Upper bound on \(S=n-2R\) | \(n-2r\) | Lower bound on \(2(R-r)\) |
|---|---:|---:|---:|
| \((9,3,4)\) | \(37/49\) | 1 | \(12/49\) |
| \((11,3,5)\) | \(40/49\) | 1 | \(9/49\) |
| \((12,4,5)\) | \(94/49\) | 2 | \(4/49\) |
| \((13,3,6)\) | \(43/49\) | 1 | \(6/49\) |

These use at most \(n-2r+2\) leaf edges and \(\lfloor nd/2\rfloor\) edges total. For \(d=3\), the leaf and nonleaf contributions per edge to \(S\) are bounded by \(9/49\) and \(1/49\); for \(d=4\), by \(1/4\) and \(9/196\). All follow by squaring rational bounds \(1/\sqrt3>4/7\) and \(1/\sqrt2<5/7\). Even the smallest certified margin is strictly positive.
