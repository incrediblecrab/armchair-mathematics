REPORT:

**No counterexample.** For every \(k\ge1\) and every spacing with the prescribed gaps, the three-run complement has exact maximum family size \(V=2^{3k+3}\), hence maximum density \(2^{-|B|}\). The family of all sets containing \(B\) attains it. At the seed \((n,s,k)=(27,9,2)\), the maximum is **512**, of density \(2^{-18}\). This rules out the proposed construction, not a counterexample for some other \(B\).

**Certificate.** For a hole \(X=G\setminus S\), write \(W(X)=\{t:X\subseteq D+t\}\). Two holes are compatible exactly when their witness masks meet. Choose a nonempty family member with minimum witness count \(m\), and call its mask \(P\). If \(m=1\), every hole lies in one block. If \(m=2\), let \(A,A'\) be its blocks and \(C=A\cap A'\). Fix a bijection \(f:A\setminus C\to A'\setminus C\). Pair each \(A\)-exclusive hole \(U\cup E\), where \(U\subseteq C\), with \((C\setminus U)\cup f(E)\). Their union contains the anchor but fits neither of its two blocks, so at most one of each pair can be chosen. Including all common holes gives at most \(V\).

**Exact census, \(1\le k\le12\).** For \(m\ge3\), I counted the pool of holes \(Y\) with \(|W(Y)|\ge m\) and \(W(Y)\cap P\ne\varnothing\). This is an upper bound, not an assumption that the pool is compatible. At the seed, the proposed six-point anchor has witnesses \(\{0,9,18\}\) and pool size **292**; the largest pool is **364**, at \(P=\{0,8,9\}\). Across all admissible spacings, the largest pool was exactly **\(23V/32\) for each of the twelve \(k\)**, attained at \(s=2k+5,\ n=3s-1,\ P=\{0,s-1,s\}\).

The census used run-span multiplicities and **30,602 congruence tables**. After translating an anchor point to zero, pool points lie in \(D-D\), and possible witnesses of nonempty pool holes lie in \(D-D-D\). Equality of their labels is determined by \(c+bs=0\bmod n\), with \(|c|\le C=3(k+1)\), \(|b|\le6\). Representatives through \(n=12C+6\) suffice: above \(12C\), two independent relations are impossible by the determinant bound, and moving \((n,s)\) along a single relation preserves its table.

**Uniform tail, \(k\ge13\).** Retain shifts losing at most 12 points of \(D\), and let \(r\) be their number. Per block, the number of omitted-witness incidences on nonempty holes is at most \(EV\), where \(E=155/8192\). Indeed, the number of positive-overlap shifts losing at most \(\ell\) points is at most \(5(2\ell+3)\): for \(\ell<k\) the longest run pins one of three target starts to within \(\ell\), and for \(\ell\ge k\) use \(|D-D|\le5(2k+3)\). Summing the cumulative bound against \(2^{-\ell-1}\) for \(\ell\ge13\) gives \(E\).

The retained masks require only \(\delta=3s-n\in[-28,28]\) and one case with no cross-run alignment. I counted all 58 geometries for \(13\le k\le25\). The normalized counts stabilize at \(k=25\): retained shifts exclude points only within 12 sites of either end of each run, so extending the middle does not change any retained-mask probability.

| Minimum witness count | Upper bound on nonempty family size, divided by \(V\) |
|---|---:|
| \(3\le m\le4\) | \(6973/8192\) |
| \(5\le m\le r\) | \(6535/8192\) |
| \(m>r\) | \(1085/2048\) |

For the first row, holes whose entire mask is retained in some containing block contributed at most \(6353V/8192\), by counting against the least-witness such anchor and assigning each hole to its first containing anchor block. All remaining holes cost an omitted incidence in one of the \(m\) original anchor blocks, adding at most \(4EV\). The middle row uses the per-block mass with at least \(m\) retained witnesses plus \(EV\); the last charges at least \(m-r\) omissions per eligible hole in its containing block. Even adding the empty hole, the largest tail bound is \(6973V/8192+1<V\).
