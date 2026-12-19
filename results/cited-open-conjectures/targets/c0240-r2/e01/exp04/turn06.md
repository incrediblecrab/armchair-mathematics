REPORT:

**No counterexample: the proposed exchange has gain exactly zero for every Singer order \(q\ge2\) and every \(r\).** The conflict graph has a matching of size \(\nu=|E|\). Thus adding any \(J\subseteq E\) costs at least \(|J|\) distinct canonical holes. The best family obtainable by this exchange has density \(2^{-|B|}\). This rules out the hypothesis, not counterexamples from other constructions.

For \(q=2,3,4,5\), I enumerated every perfect difference set normalized to contain \(0,1\), and every \(r>0\) with \(C\ne G\): respectively **4, 18, 16, 106 instances**. In 126 of the 144 instances, at least \(|E|\) canonical holes were covered by no translate of \(C\) other than \(C\) itself, so each conflicted with every exception. The other 18 had \(B=\{z\}\), where \(X\mapsto C\setminus(X\setminus\{z\})\) is an explicit matching: the matched union is \(G\).

One tight, rebuildable example is \(n=7,\ L=\{0,1,3\},\ r=1,\ C=\{0,1,2,3,4\}\). The five exceptions are \(\{0,6\},\{4,5\},\{5\},\{5,6\},\{6\}\). The five holes covered only by \(C\) are
\[
\{0,2,4\},\quad \{0,1,2,4\},\quad \{0,1,3,4\},\quad
\{0,2,3,4\},\quad C.
\]
Pairing the lists in order certifies \(\nu=5\); the optimal exchange leaves the canonical count at \(32\).

**Certificate for larger orders.** Write \(c=|C|,\ b=n-c\), and suppose \(r>0,\ b\ge2\). If \(a\) translates of \(L\) lie in \(C\), counting incidences and using that two distinct lines meet once gives \(a(q+1)^2\le c(q+a)\). Hence
\[
r+1\le a\le s=\left\lfloor\frac{cq}{b+q}\right\rfloor,\qquad
|E|\le K=\min\{ns,b(2s-1)\}.
\]
At most \(s-1\) distinct translates \(T\ne C\) of \(C\) contain \(L\). Choose one point of \(C\setminus T\) for each. Every hole containing \(L\) and these points is covered only by \(C\), giving at least \(2^{c-q-s}\) common conflicts.

For \(q=7,8,9,11,13\), exact comparison over \(2q+1\le c\le n-2\) gave \(2^{c-q-s}\ge K\) except in five cases. At \((q,c)=(7,15),(8,17)\), using both anchors \(L,L+1\) gives respectively \(127\ge114\) and \(255\ge146\) common conflicts versus \(K\), subtracting the overlap of holes containing both lines. The other three cases have \(b=2\). At most two shifts have a singleton deficit \(C\setminus T\); protecting those points and deleting two others gives at least \(\binom{c-2}{2}-(n-1)\) common conflicts. The comparisons are \(1322\ge166,\ 2274\ge222,\ 3651\ge286\).

For every \(q\ge14\), one anchor suffices uniformly: \(2\le b\le q^2-q\) gives
\[
cb-(2q-2)(b+q)=(b-2)(q^2-q-b)+b>0,
\]
so \(c-q-s\ge q-1\) and \(2^{q-1}>2nq\ge K\). Finally, \(C=G\) has no exceptions, and at \(r=0\) the \(2^{q+1}-q-2\) canonical holes of size at least two are common conflicts for all \(q^2\) exceptions.
