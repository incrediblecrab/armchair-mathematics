REPORT: The odd-girth line gives a quantitative obstruction. Let \(G\) have \(n>0\) vertices, take \(D\ge\max(4,\Delta(G))\), and write
\[
k=\frac{D\alpha(G)}n,\qquad L=\log D,\qquad
\ell=\log(L/\log 2),\qquad B=\log(4/\log 2).
\]
Let \(g_v\) be the odd girth of \(G[N(v)]\), with value \(\infty\) for bipartite links. For every integer \(a\ge2\),
\[
\boxed{\quad
\frac{|\{v:g_v>2a-1\}|}{n}
\le \frac{16k}{L}\left(B+\frac{\ell}{a-1}\right).
\quad} \tag{1}
\]
In particular, if at least \(\eta n\) links have odd girth at least \(b\log\log D\), then taking \(a=\lfloor b\log\log D/2\rfloor\) gives
\[
\liminf_{D\to\infty}\frac{k}{\log D}\ge
\frac{\eta}{16(B+2/b)}>0.
\]
No clique-freeness assumption is needed for this obstruction.

**Ball peeling.** Let \(H\) have \(h>0\) vertices and odd girth greater than \(2a-1\). In any nonempty remaining induced graph, choose a root and form its balls \(B_0,\dots,B_a\). Some \(i<a\) satisfies \(|B_{i+1}|\le h^{1/a}|B_i|\), since the product of the growth ratios is \(|B_a|\le h\). The ball \(B_i\) is bipartite: an edge joining vertices of the same breadth-first depth parity would, with their tree path, give an odd cycle of length at most \(2i+1\le2a-1\). Keep the larger color class of \(B_i\) and discard \(B_{i+1}\). No kept vertex has a neighbor among the remaining vertices. Iterating therefore constructs an independent set of size at least \(h/(2h^{1/a})\).

**Entropy of the exposed link.** Write \(Z\) for the number of independent sets of \(H\), \(z=\log Z\), and \(\mu\) for their uniform mean size. Put \(C=2/\log 2\). All subsets of a maximum independent set are independent, so peeling gives \(h^{1-1/a}\le Cz\). Thus
\[
2h/z\le 2C(Cz)^{1/(a-1)}.
\]
Set \(t=z/(2h)\), which lies in \((0,1)\) since \(0<z\le h\log 2\). For a uniform independent set \(A\), Jensen's inequality and then summation over all subsets give
\[
t^\mu\le \mathbb E\,t^{|A|}
\le (1+t)^h/Z\le e^{ht-z}=e^{-z/2}.
\]
Taking logarithms yields
\[
\mu\ge\frac{z}{2\log(2h/z)}
\ge\frac{z}{2(B+\log(Cz)/(a-1))}. \tag{2}
\]

**From a mark to (1).** Choose a uniform independent set \(I\) of \(G\). At \(v\), expose \(I\) outside \(N[v]\), and let \(H\) be the induced graph on neighbors of \(v\) not blocked by the exposure. The equiprobable extensions inside \(N[v]\) are \(\{v\}\) and the \(Z\) independent sets of \(H\). Hence the conditional mean of \(D\mathbf1_{v\in I}+|N(v)\cap I|\) is
\[
S=\frac{D+Z\mu}{1+Z}.
\]
If \(H\) has odd girth greater than \(2a-1\), then
\[
S\ge \frac{L}{8(B+\ell/(a-1))}. \tag{3}
\]
Indeed, for \(Z<\sqrt D\) we have \(S\ge\sqrt D/2\ge L/2\), covering also the empty link. Otherwise \(z\ge L/2\) and \(S\ge\mu/2\). Apply (2): the function \(z/(B+\log(Cz)/(a-1))\) is increasing on \(z\ge L/2\), since \(B>1\) and \(Cz\ge2\). Substituting \(L/2\) gives (3).

If \(g_v>2a-1\), every exposure at \(v\) inherits this odd-girth bound. Meanwhile the sum of the unconditioned mean scores is
\[
\mathbb E\sum_{u\in I}(D+\deg u)\le 2D\alpha(G).
\]
Summing (3) over the qualifying vertices proves (1). The obstruction also applies with **average degree** \(d\to\infty\): delete vertices of degree greater than \(2d/\eta\). At most \(\eta n/2\) are deleted, so at least \(\eta n/2\) qualifying vertices remain, their link odd girths cannot decrease, and (3) applies with \(D=2d/\eta\). Since \(\log\log D=\log\log d+o(1)\), summing gives \(\alpha(G)=\Omega_{b,\eta}(n\log d/d)\).

**What failure would force.** For a uniform vertex and exposure, \(\mathbb E S\le2k\), so the probability of \(S>4k/\eta\) is at most \(\eta/2\). Suppose \(k\le\eta L/(64B)\). At any mark below that cutoff, the exposed link cannot be bipartite, by letting \(a\to\infty\) in (3). If its shortest odd cycle has length \(g\ge5\), take \(a=(g-1)/2\) in (3). Then
\[
\frac{\ell}{a-1}\ge\frac{\eta L}{32k}-B\ge\frac{\eta L}{64k},
\qquad
g\le 3+\frac{128k\ell}{\eta L}.
\]
The last bound also holds for \(g=3\). All but at most \(\eta n/2\) vertices admit such a low-score exposure. For \(K_4\)-free graphs the exposed link is triangle-free, so \(g\ge5\); its shortest odd cycle is induced, since a chord would split it into two cycles, one odd and shorter. Together with the marked vertex it gives an induced odd wheel in \(G\).

This rules out the proposed high-odd-girth regime, but does not rule out short odd wheels at almost every vertex. I have no contradiction in that remaining regime and no Lean proof of either `answer_P` or `answer_notP`.
