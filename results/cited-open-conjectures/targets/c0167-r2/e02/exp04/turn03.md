REPORT:

**No counterexample exists in the proposed family.** All 53,774 parameter choices in the exact grid search had \(R>\lambda_2+1\). The following comparison proves the strict inequality for every admissible parameter, including complete port cuts with \(h>k\).

Let \(\mu\) be the least even integer at least \(\ell-r\), and write \(e=\mu-(\ell-r)\in\{0,1\}\). Construct an auxiliary graph \(H\) from one core and its ports: keep all core edges and attachments, and join each port to its \(\mu/2\) nearest ports in each cyclic direction. This is feasible because \(0\le\mu\le h-1\). The key comparison is
\[
R(G)>2R(H)\ \ge\ \lambda_1(H)+1\ \ge\ \lambda_2(G)+1.
\]
The middle inequality is Corollary 4 of the paper, applied to the connected graph \(H\).

**Randić comparison.** The marked degree is \(d_1=k-1+h\) in both graphs. The port degrees are \(d_G=a+\ell+r\) and \(d_H=a+\mu\). Put \(p=d_H^{-1/2}\), \(q=d_G^{-1/2}\). Counting edges, the core terms cancel and the exact difference factors as
\[
R(G)-2R(H)=ah(p-q)\bigl(p+q-2d_1^{-1/2}\bigr).
\]
Both factors are strictly positive. First, \(d_G-d_H=2r-e>0\). Second,
\[
2d_1-d_G-d_H=2(k-1-a)+2(h-1-\ell)+(2-e)>0.
\]
Convexity of \(d\mapsto d^{-1/2}\) therefore gives \(p+q\ge 2((d_G+d_H)/2)^{-1/2}>2d_1^{-1/2}\).

**Spectral comparison.** Put \(u=k-a\). On normalized indicators of the unmarked, marked and port cells, the odd and even blocks of \(A_G+I\) are respectively \(B(\ell-r)\) and \(B(\ell+r)\), where
\[
B(s)=
\begin{pmatrix}
u&\sqrt{ua}&0\\
\sqrt{ua}&a&\sqrt{ah}\\
0&\sqrt{ah}&1+s
\end{pmatrix}.
\]
The leading \(2\times2\) block has top eigenvalue \(k\). Coupling it to the port cell strictly raises the top eigenvalue, while interlacing bounds each block’s second eigenvalue by \(k\). Outside the cell indicators, core modes give zero; port modes are at most \(2\le k\) for independent matched ports, at most \(r\le k\) for clique ports with \(h\le k\), and zero for a complete clique-port cut of any size. Thus \(\lambda_2(G)+1=\lambda_{\max}B(\ell-r)\). Increasing the last diagonal entry gives
\[
\lambda_{\max}B(\ell-r)\le\lambda_{\max}B(\mu)\le\lambda_1(H)+1,
\]
as required.

The near-equality trend is real: for fixed \(h,\ell,r\), substituting \(k=t^3,\ a=t\) into the edge sum and the odd-block cubic gives
\[
R-\lambda_2-1=\frac{h(\ell+r+2)}{t}+O(t^{-2}).
\]
Removing cross edges shrinks the leading margin, but cannot reverse its sign. This rules out the hypothesis as a route to a counterexample; it does not settle the conjecture for other graphs.
