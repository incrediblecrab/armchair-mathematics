REPORT:

**The satellite-clique family cannot refute Conjecture 1.** Exact computation gives the strict inequality \(R>\lambda_2+1\) for every admissible \((p,b,q,k)\). This does not settle the conjecture for other graphs.

Put \(t=bq\), \(w=\sqrt{p(k+t)}\), and \(x=\lambda_2+1\). Since \(x>k\ge q\), the given root equation yields
\[
x(x-k)=pk+pt\,\frac{x-k}{x-q}\le w^2.
\]
Thus \(x\le\lambda_{\max}(V)\) for \(V=\begin{pmatrix}0&w\\w&k\end{pmatrix}\).

Similarly, \(\lambda_1\le\lambda_{\max}(U)\) for \(U=\begin{pmatrix}2p-1&w\\w&k-1\end{pmatrix}\). Indeed, the ports induce \(K_{2p}\), the nonports induce disjoint cliques of order at most \(k\), and the adjacency block between them consists of two disjoint \(p\times(k+t)\) all-ones blocks, so its operator norm is \(w\). Splitting the Rayleigh quotient into ports and nonports gives the bound.

The **exact certificate** is the edge count \(m=p(2p-1)+k(k-1)+t(q-1)+2w^2\) and the identity
\[
2m-\|U\|_F^2-\|V\|_F^2=2\bigl(p-1+t(q-1)\bigr)\ge0.
\]
Since \(\det V=-w^2\ne0\), its second eigenvalue contributes strictly positively to \(\|V\|_F^2\). Hence
\[
2\lambda_1x\le\lambda_1^2+x^2
<\|U\|_F^2+\|V\|_F^2\le2m.
\]
The paper’s inequality \(m\le\lambda_1R\) now gives \(R>x\).

The gap can nevertheless approach zero. For \(p=b=q=1\), the root equation gives \((k+\sqrt{k^2+4k})/2<x\le k+1\), while the edge sum gives
\[
R=k-1+\frac1{k+2}+2\sqrt{\frac{k}{k+2}}+\frac2{\sqrt{k+2}}.
\]
Consequently \(R-(\lambda_2+1)\sim 2/\sqrt{k}\): these graphs approach equality from above.
