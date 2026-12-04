REPORT: The quadratic exchange projection admits exactly the proposed generators. With \(A=\mathbb C[U,V]\), \(U=t+s^2\), and \(V=s+t^2\),
\[
A[h]=\mathbb C[s,t]
\quad\Longleftrightarrow\quad
h=\lambda s+a\ \text{or}\ h=\lambda t+a
\qquad(\lambda\in\mathbb C^\times,\ a\in A).
\]
This is a paper proof for arbitrary-degree \(h\), not a Lean proof of either `answer_P` or `answer_notP`.

**Pair ring.** For two points with the same \(U,V\), set \(S=s_1+s_2,\ d=s_1-s_2,\ T=t_1+t_2,\ e=t_1-t_2\). The two equations are \(e=-Sd\) and \(d=-Te\). Eliminating \(e\) gives \(d(1-ST)=0\). Saturating by \(d\) gives \(ST=1\), so the **closure** of the unequal-pair locus has ring \(\mathbb C[S,S^{-1},d]\); the open locus itself also inverts \(d\). On the closure,
\[
4U=S^2+d^2+2S^{-1},\qquad 4V=4US^2-S^4+S^{-2}.
\]
In particular \(U\) is algebraically independent over \(\mathbb C[S,S^{-1}]\), by its positive degree in \(d\).

**Divided difference.** Since \(t=U-s^2\) and \(V=s+(U-s^2)^2\) is monic quartic in \(s\), every \(h\) has a unique expression \(\sum_{i=0}^3 a_i s^i\) with \(a_i\in A\): reduction by the quartic gives existence, and the nonzero summands have distinct \(s\)-degrees modulo four over \(\mathbb C[U]\). Thus
\[
H=\frac{h_1-h_2}{d}
=a_1+a_2S+a_3\left(U+\frac{S^2-S^{-1}}2\right),
\]
since \(s_1^2+s_1s_2+s_2^2=(3S^2+d^2)/4\). If \(A[h]=\mathbb C[s,t]\), write \(s=G(h)\) with \(G\in A[Z]\). Factoring \(G(h_1)-G(h_2)\) gives \(d=dH Q\) for some \(Q\) in the closure ring. Cancelling \(d\) shows \(H\) is a unit **without** inverting \(d\). Consequently \(H=\lambda S^k\) for \(\lambda\in\mathbb C^\times,\ k\in\mathbb Z\).

**Exponent restriction.** Work over \(K=\mathbb C(U)\) and put \(z=S^2\). Then \(V=Uz-z^2/4+z^{-1}/4\). For any nonzero \(p\in K[V]\) of \(V\)-degree \(m\), the highest and lowest \(z\)-exponents of \(p(V)\) are exactly \(2m\) and \(-m\): only the leading term contributes at either extreme. Hence \(zK[V]\cap K[V]=\{0\}\) by parity of the highest exponent, and a Laurent monomial in \(K[V]\) must have exponent zero by comparison of both extremes.

Write \(H=a+bS+c(z-S^{-1})\), where \(a=a_1+Ua_3,\ b=a_2,\ c=a_3/2\). Under \(S\mapsto -S\), all three coefficients are fixed. If \(k\) is even, the odd part vanishes, giving \(bz=c\), hence \(b=c=0\). Now \(a=\lambda z^{k/2}\) forces \(k=0\), so \(h=a_0+\lambda s\). If \(k\) is odd, the even part vanishes, giving \(a=-cz\), hence \(a=c=0\). Now \(b=\lambda z^{(k-1)/2}\) forces \(k=1\), so \(h=a_0+\lambda s^2=(a_0+\lambda U)-\lambda t\). Conversely, recovering either \(s\) or \(t\) from \(h\) recovers the other via \(t=U-s^2\) or \(s=V-t^2\).

This exhausts the projection as a counterexample source: an ambient shift and scaling of the third coordinate reduces every generator to \(s\) or \(t\). The defining equation is then the graph \(V=s+(U-s^2)^2\) or \(U=t+(V-t^2)^2\), respectively. The argument does not address other projections, so \(P\) remains unsettled here.
