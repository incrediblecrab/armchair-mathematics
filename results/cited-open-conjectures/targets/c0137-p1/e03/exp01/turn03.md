REPORT:
No counterexample. All **35** eligible kernels with \(a,b\le 65\) are irreducible over \(\mathbb Q[X,Y]\). In fact, a diagonal argument rules out this kernel factorization for **every pair of distinct odd indices**, without the squarefree or size restrictions.

The tested bases were \(15,21,33,35,39,51,55,57,65\); only \((35,39)\) was excluded for equal totients. In every case \(K(2,Y)\) retained its full \(Y\)-degree and was irreducible over \(\mathbb Q\), independently certified by modular factor degrees. For the seed,
\[
K(2,Y)=8727391\Phi_{15}(Y)+151\Phi_{35}(Y).
\]
Its reduction \(h\) modulo \(3\) has degree \(24\). Exact computation gave \(Y^{3^{24}}\equiv Y\pmod h\) and \(\gcd(h,Y^{3^j}-Y)=1\) for \(j=8,12\), certifying irreducibility.

**Why no odd pair can split.** The diagonal \(K(X,X)=2\Phi_a(X)\Phi_b(X)\) has degree equal to the total degree of \(K\). Thus every factor retains its total degree on the diagonal. By Gauss’s lemma, a nontrivial split would have exactly two positive-degree integral factors, with diagonals \(c\Phi_a\) and \(d\Phi_b\), where \(cd=2\). Swapping \(X,Y\) cannot exchange those factors, since their diagonals are not proportional; it fixes each factor, since its diagonal is nonzero. Both factors are therefore symmetric. Modulo \(2\), the diagonal of a symmetric polynomial contains only even powers: the off-diagonal monomials cancel in pairs. But one of \(c,d\) is odd, and for odd \(n>1\), \(\Phi_n\bmod 2\) cannot be a square because it divides the squarefree polynomial \(X^n-1\). This contradicts the split.

The uniform-kernel route is therefore ruled out here. There was no split factor to specialize; an exceptional factorization at \(Y=X^r\), including for \((555,1295)\), remains possible and was not tested.
