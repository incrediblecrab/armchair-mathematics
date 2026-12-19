REPORT: The \((p,3p)\) hypothesis is ruled out for every prime \(p\). In particular, \(\Phi_{503}+\Phi_{1509}\) is irreducible over \(\mathbb Q\), of degree \(1004\). The exact search found only \(W=N\) at the seed (1,010 nodes) and at all 166 primes \(5\le p<1000\). A parameter-independent computation extends that exclusion to every \(p\ge11\). This settles the tested family, not Nicol’s full conjecture.

**Uniform autocorrelation certificate.** Put \(D=2p+1\), and record the coefficients of \(W\) from its two ends as \(L_i=w_i\), \(R_i=w_{D-i}\), for \(0\le i\le p\). At step \(k\), let \(L,R\) be the prefix polynomials accumulated so far. Matching autocorrelation at lag \(D-k\) requires the next pair \((a,b)=(L_k,R_k)\) to satisfy
\[
a-2b=[z^k]\bigl((-2-z^2)(1-z+z^{p-1}+2z^p)-LR\bigr).
\]
Start with \((L,R)=(-2,1)\) and remaining squared-coefficient budget \(E=7\). Each pair costs \(a^2+b^2\). Since \(W(1)=0\), discard a prefix if \(|L(1)+R(1)|>E\) after updating.

For \(p\ge11\), exact enumeration through \(k=2\) gives just three prefixes:
\[
\begin{array}{c|c|c}
L&R&E\\\hline
-2-z^2&1-z&5\\
-2+z^2&1-z+z^2&4\\
-2+2z-z^2&1&2
\end{array}
\]
From the last two rows, the only survivor through \(k=8\) is \((L,R,E)=(-2+2z-z^2+z^3,1,1)\). Its product is exactly \((-2-z^2)(1-z)\). Thus it needs no correction before \(k=p-1\), and a nonzero pair at a matched lag costs at least \(5\), since \(a=2b\). At \(p-1\) the required correction is \(-2\); the only affordable pair, \((0,1)\), exhausts the budget with \(W(1)=2\).

In the first row, a first nonzero pair at any matched lag \(3\le t\le p-2\) exhausts the budget and must be \((2,1)\) to give \(W(1)=0\). But then \(W'(1)=2p+t<3(p+1)\), whereas \(WW^*=NN^*\) forces \(|W'(1)|=|N'(1)|=3(p+1)\) by comparing the quadratic terms at \(x=1\). With no such pair, the only completion is \((0,1)\) at \(p-1\) and \((0,2)\) at \(p\): precisely \(W=N\).

**Why this proves irreducibility.** For \(p\ge5\), Lemma 3.1 forces every reciprocal irreducible divisor of \(S=\Phi_p+\Phi_{3p}\) to divide \(x^{p-1}-1\). At any root \(\zeta\) of that polynomial, the identity \(\Phi_p(x)\Phi_{3p}(x)=\Phi_p(x^3)\) gives \(S(\zeta)=2\) if \(\zeta^3\ne1\), and \(S(\zeta)=p+1\) otherwise. Thus \(S\) has no reciprocal divisor of positive degree. If \(S\) were reducible, its constant term \(2\) would force a monic irreducible factor \(g\) with \(g(0)=\pm1\). Reversing it would produce the excluded alternative \(W=(N/g)\,g(0)g^*\ne N\).

Exact factorization covers the small primes: \(S\) is irreducible of degrees \(2,8,12\) for \(p=2,5,7\), respectively. For \(p=3\), \(S=(x^2+1)(x^4-x^2+x+2)\); removing the cyclotomic factor leaves the irreducible quartic.
