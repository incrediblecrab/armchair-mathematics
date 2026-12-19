REPORT:

**No counterexample.** For all 52 primes \(7\le p\le257\) and every \(t=3^a5^b\) with \(a,b\ge0\), the non-cyclotomic part is the entire sum
\[
\Phi_{15pt}(x)+\Phi_{30pt}(x)=2E_p(x^{2t}),\qquad
E_p(y)=\sum_j [x^{2j}]\Phi_{15p}(x)\,y^j.
\]
It is irreducible over \(\mathbb Q\) of degree \(8t(p-1)\). In particular, the proposed seed \((315,630)\) gives one degree-144 factor, not a split.

**Seed certificate.** Write \(E_7(y)=y^{12}T(y+y^{-1})\), where
\[
T(z)=1+z(z+1)(z^{10}-12z^8+53z^6-103z^4+80z^2-16).
\]
The factor degrees of \(T\) are \(2,10\) modulo \(2\) and \(6,6\) modulo \(3\). No proper rational factor degree is compatible with both. Exactly six of its twelve roots lie in \((-2,2)\), and neither endpoint is a root. An interior root makes \(z^2-4\) negative in a real embedding, proving \(E_7\) irreducible; the other six roots rule out cyclotomicity. Exact factorization found \(E_7(x^2),E_7(x^3),E_7(x^5)\) irreducible, of degrees \(48,72,120\). Capelli’s criterion then covers every height, since \(4\nmid 2t\).

**Larger range.** For every one of the 78,495 primes \(7\le p\le10^6\) and each \(q=2,3,5\), I found a simple root \(r\) of \(E_p\bmod\ell\), with \(\ell\le821\), satisfying
\[
q\mid\ell-1,\qquad r^{(\ell-1)/q}\not\equiv1\pmod\ell,\qquad
E_p(r^\ell)\not\equiv0\pmod{\ell^2}.
\]
The last check ensures the lifted root is not a root of unity; the power residue ensures it is not a \(q\)th power. Thus if \(E_p\) has just one non-cyclotomic factor of multiplicity one, that factor cannot split at any tower height. **A lift-induced counterexample is ruled out throughout this range.** Beyond \(p=257\), the base factorizations remain unresolved: a counterexample there would already occur at \(t=1\).
