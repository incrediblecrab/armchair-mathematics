REPORT:

No counterexample occurs in the requested range. For all **154 odd squarefree composite** \(r\le1500\) with \(\varphi(r)\le480\), and every prime \(p\mid r\), the non-cyclotomic part of \(\Phi_{rp}+\Phi_{2rp}\) was **irreducible in 343 cases** and **equal to \(2\) in the remaining two**, namely \(r=15\), \(p=3,5\). No cases are unfinished.

I formed \(\Phi_r(x)+\Phi_{2r}(x)=2E_r(x^2)\) and divided \(E_r\) exactly by every possible cyclotomic factor, with multiplicity. Writing \(h\) for the quotient, the lifted non-cyclotomic part is exactly \(2h(x^{2p})\): a number is a root of unity if and only if its \(p\)-th power is. Only \(r=15\) gave \(h=1\), with \(E_{15}=\Phi_{12}\).

For all 153 nonconstant cases, the base polynomial \(g(x)=h(x^2)\) was proved irreducible. Specifically, writing \(h(y)=y^dH(y+y^{-1})\), exact rational factorization found \(H\) irreducible. For a root \(z\) of \(H\), simple-root reductions certified that \(z+2,\ z-2,\ z^2-4\) were all nonsquares in \(\mathbb Q(z)\). Thus adjoining \(\sqrt{z+2}\) and \(\sqrt{z-2}\) gives a degree-four extension, precisely the field generated over \(\mathbb Q(z)\) by a root of \(X^4-zX^2+1\). For **every** one of the 343 lifts, a degree-one residue field then sufficed: at a prime \(\ell\nmid\operatorname{disc}(g)\), a root \(a\) of \(g\bmod\ell\) satisfied \(a^{(\ell-1)/p}\ne1\bmod\ell\), with \(p\mid\ell-1\). This rules out a \(p\)-th power in the root field and proves \(g(x^p)\) irreducible by Capelli’s criterion.

**Rebuildable example:** for \(r=57,\ p=19\), exact stripping gives
\[
\Phi_{1083}(x)+\Phi_{2166}(x)
=2\Phi_{24}(x)\Phi_{456}(x)\,h(x^{38}),\qquad
h(y)=y^{14}+y^{11}-y^{10}-y^7-y^4+y^3+1.
\]
Here \(H(z)=z^7-7z^5+z^4+13z^3-4z^2-4z+1\) is irreducible modulo \(2\). The simple root \(3\bmod13\) certifies \(z+2\) nonsquare; the simple root \(4\bmod5\) certifies both \(z-2\) and \(z^2-4\) nonsquare. Finally \(g(184)=h(184^2)\equiv0\bmod2357\), but \(184^{124}\equiv485\not\equiv1\bmod2357\). Thus the displayed cyclotomic factors are stripped and the remainder is irreducible over \(\mathbb Q\).

The proposed splitting mechanism is ruled out for these bases, even for any odd substitution exponent supported on their prime divisors, by the same binomial criterion. This supports Nicol’s conjecture in this family; it does not settle it outside the tested bases.
