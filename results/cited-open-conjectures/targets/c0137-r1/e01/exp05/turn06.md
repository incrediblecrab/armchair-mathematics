REPORT:

**No counterexample occurs for any of the 169 primes \(127\le p\le1217\), at any lift \(a\ge0\).** For every such \(p\), the entire sum \(\Phi_{4p\,2^a}(x)+\Phi_{6p\,2^a}(x)\) is irreducible over \(\mathbb Q\). Its cyclotomic product is \(C=1\), so the sum itself is the paper’s non-cyclotomic part.

**Exact certificate for the starting pair \((508,762)\).** Write \(F_p=\Phi_{4p}+\Phi_{6p}=x^{p-1}G_p(x+x^{-1})\), where
\[
G_p(T)=\frac{(2T-1)D_p(T)-T}{T(T-1)},\qquad
D_0=2,\quad D_1=T,\quad D_{k+1}=TD_k-D_{k-1}.
\]
The irreducible factor degrees of \(G_{127}\) modulo \(5\) are \(8,54,64\); modulo \(7\) they are \(1,9,24,92\). Their subset-sum sets intersect only at \(0\) and \(126\). Neither reduction loses degree, so \(G_{127}\) is irreducible over \(\mathbb Q\). Moreover, \(G_p(-2)=2\) and \(G_p(-2\cos(\pi/p))<0\). Thus \(G_p\) has a real root \(t\in(-2,2)\), and \(X^2-tX+1\) is irreducible over the real field \(\mathbb Q(t)\). For \(p=127\) this gives degree \(252\) for a root of \(F_{127}\), its full degree. The other bases were certified by exact rational factorization or the same modular degree-intersection test.

**Why this excludes every lift.** Since \(F_p(0)=2\) and \(F'_p(0)=1\), Hensel’s lemma gives a root \(\alpha\in\mathbb Q_2\) with \(\alpha\equiv2\pmod4\). For \(a>0\), \(X^{2^a}-\alpha\) is Eisenstein over \(\mathbb Q_2\), hence irreducible over \(\mathbb Q(\alpha)\). The degree tower therefore proves that \(F_p(x^{2^a})\), exactly the lifted sum, is irreducible whenever \(F_p\) is.

Two computations also restrict the untested primes. For every prime \(p\ge5\), the root-of-unity order sieve left 128 orders to check by exact division. Only orders \(4,6\) annihilated the *cleared numerator* of \(G_p\); at their traces \(T=0,1\), the actual quotient takes values \(1\pm p\), never zero. Thus no cyclotomic factor occurs. For \(p\ge127\), the root-annulus and Newton-sum sieve also excluded monic trace factors of degrees \(2,4,6,8,10\): the survivor counts were respectively \(19,165,1001,4877,20399\), exactly the counts of cyclotomic products in the reciprocal variable. Odd trace-factor degrees are impossible because \(G_p\bmod p=T^{p-1}+(T-1)^{p-1}\) splits into irreducible quadratics.

The lift search is therefore exhausted for the tested primes. A counterexample in the remaining range \(p>1217\) would already occur at \(a=0\) and would require a monic trace factor of degree at least \(12\). The evidence favors the conjecture in this family, but does not prove it for those primes.
