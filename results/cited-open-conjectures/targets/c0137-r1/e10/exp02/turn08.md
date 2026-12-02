REPORT: No counterexample found. For **568 of the 570** pairs \((pq,2pq)\) with distinct primes \(5\le p<q\) and \(pq\le4000\), the non-cyclotomic part is irreducible over \(\mathbb Q\). The two unfinished base irreducibility tests are \(pq=3991,3997\). More generally, **squaring the variable cannot create a split anywhere in this family**: a counterexample would require the stripped polynomial \(H(Y)\) itself to be reducible.

For the three requested pairs, the even extraction \(E(Y)=\sum_i[x^{2i}]\Phi_{pq}(x)\,Y^i\) had **no cyclotomic factor**, so \(H=E\) and the non-cyclotomic part is exactly \(2H(x^2)\). Here are certificates, with \(\Delta=H(x)H(-x)-H(x^2)\) and \(H(Y)=Y^{\deg H/2}T(Y+Y^{-1})\).

| \((n,m)\) | \(\deg H\) | Factor degrees of \(T\) modulo the indicated primes | Simple-root witness \((\ell,t,t^2-4\bmod\ell)\) | First coefficient of \(\Delta\) nonzero mod 4 |
|---|---:|---|---|---|
| \((505,1010)\) | 200 | \(2:(100)\) | \((17,13,12)\) | \([x^{54}]\Delta=-2\) |
| \((697,1394)\) | 320 | \(2:(4,5,7,14,38,92);\ 5:(2,158)\) | \((31,4,12)\) | \([x^{30}]\Delta=-2\) |
| \((1073,2146)\) | 504 | \(2:(67,71,114);\ 7:(2,9,10,14,217)\) | \((23,15,14)\) | \([x^{34}]\Delta=-2\) |

In each row, the modular partitions have no common nontrivial subset degree, proving \(T\) irreducible. The simple root lifts to \(\mathbb Q_\ell\), where the listed discriminant residue is a nonsquare. Thus \(Y^2-tY+1\) is irreducible over the trace field, proving \(H\) irreducible. A split of \(H(x^2)\) would then have the form \(B(x)B(-x)\) with \(B\) monic. Reduction modulo 2 gives \(B\equiv H\), forcing \(\Delta\equiv0\pmod4\), contrary to the last column. The three irreducible non-cyclotomic parts therefore have degrees **400, 640, and 1008**.

**Why the squaring obstruction persists.** Put \(a=(p+1)/2,\ b=(q+1)/2,\ u=a+b-1,\ K=2ab\). Direct even extraction gives
\[
E(Y)=\frac{N(Y)}{(1-Y^p)(1-Y^q)},\qquad
N(Y)=\sum_{e=0,u,a,b}\sigma_e(Y^e+Y^{K-e}),\quad
(\sigma_0,\sigma_u,\sigma_a,\sigma_b)=(1,1,-1,-1).
\]
The denominator satisfies \(D(x)D(-x)=D(x^2)\). From the four low terms \(1-x^a-x^b+x^u\), the first discrepancy for \(E\) is exactly \(-2\), at exponent \(a\) if \(a\) is even, \(b\) if only \(b\) is even, and \(a+b\) if both are odd. All reflected terms start later.

The only even-order cyclotomic that can affect this calculation is \(\Phi_{60}(Y)\). The order bound and finite check were as follows:

- At order \(2d\) with \(d\) odd, substituting \(Y=-z\) gives eight signed odd-order roots with sign sum \(\pm4\). If the relation decomposed, each minimal subrelation would have length at most six. Mann’s theorem then lets each be normalized into \(\mu_{15}\) without changing its signs. Exact enumeration modulo \(\Phi_{15}\) gave possible total sign sums \(\{-8,-6,-2,0,2,6,8\}\) for a decomposable relation of length eight. Thus the relation is minimal; Mann’s theorem and \(\gcd(a,b,u)=1\) give \(d\mid105\).
- At order divisible by four, conjugation \(Y\mapsto -Y\) isolates the pair with the unique minority-parity exponent \(c\in\{0,u,a,b\}\). It gives \(Y^{K-2c}=-1\), with \(K-2c\equiv2\pmod4\), so the order is \(4d\) with \(d\) odd. The other six terms, centered at \(c\), are three signed differences \(Y^v-Y^{-v}\) with odd \(v=e-c\) of collective gcd 1. If a prime \(\ell\mid d/\gcd(d,15)\), Mann’s theorem forces each minimal subsum into one exponent class modulo \(\ell\). At least one \(v\) is zero modulo \(\ell\): \(d\mid(K-2c)/2\), whose two factors are among the \(|v|\). Exactly one zero \(v\) isolates a nonvanishing difference; two isolate a singleton. Hence \(d\mid15\).

Reducing \(N\) modulo \(\Phi_k\) over the possible prime residues modulo \(2k\) for these twelve orders left only \(k=60\): one prime is \(\pm11\pmod{120}\) and the other is \(\pm7\) or \(\pm17\pmod{120}\). Odd-order cyclotomics are neutral since \(\Phi_k(x)\Phi_k(-x)=\Phi_k(x^2)\) for odd \(k>1\), and \(E(1)=1\). An even multiplicity of \(\Phi_{60}\) is neutral modulo 4; an odd multiplicity introduces a discrepancy already at \(x^2\), since \(\Phi_{60}(x)=1+x^2+O(x^4)\) while \(E\) has none there. Thus stripping cannot erase the obstruction.

In the finite scan, exact stripping found \(\Phi_{60}(Y)\) once in 19 cases and no cyclotomic factor in the other 551. All 570 failed the necessary mod-4 split test. The square-induced mechanism is ruled out; the evidence supports Nicol’s conjecture but does not prove it.
