REPORT:
**No counterexample.** The non-cyclotomic part was irreducible over \(\mathbb Q\) in all 54 specializations tested: all 13 simultaneous-prime fixed-gap cases for \(0\le k\le73\), and all 41 twin-prime cases \(q=p+2\) for \(3\le p\le1151\). The extra exponent collision on the twin branch did not produce a split. This is evidence against the hypothesis as a source of counterexamples, not a proof of Nicol’s conjecture.

**Exact certificates for the two starting cases.** Set \(S=\Phi_n+\Phi_m\), \(g=|\varphi(n)-\varphi(m)|\), and \(R=S/\gcd(S,x^g-1)\). By Lemma 3.1 this removes exactly the cyclotomic factors, with multiplicity. Since \(R\) is monic, has constant term 2 and has no real roots, a split would give a proper monic integer divisor \(D\) of even degree with \(D(0)=1\).

| \((n,m)\) | Removed factor | \(\deg R\) | Prime | Modular irreducible factors: \((\deg,f(0))\) |
|---|---|---:|---:|---|
| \((2343,2065)\) | \(x^4+1\) | 1396 | 31 | \((34,21),(82,17),(260,27),(313,14),(707,11)\) |
| \((1353,1505)\) | \(1\) | 1008 | 43 | \((2,22),(3,8),(5,19),(7,6),(11,10),(50,19),(930,34)\) |

In the first row, no nonempty even-degree subset has constant product 1 modulo 31. In the second, the only such subset consists of the degree-50 and degree-930 factors. Their values at 1 are 40 and 3 modulo 43, giving \(D(1)\equiv34\pmod{43}\). But \(D(1)\) must be a positive divisor of \(R(1)=2\). Thus neither starting case needs lifting.

The largest fixed-gap exclusion was \(k=73\), \((p,q)=(3527,2939)\), with \(\deg R=70516\). Modulo 2, a constant-1 divisor must omit the \(x^3\) block. The other four blocks are simple, of degrees \(37,392,21512,48572\); even degree rules out 37. The remaining three monic Hensel lifts have respective signatures \((f(0),f(1),f(-1))\) modulo 8 of \((5,5,5),(1,1,7),(5,1,7)\). Since \(D(0)=D(1)=D(-1)=1\), evaluation at \(1,0,-1\), in that order, rules out all three.

**The twin branch also admits an exact cyclotomic classification.** For every twin pair with \(p\ge41\), the removed product is
\[
\Phi_8^{[p\equiv7\pmod8]}\,\Phi_{40}^{[p\equiv39\pmod{40}]}.
\]
To bound the computation, let \(U=\Phi_{33}\), \(V=\Phi_{35}\). A primitive root \(z\) of order \(d\) dividing \(S\) has \(d\mid4(p+11)\). Thus \(t=z^{p+11}\) satisfies \(t^4=1\), and \(z\) annihilates
\[
X^{220}\bigl[U(tX^{-11})V(X)+V(tX^{-9})U(X)\bigr].
\]
This polynomial over \(\mathbb Q(i)\) has constant term 1 and degree at most 244, so \(\varphi(d)\le488\). The exact scan covered 958 orders and 816 admissible order–residue pairs. Apart from the two stated classes, the only numerator hit was at the cleared denominator \(d=35\); cancellation there would require both \(27-24q=0\) and \(-56+7q=0\). Direct computations on all 77 twin pairs with \(41\le p\le3000\) independently matched the classification: 59 had no cyclotomic factor, 14 had only \(\Phi_8\), and 4 had both. These last checks concern stripping, not irreducibility beyond \(p=1151\).
