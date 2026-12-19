REPORT:

**No counterexample: \(\Phi_{2^a}+\Phi_{15r}\) is squarefree over \(\mathbb Q\) for every \(a\ge2\) and every prime \(37\le r\le73\).** This rules out the repeated-factor hypothesis for the entire family, not just for \(a\le13\). It does not rule out a split into distinct non-cyclotomic factors.

Write \(D=2^{a-1}\), \(\Phi=\Phi_{15r}\), and \(S=x^D+1+\Phi\). In all ten cases, \(\deg\Phi=8(r-1)\) is not a power of two, so \(S\) is monic. For \(2\le a\le13\), the characteristic-two screen excluded **86 of 120** pairs. All **34 survivors** had exact rational gcd
\[
\gcd(S,x\Phi'-D(1+\Phi))=1.
\]
Coprime reductions certify these gcds because \(S\) is monic. For \(r=41\), the certificate prime was 5 for even \(a\) and 3 for odd survivors. For \(r=47\), the primes for \(a=2,4,6,8,10,12\) were respectively \(5,7,7,11,7,7\). For \(r=53,59,71\), prime 5 certified every survivor.

**Certificate for \(a\ge14\).** For \(r=37,43,61,67,73\), no irreducible divisor of \(\Phi'\bmod 2\) survived any Frobenius residue class. For the other five primes, the table lists every surviving factor \(P\) and class \(a=a_0+k\deg P\), \(k\ge0\). Put \(q=x^2+x+1\). Each \(C\) is an exact cyclotomic divisor of \(S\) throughout its row.

| \(r\) | \(P\) | \(a_0\) | \(C\) | \((S/C)\bmod (4,P^2)\) |
|---:|---|---:|---|---|
| 41 | \(q\) | 14 | \(q(x^2)\) | \(3x^2\) |
| 41 | \(x^3+x+1\) | 14 | \(1\) | \(2x^3+2x^2\) |
| 41 | \(x^3+x^2+1\) | 15 | \(1\) | \(2(x^5+x^4+x^3+x+1)\) |
| 47 | \(q\) | 14 | \(q(x^8)\) | \(2x^3+x^2+2x+2\) |
| 53 | \(q\) | 14 | \(q(x^2)\) | \(2x^3+3x^2+2x\) |
| 59 | \(q\) | 14 | \(q(x^4)\) | \(2x^3+3\) |
| 71 | \(q\) | 14 | \(q(x^8)\) | \(2(x^3+x^2+x+1)\) |

The residues certify whole classes: in each row, repeated squaring modulo \((4,CP^2)\) verified that \(v=x^{2^{a_0-1}}\) satisfies \(v^{2^{\deg P}}=v\). Exact divisibility by \(C\) was checked by reducing \(D\) modulo each constituent cyclotomic order, which stays fixed along the row.

If a non-cyclotomic monic \(h\) occurred twice, some listed \(P\) would divide \(h\bmod2\), and \(h^2\) would still divide \(S/C\). Writing \(h=PU+2V\) gives \(h^2\equiv P^2U^2\pmod4\), forcing the corresponding table entry to be zero. **Every entry is nonzero.** Lemma 3.1 separately excludes repeated cyclotomic factors because the degrees are unequal.
