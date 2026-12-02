REPORT:

No counterexample from repeated factors: \(\Phi_{973}+\Phi_{1251}\) and all 162 sums \(\Phi_{35p}+\Phi_{39p}\) for primes \(13<p\le997\) are squarefree over \(\mathbb Q\).

For \(S=\Phi_n+\Phi_m\), all three positive sieve signals gave genuine modular repetition, but each disappeared at another prime. The table gives the exact monic gcds of \(S\) and \(S'\).

| \((n,m)\) | \(\deg S\) | Gcd at the signaling prime | Squarefree certificate |
|---|---:|---|---|
| \((973,1251)\) | 828 | \(x^4-37x^3+19x^2-37x+1 \pmod{139}\) | \(\gcd=1\pmod 5\) |
| \((805,897)\) | 528 | \(x^4+6x^3+19x^2+6x+1 \pmod{23}\) | \(\gcd=1\pmod{17}\) |
| \((8785,9789)\) | 6000 | \(x^4+26x^3+76x^2+26x+1 \pmod{251}\) | \(\gcd=1\pmod{17}\) |

For the \((35p,39p)\) family, the three-way discriminant gcd was \(1\) at 160 primes. Its only nonconstant values were \(y^2-5\) at \(p=23\) and \(y^2+105\) at \(p=251\).

The sieve misses no repeated factor in this range. Writing \(t=x+x^{-1}\) and \((\Phi_{35},\Phi_{39})=x^{12}(A(t),B(t))\), reduction modulo \(p\) gives \(S=x^{12(p-1)}(A^{p-1}+B^{p-1})\). Here \(A,B\) are coprime and \(S(\pm1)=2\). Thus a repeated root would give a repeated root of \(A-yB\) for \(y=A/B\) with \(y^{p-1}=-1\). This forces \(\Delta(y)=0\) and, by Frobenius, \(\Delta(-y)=0\). Since \(S\) has leading coefficient \(2\), squarefreeness at any tested odd prime certifies squarefreeness over \(\mathbb Q\).

The repeated-factor hypothesis is therefore ruled out for these parameters. A split into **distinct** noncyclotomic factors remains untested.
