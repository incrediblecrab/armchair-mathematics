REPORT:

No counterexample. Across all indices \(n,m>1\) of unequal totient, the eight signed quartic templates give exactly one divisor hit, up to exchanging the indices: \(\{n,m\}=\{4,20\}\). Its exact certificate is
\[
S=\Phi_4+\Phi_{20}=x^8-x^6+x^4+2,\qquad
\gcd(S,x^6-1)=x^4+x^2+1=\Phi_3\Phi_6.
\]
The remaining quotient is \(x^4-2x^2+2\), irreducible by Eisenstein at \(2\). There is no second non-cyclotomic factor.

For \(F=x^4+ax^3+bx^2-ax+2\), the all-index sieve gave:

| \(b\) | \(a\) | Opposite residues modulo \(2^k\) |
|---|---:|---|
| \(-2\) | \(\pm1\) | None at \(k=16\) |
| \(-1\) | \(\pm1\) | None at \(k=16\) |
| \(-1\) | \(\pm2\) | None at \(k=8\) |
| \(-2\) | \(0\) | 3 pairs at \(k=32\) |
| \(-1\) | \(0\) | 16 pairs at \(k=32\) |

The two nonempty rows can be resolved without imposing an index cutoff. Write \(\Delta=\varphi(n)-\varphi(m)\). Both even quartics have all complex roots of modulus \(\rho=2^{1/4}\). At the inverse of such a root, use \(t=27/32>\rho^{-1}\). If the omitted Möbius binomials have exponents \(j\) with \(\sum_j t^j\le T<1\), their product, with either sign of each exponent, has modulus between \(1-T\) and \(1/(1-T)\).

**\(b=-2,\ a=0\).** The masks force either \((4A,20B)\) with \(\mu(A)=\mu(B)\), or \((12A,12B)\) with \(\mu(A)=-\mu(B)\). Here \(A,B\) are squarefree with all primes \(>63\). Modulo \(F\), the exact core identities are \(\Phi_{20}=-\Phi_4\) and \(\Phi_{12}^2=-1\). After removing the signed cores, the combined tail satisfies \(T\le 2t^{128}/(1-t)<1/1000\). By reciprocity this pins \(\Delta\) to the signed core degree difference exactly: changing it by even one multiplies the required modulus ratio by \(\rho\) or \(\rho^{-1}\).

Thus \(|\Delta|=6\) for \((4A,20B)\). If both extensions are nonempty, both totients are divisible by \(4\); if just one is nonempty, the gap exceeds \(6\). This leaves \((4,20)\). For \((12A,12B)\), the required gap is \(8\). At a 2-adic root of \(F\) of positive valuation, the correction to each signed core first differs from \(1\) at exponent \(2p\), with coefficient \(\pm1\), where \(p\) is the least extension prime. The corrections must agree, so nonempty extensions must share their least prime \(p\). Then \(4(p-1)\) divides both totients, contradicting the gap \(8\). An empty extension has correction exactly \(1\) and cannot match a nonempty one; two empty extensions have the same Möbius sign.

**\(b=-1,\ a=0\).** Every surviving pair has \(n=12A\), with \(A\) squarefree supported on primes \(\ge7\), and \(L=m/\operatorname{rad}(m)\ge14\). Here \(\Phi_{12}\equiv-1\pmod F\). At the root with \(v_2(x)=1/2\), the first correction for \(12A\) has exponent \(2p\), while \(\Phi_m-1\) first has exponent \(L\), both with unit coefficient. Thus \(A\) cannot be empty and \(L=2p\), where \(p=\min\{q:q\mid A\}\). In particular both totients are divisible by \(4\) and by \(p-1\). At the inverse complex root the combined tail satisfies
\[
T\le \frac{t^{14}}{1-t^2}+\frac{t^{14}}{1-t^{14}}<\frac{53}{125}<\frac12.
\]
Since \(\rho^4=2\), reciprocity gives \(|\Delta-4\mu(A)|<4\). Divisibility by \(4\) forces \(\Delta=4\mu(A)\), impossible because \(p-1\ge6\) divides \(\Delta\).

**Scope:** These templates are exhausted, but the stated endpoint argument does not cover every constant-term-\(2\) quartic. For example, \(\Phi_4+\Phi_5=x^4+x^3+2x^2+x+2\) takes values \(7\) and \(3\) at \(1\) and \(-1\), not divisors of \(2\). The result favors Nicol’s conjecture within the tested family; it does not rule out other quartics or prove the conjecture.
