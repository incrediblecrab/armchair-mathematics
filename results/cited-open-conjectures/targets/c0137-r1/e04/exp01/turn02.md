REPORT:

**No counterexample exists in the tested family.** For every pair of distinct odd primes \(p,q\), the non-cyclotomic part of \(\Phi_p+\Phi_{2q}\) is the irreducible polynomial
\[
\frac{x^{p+1}+x^p+x^{q+1}-x^q-2}{x^h-1},
\qquad h=\gcd(|p-q|,q+1).
\]
The exact lag computation rules out a nontrivial factor reversal without any bound on the primes. It does not settle Nicol’s conjecture outside this family.

Write \(N=(x^2-1)(\Phi_p+\Phi_{2q})\), \(D=\max(p,q)+1\), \(s=\min(p,q)\), \(g=|p-q|\), and \(t=[x^{D-1}]N\in\{-1,1\}\). A split would supply a monic non-cyclotomic factor with constant term \(\pm1\), since the sum is monic with constant term \(2\). By Lemma 3.1 this factor is nonreciprocal. Reversing it and normalizing the sign would therefore give a monic \(H\ne N\) with constant term \(-2\) and the same autocorrelation as \(N\).

The coefficient square-sum \(8\) forces exactly four nonconstant coefficients, all \(\pm1\). Modulo \(2\), the largest lag with odd autocorrelation is the distance between the extreme odd coefficients, so their exponents are \(s,D\). Lag \(D-1>D-s\) then fixes \([x^{D-1}]H=t\). Writing the remaining interior exponent as \(s+k\), the equalities \(H(1)=H(-1)=0\) force
\[
H=-2-tx^s+x^{s+k}+tx^{D-1}+x^D,\qquad 1\le k<g.
\]
Only lag \(1\) is still needed. Its value for \(H\) is
\[
t\bigl(1-\mathbf1_{k=1}+\mathbf1_{k=g-1}\bigr).
\]
For \(g=2\), only \(k=1\) is possible. For \(g>2\), the reference value for \(N\) is zero, attained only at \(k=1\). Thus **\(H=N\) in both prime orderings**, contradicting the required reversal.

For the exact stripping formula, Lemma 3.1 places every cyclotomic factor of the sum in \(x^g-1\), with multiplicity one. Since \(N\equiv2(x^{q+1}-1)\pmod{x^g-1}\), its gcd with \(x^g-1\) is \(x^h-1\). The sum is nonzero at \(\pm1\), so its cyclotomic part is exactly \((x^h-1)/(x^2-1)\). As a direct factorization check, both orientations of \(\{83,97\}\) gave \(\Phi_7\Phi_{14}\) and one degree-\(84\) non-cyclotomic irreducible factor, each with multiplicity one.
