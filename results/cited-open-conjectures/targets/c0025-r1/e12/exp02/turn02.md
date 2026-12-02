REPORT:

No counterexample occurs for \(\mathrm{PSU}_n(2)\) acting on totally isotropic \(1\)-spaces for \(4\le n\le36\). The unique minimum is **\(\delta_4=19/45\)**: exactly \(10{,}944\) of the \(25{,}920\) elements fix none of the 45 isotropic lines. This exceeds \(89/325\) by \(434/2925\).

| \(n\) | Exact derangement proportion |
|---:|---:|
| 6 | \(4453/10395\) |
| 9 | \(8495190401/19490780925\) |
| 12 | \(24313260053943154997/55767282681989253375\) |

For every \(18\le n\le36\), the exact coefficients lie in \([0.435976901,\;0.435976902]\).

**Coefficient certificate.** Work modulo \(t^{37}\) and \(z^3-1\), with \(z\) recording a generator of the determinant group \(\mathbb F_4^\times\). Set \(A(x)=\sum_{m=0}^{36}a_mx^m\), where \(a_0=1\) and \(a_m=2^{m-1}a_{m-1}/(2^m-(-1)^m)\). The normalized coefficients compared were
\[
\delta_n=3[t^nz^0]\left(1+\frac{t(1+z+z^2)}{3(1-t)}\right)
\prod_{e=0}^{2}\frac{1+tz^e/3}{A(tz^e)}.
\]
Here \(A\) counts the full primary component for one eigenvalue. A simple linear factor gives a nonsingular eigenline. A repeated linear factor gives an isotropic eigenvector: either a nontrivial Jordan block supplies one, or the eigenspace is nondegenerate of dimension at least two and contains one. Thus replacing each full factor by its degree-zero and degree-one terms retains exactly the derangements. Taking \(z^0\) and multiplying by three conditions on determinant one; quotienting by the scalar center does not change which lines are fixed.

This excludes the specified actions throughout the tested interval, not larger dimensions or other actions. Question 2.24 remains undecided by this computation.
