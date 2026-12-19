REPORT: The reciprocal-octic hypothesis is ruled out using the stated resultant bound. Exactly ten distinct equal-totient pairs have a reciprocal irreducible non-cyclotomic octic factor. In every case, stripping all cyclotomic factors and dividing by the octic **once** gave exactly \(1\). There was neither a second factor nor a repeated octic. This supports Nicol’s conjecture but does not prove it.

| Common totient | Unordered pairs | Cyclotomic part in each sum |
|---:|---|---|
| 8 | \((15,20),(15,24),(16,24),(20,24),(20,30),(24,30)\) | \(1\) |
| 12 | \((21,36),(28,36),(36,42)\) | \(\Phi_8\) |
| 16 | \((32,40)\) | \(\Phi_3\Phi_6\Phi_{12}\) |

**Coverage.** The power-sum bounds \((8,8,9,10)\) gave 4,793 integral monic reciprocal octics. Exact Graeffe coefficient inequalities certified \(M>4/3\) for 4,626. Of the remaining 167, 160 were reducible, five were cyclotomic, and two had a real root, so none could be a low-measure exception. The unit-resultant search therefore covered all 8,296 eligible pairs with common totient at least 8 and both \(h\le189\), including the smaller \(h\le88\) window for leading coefficient 2. A quartic trace sieve modulo 3 and 5 and an independent interpolation pass without that sieve recovered the same ten hits by exact division. The only possible nonunit-resultant pairs at these degrees, \((15,30)\) and \((17,34)\), both had residual \(2\).

**Exact certificate for the sole degree-16 hit:**
\[
\Phi_{32}+\Phi_{40}
=\underbrace{\Phi_3\Phi_6\Phi_{12}}_{x^8+x^4+1}
 \underbrace{(2x^8-3x^4+2)}_{F(x)}.
\]
Here \(F=x^4T(x+x^{-1})\), where \(T(t)=2t^4-8t^2+1\). Its reversal \(t^4-8t^2+2\) is Eisenstein at 2, so \(T\) is irreducible. Since \(T(0)=1\) and \(T(1)=-5\), it has a real root \(\alpha\in(0,1)\). Then \(\alpha^2-4<0\) is not a square in the real field \(\mathbb Q(\alpha)\), so the lift \(F\) is irreducible of degree 8. It is primitive and nonmonic, hence non-cyclotomic.
