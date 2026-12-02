REPORT:

**No counterexample occurs in the proposed range.** For all six eligible primes \(q\), the trace polynomial \(T\) is irreducible over \(\mathbb Q\), and so is its pullback \(\Phi_{3p}+\Phi_{5q}\), where \(p=2q-1\). No cyclotomic factors are removed. In particular, the non-cyclotomic part at \((831,695)\) is the entire degree-\(552\) sum.

| \(q\) | \((3p,5q)\) | \(\deg T\) | Sturm variations \(V(-2),V(2)\) | Roots in \((-2,2)\) | Primes certifying trace irreducibility |
|---:|---:|---:|---:|---:|:---|
| 139 | (831, 695) | 276 | 271, 5 | 266 | 5, 11 |
| 97 | (579, 485) | 192 | 189, 3 | 186 | 3, 5, 7 |
| 157 | (939, 785) | 312 | 307, 5 | 302 | 3, 5, 7 |
| 199 | (1191, 995) | 396 | 389, 7 | 382 | 3, 5, 7 |
| 211 | (1263, 1055) | 420 | 413, 7 | 406 | 3, 5, 7, 11, 13 |
| 229 | (1371, 1145) | 456 | 448, 8 | 440 | 3, 5, 7 |

**Trace certificate.** To rebuild \(T\), set \(C_0=2,\ C_1=t,\ C_{j+1}=tC_j-C_{j-1}\). Then
\[
T=\frac{C_p+1}{t+1}+\frac{C_{2q}+C_q+1}{t^2+t-1},
\qquad \Phi_{3p}(x)+\Phi_{5q}(x)=x^{\deg T}T(x+x^{-1}).
\]
Both divisions are exact. At \(q=139\), the modular factor degrees are \((12,43,66,155)\) modulo \(5\) and \((5,21,56,82,112)\) modulo \(11\). Their subset sums have no common value from \(1\) through \(138\). A proper rational factorization would have a factor in that range whose degree survives both reductions, since neither prime divides the leading coefficient \(2\). The listed primes give the same empty intersection through \(\lfloor\deg T/2\rfloor\) in every row.

**Why the pullback cannot split either.** Each Sturm count supplies a real root \(\alpha\in(-2,2)\). In the real field \(\mathbb Q(\alpha)\), the negative element \(\alpha^2-4\) cannot be a square. Thus \(X^2-\alpha X+1\) is irreducible there, and its root has degree \(2\deg T\) over \(\mathbb Q\), the full degree of the sum. The sum is primitive with leading coefficient \(2\), so it is not a rational multiple of a cyclotomic polynomial. This rules out the hypothesis throughout the specified range, not Nicol’s conjecture in general.
