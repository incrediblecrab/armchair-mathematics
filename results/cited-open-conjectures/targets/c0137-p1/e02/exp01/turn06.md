REPORT:

**No counterexample.** For all 33 primes \(7\le q<1000\) such that \(p=2q-1\) is prime, the entire sum \(S_q=\Phi_{3p}+\Phi_{10q}\) is irreducible over \(\mathbb Q\). Its factorization is one primitive non-cyclotomic factor \(S_q\), with multiplicity one and no cyclotomic factors to remove.

Here are exact certificates for the four requested pairs. Each modular entry gives the prime followed by the irreducible factor degrees of the trace polynomial \(T_q\).

| \(q\) | \((n,m)\) | \(\deg S_q\) | Modular trace factor degrees |
|---:|---|---:|---|
| 79 | \((471,790)\) | 312 | \(3:(4,27,29,30,66)\); \(5:(3,6,147)\) |
| 97 | \((579,970)\) | 384 | \(3:(2,7,8,18,78,79)\); \(5:(2,3,187)\); \(7:(4,14,35,45,94)\) |
| 139 | \((831,1390)\) | 552 | \(7:(276)\) |
| 157 | \((939,1570)\) | 624 | \(3:(2,18,21,47,224)\); \(5:(12,27,102,171)\); \(7:(13,28,34,237)\) |

To reconstruct each factor, set \(L_0=2,\ L_1=t,\ L_{j+1}=tL_j-L_{j-1}\). With \(d=2(q-1)\),
\[
T_q(t)=\frac{L_{2q-1}(t)+1}{t+1}
       +\frac{L_q(t)^2-L_q(t)-1}{t^2-t-1},
\qquad S_q(x)=x^dT_q(x+x^{-1}).
\]
In each row, the only subset sums common to the listed modular degree patterns are \(0\) and \(d\). Since the reductions preserve degree, \(T_q\) is irreducible over \(\mathbb Q\). The lift cannot split: a split lift of an irreducible trace would consist of two reciprocal factors. Here \(S_q\) is primitive (its \(x^3\) coefficient is \(1\)), so this would give \(S_q(1)=\pm f(1)^2\) for an integer polynomial \(f\). But \(S_q(1)=2\). This lift obstruction holds for **every** admissible \(q>5\).

Two further exact computations narrow the untested range. First, root-of-unity resultants restricted the possible cyclotomic orders to \(3,10,24\); checking the admissible residue classes and cancelling the denominator factors eliminated all three for every admissible \(q>5\). Second, for \(q>997\), an exhaustive search excluded every trace factor of degrees \(1\) through \(10\). It used the trace-root bound \(|t|<5/2\), the evaluations \(T_q(-2)=T_q(0)=T_q(1)=T_q(2)=2\) and \(T_q(-1)=2q\), and integer norm divisibility at real cyclotomic traces. Of 152,790 residues modulo the degree-10 interpolation polynomial, 2,956 candidate polynomials passed the evaluation and Newton-sum bounds; none passed the remaining norm tests.

Thus this family looks unpromising as a source of counterexamples. Any counterexample in it would require \(q>997\) and a split of the trace polynomial into factors **all of degree at least 11**. The computations do not exclude such a split or settle Nicol’s conjecture.
