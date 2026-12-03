REPORT:
**No counterexample occurs in the proposed range.** For \(8\le n\le16\) and every proper \(H<A_n\) primitive on the \(n\) letters, the minimum is **\(13/45\)**, attained by \(A_8/\operatorname{AGL}_3(2)\). It exceeds \(89/325\) by \(44/2925\). This excludes the hypothesis, not a counterexample elsewhere to Question 2.24.

**Exact certificate.** Label the eight letters by \(\mathbb F_2^3\) and take \(H\) to be all \(1{,}344\) maps \(x\mapsto Lx+b\), with \(L\) invertible. An element of \(A_8\) fixes one of the 15 cosets exactly when its \(A_8\)-class meets \(H\). Enumerating the affine maps and distinguishing split classes by conjugator parity gives the following missed classes:

| Cycle type | Missed \(A_8\)-class sizes |
|---|---:|
| \((3,1^5)\) | 112 |
| \((5,1^3)\) | 1,344 |
| \((3,2^2,1)\) | 1,680 |
| \((5,3)\) | 1,344 and 1,344 |

Thus \(D=5{,}824\), \(|A_8|=20{,}160\), and **\(325D-89|A_8|=98{,}560>0\)**. The degree-seven control recovered \(70+210+504=784\) missed elements. The three starting cases gave:

| Coset action | \(D\) | Exact \(\delta\) |
|---|---:|---:|
| \(A_9/\operatorname{P\Gamma L}_2(8)\) | 98,574 | \(2347/4320\) |
| \(A_{11}/M_{11}\) | 11,579,238 | \(58481/100800\) |
| \(A_{12}/M_{12}\) | 114,022,733 | \(10365703/21772800\) |

**Why the minimum covers every \(H\).** For each even cycle type, if a prime length \(p\le n-3\) occurs once and divides no other length, some power is a single \(p\)-cycle. Jordan’s theorem therefore excludes that entire type from every proper primitive \(H<A_n\). I summed \(2/\prod_i i^{m_i}m_i!\) once per excluded type, counting both halves when it splits. This gives \(13/45\) at \(n=8\) and strictly more in every other degree except \(12\).

At \(n=12\), \(H\) must also miss either the entire type \((11,1)\) or the entire type \((6,4,1^2)\). Otherwise \(H\) contains an 11-cycle and, by taking a sixth power, a double transposition. By transitivity its four-point support can be placed among the 11 cycled letters. Of the 330 four-subsets of \(\mathbb Z/11\), exactly 55, 165, and 110 have respectively 2, 4, and 8 translates meeting them in one point. Thus some conjugate double transposition overlaps the first in exactly one point; their commutator is a single 3-cycle, forbidden by Jordan’s theorem. The two alternative types add at least \(\min(2/11,1/24)=1/24\) to the degree-12 bound, raising it to \(110407/340200\). With this correction, the smallest certified lower bound for \(9\le n\le16\) is \(13568/42525>13/45\), at \(n=13\).
