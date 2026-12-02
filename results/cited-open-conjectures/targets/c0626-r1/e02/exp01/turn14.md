REPORT:

No counterexample was found. The closest strict Davenport construction has **55 terms of order 28**, is zero-sum-free, and has **exactly 54 terms in its largest fiber**. Changing the quotient cannot recover the missing term.

| \(G\) | \(M\) | Required \(L\) | Maximum fiber: marker/axis family | Maximum fiber: two-relation family | Distinct types any \(L\)-term witness needs |
|---|---:|---:|---:|---:|---:|
| \(C_3^7\) | 15 | 29 | 19 | 18 | at least 14 |
| \(C_4^9\) | 28 | 55 | 32 | 40 | at least 17 |
| \(C_5^{11}\) | 45 | 89 | 55 | 52 | at least 20 |

The **54-of-55 example** is in \(H=C_4^9\oplus C_{28}\). For each standard basis vector \(e_i\), take three copies each of \((e_i,1)\) and \((e_1-e_i,1)\). Append \(((3,3,2,2,2,2,2,2,2),15)\). The exact indexed count of nonempty zero-sums in \(H\) is **0**. The displayed projection retains the 54 core terms. Any homomorphism retaining all 55 would send \((0,1)\) and every \((e_i,1)\) to 1, hence every \((e_i,0)\) to 0. It would therefore be the displayed projection, which sends the append to **15**, not 1. Simply dropping the cyclic coordinate gives \(N_{28}=870{,}041{,}088\), not zero.

The support bounds in the last column apply to **every quotient**, including fibers trimmed from longer constructions. Below each listed support threshold, the exact maximum zero-sum-free fiber length is \(L-1\), attained by \(M-1\) copies of \((0,1)\) and \(n-1\) copies of each \((e_i,1)\). Thus the fiber hypothesis fails for the tested constructions; a higher-support construction outside those families remains possible. The conjecture is not decided.
