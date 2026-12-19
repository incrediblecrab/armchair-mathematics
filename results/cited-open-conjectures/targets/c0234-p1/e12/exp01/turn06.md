REPORT:

**No counterexample: \(g(D(35,q))=g(D(36,q))=40\) for every prime power \(q\ge4\).** Three rational specializations suffice outside characteristics \(2,3,5,7\), and explicit words cover all four exceptions. This verifies the hypothesis, not the general conjecture.

**Rational certificate.** Put \(b=(1-Y)^9\). For \(d=2,3,4\), take the unique polynomial \(E\) of degree \(<9\) satisfying \(E(1)=1\) and
\[
d^2E^2+(1-d^2)Y^{10}E\equiv1\pmod b.
\]
Set \(D=dE+(1-dE(0))b\) and \(A=D+(1-d^2)Y^{10}/d\). Peel \((A,b)\) by the stated leading-coefficient rule to obtain \(w=(w_1,\ldots,w_{20})\); the full word is \((w,-w)\), with the negative half in **forward** order. The limiting peel of \((Y^{10},b)\) passed every step \(j=20,\ldots,2\), leaving \((0,1)\). Every rational specialization \(d=2,\ldots,12\) passed all 20 steps, ending at \((1,0)\).

For \(N_d=\prod_i|\operatorname{num}(w_i)|\operatorname{den}(w_i)\) in lowest terms, the exact computation gave
\[
\gcd(N_2,N_3,N_4)=2^{25}3^{31}5^{33}7^4.
\]
Thus every prime \(p>7\) retains at least one complete word with all letters defined and nonzero.

| Characteristic | Certificate for the exceptional fields |
|---|---|
| \(2\) | Choose \(T\notin\{0,1\}\). Repeat the half \((T,1^3,1+T,1^{15})\) twice, where superscripts denote runs of ones. Replay closed identically over \(\mathbb F_2[T]\). |
| \(3\) | Use the same peel with \(d=T\), multiplying every letter by \(H=T(T-1)^{18}(T+1)^8(T^2+1)^9\). The only monic irreducible factors in any unscaled letter numerator or denominator were \(T,T-1,T+1,T^2+1\). The scaled word replayed to the zero edge identically over \(\mathbb F_3[T]\). Choose \(T\) avoiding these at most five roots; every admissible field has at least nine elements. |
| \(5\) | Repeat \((2,1,1,3,3,4,4,2)\) five times. |
| \(7\) | Use \((w,-w)\) with \(w=(1,2,4,6,4,1,4,6,2,5,2,6,6,3,6,5,4,2,4,6)\). All four admissible \(d\in\mathbb F_7\) failed at peel step \(j=12\); unrestricted factorization supplied this replacement over the prime field itself. |

**Check against (1).** Starting at the zero edge, I alternately incremented \(l_0,r_0\), left first, solving (1) in increasing coordinate order and setting \(l_1=l_2\) immediately after computing \(l_2\). The replays returned both endpoints to zero after 40 moves and counted 20 distinct vertices per part at both indices. Reduction and the indicated specializations preserve closure because the replay uses only addition, subtraction and multiplication. Every increment remains nonzero, including at the cyclic join, so each word certifies a length-40 backtrackless circuit. The paper’s lower bound is 40 at both indices, proving equality.
