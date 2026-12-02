REPORT:

**No counterexample.** For \(r\in\{7,9,11\}\) and \(r+3\le n\le4r\), every realizable compatible block family with distinct caps has exactly \(r-1\) **distinct negative** dual Chow zeros. The certificate covers all such families in the grid, not just the 215,826 two-block profiles and 222 selected three-block extensions tested individually. The root-collision hypothesis is ruled out on this grid; Conjecture 7.3 remains open in general.

**Exact root certificate.** Write \(d=(r-1)/2\) and \(H^*(x)=x^dQ((1+x)^2/x)\). Each row gives cuts separating the roots of every \(Q\) at that rank. The last column gives certified lower bounds for the leading coefficient, the sign-adjusted evaluations at the listed cuts, and \(Q(0)\), in that order.

| \(r\) | Two-block profiles | Common cuts | Integer lower bounds |
|---:|---:|---|---|
| 7 | 13,851 | \(-23,-2\) | \(1;\ 36052,\ 1245;\ 349\) |
| 9 | 52,400 | \(-89,-7,-1\) | \(4;\ 575249112,\ 364264,\ 82420;\ 23046\) |
| 11 | 149,575 | \(-347,-20,-4,-1\) | \(5;\ 16038523382420,\ 2171698618,\ 8276021,\ 1533084;\ 29379\) |

For the \(i\)-th cut from the left, indexed from \(1\), the sign adjustment is \((-1)^{d-i}\). Strict positivity gives alternating signs from \(-\infty\) through the cuts to \(0\), hence \(d\) distinct negative roots. Each lifts to two distinct negative reciprocal roots of \(H^*\).

**Why the certificate covers more than pairs.** Compatibility prevents a set of size below \(r\) from meeting two caps simultaneously: doing so would require at least \(a_i+a_j-|B_i\cap B_j|\ge r\) elements. Thus the uniform proper flats removed by different blocks are disjoint classes. A replacement flat \(B_i\cup T\), with \(T\) outside \(B_i\) and \(a_i+|T|<r\), meets every other block strictly below its cap. Its lower interval is therefore exactly the one-block lower interval. Eliminating the top entry in the incidence inversion makes \(H^*\), and hence \(Q\), the uniform value plus the sum of the one-block corrections.

I bounded each signed evaluation of this sum by integer branch-and-bound. For every subfamily of \(k\ge2\) blocks, with \(t_x\) the number containing \(x\), every realization satisfies
\[
j\sum_i |B_i|-n\binom{j+1}{2}
\;\le\;\sum_x\binom{t_x}{2}
\;\le\;(k-1)\sum_i a_i-r\binom{k}{2},
\qquad 1\le j<k.
\]
These necessary inequalities sufficed: even allowing profiles not excluded by them, every lower bound in the table stayed positive.

**Independent check from the flats.** On \([10]\), take rank \(7\) and blocks \(\{1,2,3,4,5\}\), \(\{4,5,6,7,8,9,10\}\), \(\{1,2,3,6,7,8,9\}\) with caps \(4,5,6\), respectively. Direct rank enumeration gave **686 flats**. Incidence inversion on those flats gave \(H^*\) with ascending coefficients \((54,4544,38188,73678,38188,4544,54)\), agreeing with the additive computation. Its \(Q=54y^3+4220y^2+20498y+6282\) is square-free, with Sturm variations \((3,0,0)\) at \((-\infty,0,+\infty)\).
