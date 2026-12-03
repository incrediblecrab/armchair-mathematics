REPORT:

**The two-drop hypothesis holds for every \(n\ge2\), but no Cartesian power in this family is a counterexample to Conjecture 1.6.** A pair at distance \(D-2\) strictly beats every pair at \(D-1\) and \(D\) in the normalized \(\theta_1\)-projection. Distance-regularity fails in shell 4.

Construct the factor on the additive group \(\mathbb F_{2^{11}}\times\mathbb F_2\), with \(\alpha=X\bmod (X^{11}+X^2+1)\) and steps \((\alpha^{89j},1)\) for \(0\le j<23\). Exact breadth-first search gave diameter 7 and backward counts \((0,1,2,3,20,21,22,23)\). The Walsh transform gave \(k=23\), \(\theta_1=9\), and normalized projector cosines \(u_1=9/23,\ u_6=-9/23,\ u_7=-1\).

The \(n\)-fold Cartesian power has \(D=7n\), valency \(23n\), and second eigenvalue \(23n-14\). Its second eigenspace uses one \(\theta_1\)-factor at a time, so its normalized inner product is the average of the factor cosines. From the origin, take \(t\) coordinates equal to \((1,0)\) at depth 6 and the remaining coordinates equal to \((0,1)\) at depth 7. For \(t=0,1,2\), the distance is \(D-t\), the cosine is \(-1+14t/(23n)\), and the edge-normalized squared contraction score is
\[
Q_t=\frac{7(7n-t)^2}{23n-7t}.
\]
Both normalized drops are \(49/(23D)>2/D\). Writing \(x=t/D\) gives the exact comparison
\[
\frac{Q_t}{Q_0}=1+\frac{x(3/23+x)}{1-49x/23}.
\]
The numerator of the fraction strictly increases and its denominator stays positive and decreases, so \(Q_2>Q_1>Q_0\). For \(n=2\), the scores at distances \(12,13,14\) are respectively \(63/2,\ 91/3,\ 686/23\). The endpoint scores cover **all** endpoint pairs: their factor depths must be all 7, or all 7 except for one 6.

The disqualifying certificate is explicit. Encode each field element in the low 11 bits and parity in bit 11. From the origin of the square, `(0x002, 0x000)` and `(0x802, 0x801)` both have distance 4, with factor depths \((4,0)\) and \((3,1)\). Exact neighbor counts into shell 3 are **20 and 4**, respectively. Appending zero coordinates preserves both counts for every \(n>2\). Thus the score reversal is real, but it occurs outside the conjecture’s domain.
