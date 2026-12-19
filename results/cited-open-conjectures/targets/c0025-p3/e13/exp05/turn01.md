REPORT:
The cubic-field action of \(G=\mathrm{PSU}_9(2)\) is **not a counterexample**. The exact proportion of elements whose order is divisible by \(11\) or \(43\) is \(152/473\). All are derangements: the point stabilizer has order dividing
\[
3|\mathrm{GU}_3(8)|=3\cdot 8^3\cdot9\cdot63\cdot513=2^9 3^8\cdot7\cdot19.
\]
Thus neither prime occurs in any conjugate of the stabilizer, even with both field-automorphism cosets included.

For each prime \(p\) below, \(d=\operatorname{ord}_p(-2)\). A unitary eigenvalue of order divisible by \(p\) has orbit length divisible by \(d\) under \(\alpha\mapsto\alpha^{-2}\). Since \(2d>9\), its orbit has length exactly \(d\), so its order divides \(Q_d=2^d+1=3p\). Dividing the numbers of eigenvalues of orders \(p\) and \(3p\) by \(d\) gives:

| \(p\) | \(d\) | \(Q_d\) | Orbits of order-\(p\) eigenvalues | Orbits of order-\(3p\) eigenvalues | Proportion |
|---:|---:|---:|---:|---:|---:|
| 11 | 5 | 33 | 2 | 4 | \(6/33=2/11\) |
| 43 | 7 | 129 | 6 | 12 | \(18/129=6/43\) |

To verify the proportion per orbit, write \(U_j=\mathrm{GU}_j(2)\). Each orbit specifies an irreducible block with centralizer of order \(Q_d\) in \(U_d\). Its nondegenerate primary space is unique since \(2d>9\). Counting the choices of that space, the block on it, and the action of inverse determinant on its complement gives exactly
\[
\frac{|U_9|}{|U_d||U_{9-d}|}\cdot
\frac{|U_d|}{Q_d}\cdot
\frac{|U_{9-d}|}{3}
=\frac{|\mathrm{SU}_9(2)|}{Q_d}.
\]
The complement realizes all three determinants. The two rows are disjoint because \(5+7>9\), and quotienting by the center of order \(3\) preserves divisibility by both primes. Hence
\[
\delta(G)\ \ge\ \frac{2}{11}+\frac{6}{43}
=\frac{152}{473}
=\frac{89}{325}+\frac{7303}{153725}.
\]
This is an exact lower bound for this action, not its full derangement proportion or a proof of the universal bound.
