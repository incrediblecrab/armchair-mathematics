REPORT:

**\(\nu_5(D_{22})=11\).** No genus-22 labelled descendant integral in the definition of \(D_{22}\) has reduced denominator divisible by \(5^{12}\). The excess hypothesis is ruled out for this pair.

For the upper bound, I tested all **1,505,499** partitions of \(63\), setting \(a_i=1+\mathrm{part}_i\) and retaining every \(\tau_2\). For each tuple, labelled DVV computed \(N=CI\bmod 5^{57}\), where \(C=24^{22}22!\prod_i(2a_i+1)!!\). Every residue vanished modulo \(5^k\) whenever \(k=\nu_5(C)-11>0\). Since \(k\le56\), this certifies the upper bound for the entire genus without relying on the length filter.

An explicit equality witness is \(I=\langle\tau_2^{11}\tau_{53}\rangle_{22}\). Its exponents sum to \(75=3\cdot22-3+12\), and the computation gives
\[
\nu_5(C)=28,\qquad
N\bmod 5^{57}=3550584124054408935889127234649658203125.
\]
This residue has valuation \(17\), so \(\nu_5(I)=17-28=-11\); more precisely, \(5^{11}I\equiv123\pmod{125}\).

Of the 300,875 tuples with \(n\equiv2\pmod5\), exactly 457 attained exponent 11: four at 12 marks and 453 at 17 marks. Across all lengths, 2,571 attained it. This confirms the conjecture at \((g,p)=(22,5)\), not in general.
