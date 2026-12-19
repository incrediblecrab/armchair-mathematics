REPORT:
**\(\nu_5(D_{23})=11\).** The scan covered all 2,323,520 partitions of \(66\), retaining parts \(1\) and setting \(a_i=1+\mathrm{part}_i\). Exactly 10,471 tuples attained denominator exponent 11; none exceeded it. This establishes the conjectured equality at \((g,p)=(23,5)\) without relying on the shortest-excess reduction.

**Attainment certificate.** Take \(I=\langle\tau_2^{11}\tau_{56}\rangle_{23}\). Its degree is \(78=3\cdot23-3+12\). For \(C=24^{23}23!(5!!)^{11}113!!\) and \(N=CI\), labelled DVV gives
\[
\nu_5(C)=28,\qquad N\equiv79\cdot5^{17}\pmod{5^{20}}.
\]
Thus \(k=28-11=17=\nu_5(N)\), so \(\nu_5(I)=-11\). The scaled integral satisfies \(5^{11}I\equiv117\pmod{125}\).

**Upper-bound certificate.** For each tuple, the scan computed \(N=24^{23}23!\prod_i(2a_i+1)!!\,I\) modulo \(5^{60}\) by memoized normalized DVV, with labelled split multiplicities. Whenever \(k=\nu_5(C)-11>0\), the residue modulo \(5^k\) was zero. Precision suffices because \(k\le59\); tuples with \(k\le0\) satisfy the bound automatically.

| Marks | 10 | 15 | 20 | 25 | 30 | 35 | 40 | 45 | 50 | 55 | 60 | 65 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Scanned | 126,299 | 162,331 | 96,271 | 43,899 | 17,958 | 6,842 | 2,436 | 792 | 231 | 56 | 11 | 1 |
| Attained 11 | 0 | 2,974 | 37 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

At ten marks the maximum was 10, even before any block specialization. There is no counterexample at \((23,5)\); the general statement remains unresolved.
