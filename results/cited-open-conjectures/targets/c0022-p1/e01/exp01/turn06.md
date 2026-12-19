REPORT:

**No counterexample was found.** The search covered every odd \(n>1\) satisfying at least one of these conditions: \(n\le 2047\); \(m=\operatorname{ord}_n(2)\le32\); or \(33\le m\le64\) and \(n\le65535\). Among the distance-regular graphs of diameter \(d\ge5\) in that range, only \(n=23\) had its maximum at \(d-1\). All others were cubes, with \(u_i=1-2i/n\) and \(R_i=i\), so \(d\) won strictly.

**The closest lead was \(n=23\).** Take \(\alpha=X\bmod(X^{11}+X^2+1)\) and \(H=\langle\alpha^{89}\rangle\). Coset BFS gave shell sizes \((1,23,253,1771,1771,253,23,1)\) and backward counts \((0,1,2,3,20,21,22,23)\). The character sums gave \(\theta_1=9\). The cosine recurrence then gave
\[
(R_4,R_5,R_6,R_7)=\left(\frac{77}{8},\frac{1925}{141},\frac{63}{4},\frac{343}{23}\right).
\]
Thus the best interior score, \(R_5\), is strictly below **both** endpoint scores.

**The proposed \(n=47\) graph is not distance-regular.** Take \(\alpha=X\bmod(X^{23}+X^5+1)\) and \(H=\langle\alpha^{178481}\rangle\). The parity-zero vertices with field masks `0x80` and `0x6d710e` are both at distance six from \((0,0)\), but have respectively **6 and 36** neighbors at distance five. Bit \(j\) denotes the coefficient of \(\alpha^j\).

Larger cases were also excluded by exact necessary conditions. For example, at \(n=1831\) an odd zero-sum of 157 generators puts \((0,1)\) at distance at most 157. If the graph were distance-regular, that distance would be \(d\): multiplication by \(H\) permutes all neighbors of \((0,1)\) transitively, so all are in the preceding shell. Yet 81 distinct even character weights were witnessed, giving 162 distinct lifted eigenvalues and forcing \(d\ge161\). The tested family therefore supports the endpoint conjecture; it does not prove it outside the stated range.
