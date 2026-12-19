REPORT:

Every prime in the proposed family has a quadratic nonresidue that survives through \(R\). Thus coverage at the exact degree frontier is impossible. This gives no counterexample to Conjecture 1.7: for \(k\ge3\), \(R<m=(p-1)/2\), so later indices can still eliminate a survivor.

Let \(H=\prod_{r=0}^{R}Q_r\). Its degree is at most \(D_R=m\), and \(H(1)=1\) since \(Q_r(1)=P_r(1)=1\). If the prefix covered every nonresidue, then \(X^m+1\) would divide \(H\) in \(\mathbb F_p[X]\), because its \(m\) distinct roots are exactly the nonresidues. The degree bound and evaluation at \(1\) would force \(H=(X^m+1)/2\), hence \(H'(1)=m/2\).

The exact derivative contradicts this. Using \(P'_r(1)=r(r+1)/2\) in the paper’s parity definition gives
\[
Q'_{2j}(1)-j/2=j^2,\qquad Q'_{2j+1}(1)-j/2=j(j+1).
\]
Since \(H'(1)=\sum_{r=0}^R Q'_r(1)\) and \(\sum_{r=0}^R\lfloor r/2\rfloor=m\), summing yields
\[
H'(1)-m/2=
\begin{cases}
k(k+1)(4k-1)/6,&R=2k,\quad p=2k^2+1,\\
k(k+1)(4k+5)/6,&R=2k+1,\quad p=2k(k+1)+1.
\end{cases}
\]
In each case every displayed numerator factor lies strictly between \(0\) and \(p\) for \(k\ge3\), and \(6\) is invertible modulo \(p\). The discrepancy is therefore nonzero for **every** prime in the family.

For a concrete check, take \(k=3,\ R=6,\ p=19\). The discrepancy is \(22\equiv3\pmod{19}\). An explicit prefix survivor is \(c=2\): \(2^9\equiv-1\pmod{19}\), and \((Q_0(2),\ldots,Q_6(2))\equiv(1,1,12,13,8,4,8)\pmod{19}\).
