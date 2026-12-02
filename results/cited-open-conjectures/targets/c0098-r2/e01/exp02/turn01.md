REPORT:
**No counterexample exists in this family.** Its exact direction count is \(d=3m-k+3\), so its gap above \(p+1\) is \(m-k+1\). The proposed counts are correct; the imbalance rules this family out.

For an explicit certificate, take \(p=13\), \(K=\{1,3,9\}\), \(H=\{1,3,4,9,10,12\}\), and \(A=\{0\}\cup Ke_1\cup(H\setminus K)e_2\cup He_3\). These are 13 distinct points. The differences \(e_1,4e_2,e_3\) from the origin have determinant \(4\bmod 13\), certifying nonplanarity. Normalizing each pair difference to make its first nonzero coordinate \(1\) gives exactly the three axes and
\[
(1,s,0)\quad(s\in K),\qquad
(1,0,s),\ (0,1,s)\quad(s\in H).
\]
The three axes occur in \(6,6,21\) unordered pairs respectively; each of the 15 mixed directions occurs in 3 pairs. This accounts for all \(6+6+21+15\cdot3=78=\binom{13}{2}\) pairs and gives **18 directions**, four above \(p+1=14\).

For every admissible parameter, the three mixed supports have quotient sets \((H\setminus K)/K=H\setminus K\), \(H/K=H\), and \(H/(H\setminus K)=H\), where division is elementwise. Negating these ratios gives the normalized slopes without changing their counts. Thus for fixed index \(j=m/k\), \(d/p\to 3/2-1/(2j)\). Even the closest case, \(j=2\), gives \(d=(5p+7)/4\), not \(p+O(1)\). This supports the conjecture without settling it for other point sets.
