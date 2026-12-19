REPORT:

**No twist eliminates every 96-term witness.** For the starting histogram—nine caps of 15, three of 11, and six of 3—all **1,963,217,256,000** labeled placements have an even witness using only the 12 heavy cells. The exact margin-flow test found one for every choice of the heavy cells and the three 11-cells. Since each selected multiplicity \(X_i\) is even, \(8X_iH_i=0\pmod{16}\) for every twist. No nonzero parity mask or twist solver was needed.

The search also closed **every** placement at \(h=9,10,11,12\): 9,552 support representatives covering 480,700 labeled supports and **1,120,002,696,384,000** labeled cap assignments. Write \(M_i=3+8\mathbf1_H(i)+4\mathbf1_Q(i)\) on the support. The subset computation matched binary selections \(P,V,U\), with \(V\subseteq Q\) and \(U\subseteq H\), such that \(Y=P+2V+4U\) satisfies \(|Y|=48\) and \(GY=0\bmod 8\). Then \(X=2Y\le M\) is the certificate. Together with the previously reported closures for \(h=8\) and \(h\ge13\), this rules out the entire 18-cell \(b=33\) family under arbitrary twists.

**Explicit certificate.** In row and column order \(A=(000,011,101,110,111)\), one placement and its even witness are
\[
M=\begin{pmatrix}
3&3&3&3&15\\15&3&15&3&0\\11&15&11&15&11\\0&0&0&0&0\\0&15&15&15&15
\end{pmatrix},\qquad
X=\begin{pmatrix}
0&0&0&0&0\\2&0&14&0&0\\2&0&6&14&10\\0&0&0&0&0\\0&12&8&14&14
\end{pmatrix}.
\]
Here \(|M|=186\), \(|X|=96\), and the six untwisted coordinate sums are \((80,64,96,80,64,64)\). An independent enumeration found exactly 930 even heavy-only profiles for this placement. Their binomial weights give the twist-independent bound
\[
N_{96}\ \ge\ 633{,}515{,}846{,}421{,}563{,}530{,}006{,}100{,}768{,}287{,}500.
\]
This is an exact indexed **subtotal**, not the full count. The proposed counterexample family is ruled out; the computation does not decide the conjecture in general.
