REPORT:

**No one-bridge Godsil–McKay dumbbell in the proposed family is a counterexample.** For every allowed tuple and both switch orientations, the exact computation gives a uniform bound
\[
R-\lambda_2-1\ \ge\ \frac{1}{\lambda_1}>0.
\]
This rules out the hypothesis, not counterexamples among other graphs.

**Family-wide certificate.** Choose one vertex from each of the eleven cells. In both orientations, the characteristic polynomial of this induced transversal is exactly
\[
t^2(t-1)(t+1)(t+2)^3(t^4-6t^3-7t^2+10t+6).
\]
By interlacing, the full adjacency matrix has at least three eigenvalues at most \(-2\). Independently, the within-cell zero-sum subspaces give \(n-11\) eigenvalues equal to \(-1\). Neither count includes \(\lambda_1\) or \(\lambda_2\): two vertices from \(X\) and two from \(Z\) induce \(2K_2\), so \(\lambda_2\ge1\).

Write \(L=\lambda_1\) and \(t=\lambda_2\). A \(t\)-eigenvector has both signs by Perron orthogonality. At its positive maximum, the eigenvector equation gives \(t\le p-1\), where \(p\) is the number of positive coordinates; applying the same argument to its negative gives \(t\le q-1\). Hence \(2t\le n-2\). The trace of \(A^2\) now gives
\[
2m\ge L^2+t^2+3\cdot4+(n-11)
   \ge L^2+(t+1)^2+2
   \ge 2L(t+1)+2.
\]
The paper’s \(LR\ge m\) proves the claimed margin. Consequently **no rational \(x>R-1\)** can have two positive quotient inertia directions.

**Exact switch check.** For \((s,|U|,|B_1|,|B_2|,|B_3|,|Z|)=(1,2,1,1,1,8)\), the eleven cell sizes are \((1,1,1,1,1,1,1,1,1,1,7)\), splitting off both bridge endpoints. The switched orientation has the lower index, exactly
\[
R=\frac{55}{14}+\frac3{\sqrt{35}}+\frac1{\sqrt{40}}+
\frac6{\sqrt{42}}+\frac1{\sqrt{45}}+\frac3{\sqrt{48}}+
\frac3{\sqrt{54}}+\frac{10}{\sqrt{56}}+\frac3{\sqrt{63}}+
\frac2{\sqrt{72}}.
\]
Its certified gap lies in \([736069437574,736069437575]/10^{12}\), despite a strict switch drop.

**Near equality is real but stays on the conjectured side.** With \(s=|B_i|=1\) and \(k=|Z|=|U|+7\), the left side is \(K_k\) minus six edges. Compression to the two normalized side indicators gives \(\lambda_2\ge k-1-(6+\sqrt{37})/k\). Since \(R\le k\) and \(L\le k\), both orientations satisfy
\[
\frac1k\le R-\lambda_2-1\le\frac{6+\sqrt{37}}k.
\]
At \(k=2007\), the lower-index gap was certified in \([6013360915,6013360916]/10^{12}\), while switching reduced \(R\) by only \([46751423,46751424]/10^{18}\).
