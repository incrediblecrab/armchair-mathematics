REPORT:
**No counterexample exists in this family.** For every pair of integers \(k,h\ge1\), the matched construction satisfies \(R>\lambda_2+1\). This rules out the hypothesis as a route to refutation, but does not settle the conjecture for other graphs.

The exact certificate is a sum of squares. Put \(L=\lambda_1\) and \(z=(\sqrt{k^2+4kh}-k)/2>0\). On vectors constant on each clique and each private set, exchanging the two sides gives the symmetric and antisymmetric quotient matrices
\[
\begin{pmatrix}k-1&h\\ k&1\end{pmatrix},
\qquad
\begin{pmatrix}k-1&h\\ k&-1\end{pmatrix}.
\]
Their eigenvalue pairs are \(L,k-L\) and \(t=k-1+z,-1-z\), respectively. The symmetric lower root \(k-L\) is negative. The remaining modes are \(-1\) on clique contrasts and \(\pm1\) on matched auxiliary contrasts; the latter occur only for \(h\ge2\), when \(t\ge1\). Thus \(\lambda_2=t\).

Those remaining modes contribute exactly \(2(k+h-2)\) to \(\operatorname{tr}(A^2)=2m\). Subtracting \(L^2+(t+1)^2\) gives
\[
2m-L^2-(t+1)^2=(k-L)^2+z^2+2(h-1).
\]
Since \(LR\ge m\) by the paper’s Theorem 2, the gap has the strict certificate
\[
\boxed{2L(R-t-1)\ \ge\ (L-t-1)^2+(k-L)^2+z^2+2(h-1)>0.}
\]

The predicted near-equality trend also holds. With core degree \(d_c=k-1+h\) and auxiliary degree \(d_a=k+1\), the edge sum gives \(R=k+h-kh(d_c^{-1/2}-d_a^{-1/2})^2\). Since \(z(k+z)=kh\), the exact gap is
\[
R-t-1=\frac{z^2}{k}
-\frac{kh(h-2)^2}{d_cd_a(\sqrt{d_c}+\sqrt{d_a})^2}.
\]
For \(h=o(k)\), \(z\sim h\) and the subtracted term is at most \(h^3/(4k^2)\). Hence the gap is asymptotic to \(h^2/k\): for \(h\sim Ck^\gamma\), it tends to zero **from above** if \(0<\gamma<1/2\), tends to \(C^2\) if \(\gamma=1/2\), and grows if \(1/2<\gamma<1\).
