REPORT:

**No counterexample.** All 274 sampled three-, four-, and five-frame correlation matrices were certified local on the jointly saturating CHSH face. Exact locality certificates were also obtained for unevenly spaced six- and seven-frame configurations and transpose-closed configurations with up to ten blocks. The evidence favors Eq. (20) in this planar search, but does not establish it for arbitrary frames or dimensions.

**The strongest non-CHSH cut separates only an extrapolation of the target.** Take \(W=\operatorname{diag}(8,7)/\sqrt{113}\), with \(p_i\) proportional to \((143,24),(55,48),(5,12)\), respectively, and \(q_i=(-p_{i,2},p_{i,1})\). Order the settings as in the hypothesis. Let \(Q\) be the sum of the three planted CHSH matrices and take
\[
D=\begin{pmatrix}
0&0&0&2&0&-2\\
0&0&0&0&-2&-2\\
2&0&-1&-1&0&2\\
2&-2&-1&0&2&-1\\
0&0&1&1&-1&-1\\
0&2&1&-2&-1&0
\end{pmatrix}.
\]
Of the 256 jointly saturating assignments modulo global sign, 69 attain the exact face maximum \(\gamma=6\). Starting at the face barycenter \(C_0=Q/2\), the last local point on \(C_0+\rho(C-C_0)\) occurs at
\[
\rho_*=\frac{9}{\langle D,C\rangle+3}
\in[1.078440194852203,\;1.078440194852204].
\]
The upper bound comes from \(D\); a convex combination of 33 tight assignments certifies attainment, with every weight at least \(641236277/10^{12}\). The first entry or CHSH inequality on that ray becomes tight only at \(\rho\in[1.095960379401603,1.095960379401604]\). Thus the non-CHSH cut matters, but **the physical target is at \(\rho=1\), before either boundary**.

**The Frobenius comparison also fails to give a violation.** For \(M=D+2Q\), exact sign enumeration gives \(\beta_C=18\), while rational bounds on the radicals give
\[
312.115864013496\ \le\ \|U^{T}MV\|_F^2\
\le\ 312.115864013497\ <\ 324=\beta_C^2.
\]
More strongly, for these same three frame directions, the direct norm comparison was certified for **every** \(0\le b/a\le1\) and every real lift \(M=\lambda D+\sum_{i=1}^3 k_iQ_i\). Each block contributes \(U^TQ_iV=2W\), so only \((\lambda,\sum_i k_i)\) matters. For \(\beta_C\le1\) and \(\lambda\ge0\), the exact projected polygon has vertices \((0,-1/2),(1/17,9/34),(1/18,1/3),(0,1/2)\). Convexity reduces the norm test to those vertices; rational interval bounds covered the entire anisotropy range in 208 cells. The pure CHSH sum gives exact equality, \(\|U^TQV\|_F=\beta_C(Q)=6\), not strict excess.

The negative result is not limited to isolated parameter samples. Locality of \(C\) was certified over the **entire** interval \(0\le(b/a)^2\le1\) for four fixed frame lists, including the three-frame list above and the five-frame list \((15,8),(3,2),(4,3),(20,21),(3,4)\). These certificates used LPs to select sign assignments, then rational weight and interpolation-error bounds rather than solver tolerances. The displayed cut and all its independent CHSH lifts are therefore exhausted at the displayed frames; other planar cuts and frame lists remain open.
