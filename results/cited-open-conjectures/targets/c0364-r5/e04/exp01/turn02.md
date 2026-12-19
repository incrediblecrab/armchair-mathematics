REPORT:

**No counterexample exists in the proposed rank-\(n\) family.** For \(\lambda=(a+b,b^{\,n-2},0)\), \(a,b>0\), and arbitrary \(\mu,\nu\) of the required sizes with at most \(n\) parts, the box-slice model gives an exact all-scale certificate. This rules out the family, not a counterexample for unrestricted partitions.

Direct LR-tableau enumeration agreed with the slice count on **28,285 triples** in ranks 2–5, taking \(a,b\in\{1,2\}\), \(\mu_n=0\), all successive gaps of \(\mu\) in \(\{0,1,2\}\), and every eligible \(\nu\supseteq\mu\). Exactly **643** had \(F(1)=3\). Direct enumeration at \(M=2\) gave **10** with \(F(2)=5\) and **633** with \(F(2)=6\).

**All-scale certificate.** Put \(\delta=\nu-b\mathbf1\), \(L_i=\max(\mu_i,\delta_i)\), \(w_i=\min(\mu_{i-1},\delta_{i-1})-L_i\) for \(i\ge2\), and \(s=a+|\mu|-\sum_iL_i\). Then
\[
F(M)=\#\left\{z\in\mathbb Z^{n-1}:0\le z_i\le Mw_i,\quad \sum_{i=2}^n z_i=Ms\right\}.
\]
Indeed, write \(p=Ma,\ q=Mb\) and \(H_{p,q}=\operatorname{Sym}^pV\otimes\operatorname{Sym}^qV^*\). By Pieri, removing the determinant twist \(\det^q\) from \(S_{M\lambda}V\) gives the character difference \(H_{p,q}-H_{p-1,q-1}\). The two multiplicities count common horizontal-strip extensions of \(M\mu,M\delta\) of total sizes \(M|\mu|+p\) and one less. This works even for negative \(\delta_n\), by a common determinant shift. Adding one cell to the first row bijects the smaller extensions with precisely the larger ones whose first row exceeds \(ML_1\). The survivors have first row \(ML_1\); subtracting \(ML_i\) from each remaining row gives the displayed slice.

Every vertex of the unit slice is integral: two coordinates strictly between bounds could be perturbed oppositely, and the sum fixes the last coordinate integrally. Thus if \(F(1)=3\), the slice is either a lattice segment of length two or a triangle containing only its three vertices as lattice points. The triangle is unimodular by Pick’s theorem in its affine lattice. Their dilation counts are respectively \(2M+1\) and \(\binom{M+2}{2}\), without extrapolation.

For the explicit high-rank control, take \(n=rt+1\), \(a=b=1\), \(\mu_i=r-\lfloor(i-1)/t\rfloor\), and \(\nu=\mu+\mathbf1\). Exactly \(r\) widths equal one, the others vanish, and \(s=1\). The slice therefore counts weak compositions of \(M\) into \(r\) parts, independently of \(t\). At \(r=3\) the counts begin **\(3,6,10,15\)**; at \(r=4\) they begin **\(4,10,20,35\)**. Increasing rank preserves the triangular law in the first case; the cubic control misses the premise by exactly one.
