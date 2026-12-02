REPORT:

**The logged seed is not a counterexample at any integer graft height \(t\ge0\).** With \(n=11\cdot2^{t+1}-2\), the exact comparison gives \(\rho(T_t)>\rho(C_t)\) for every \(t\), and
\[
\lim_{t\to\infty}\frac{\rho(T_t)-\rho(C_t)}{n}=\frac4{121}.
\]
Thus the absolute gap grows as \((8/11)2^t\). This rules out the proposed family, not counterexamples elsewhere.

**Construction and distance sums.** Label the core vertices \(0,\ldots,8\). The parents of \(1,\ldots,8\) are \((0,1,2,1,0,5,5,0)\) for \(T\) and \((0,0,0,1,1,2,2,3)\) for \(C\). Attach \(3-\deg(v)\) leaves at each core vertex, then use each of the eleven new leaves as the root of a full binary tree of height \(t\). For \(C\), this preserves consecutive filling of the last level.

Write \(q=2^{t+1}\) and \(M_X=\mathbf1^\top D_X\mathbf1\). The smaller sides of the eight core-edge cuts have sizes \(1,1,1,1,1,2,3,4\) for \(T\), versus \(1,1,1,1,1,2,3,3\) for \(C\). This gives core Wiener indices \(92\) and \(90\), respectively. A side with \(k\) core vertices contains \(k+1\) grafts, hence \((k+1)q-1\) vertices after growth. All noncore edge contributions cancel, so the exact ordered-distance excess is
\[
M_T-M_C=2\big[(5q-1)(6q-1)-(4q-1)(7q-1)\big]=4q^2.
\]

**Spectral certificate.** For a positive vector \(x\), I used the exact bounds
\[
L_X(x)=\frac{x^\top D_Xx}{n\,x^\top x}
\;\le\;\frac{\rho(X)}n\;\le\;
U_X(x)=\frac{\|D_Xx\|^2}{n\,x^\top D_Xx}.
\]
The upper bound holds because a tree distance matrix is nonpositive on \(\mathbf1^\perp\) by the edge-cut identity, so \(D_X^2-\rho(X)D_X\) is positive semidefinite.

For **\(0\le t\le29\)**, using \(x_X=D_X\mathbf1\), the smallest certified margin \(L_T(x_T)-U_C(x_C)\) occurred at \(t=29\). Its exact floor after multiplication by \(10^9\) was **33,298,293**.

For **every \(t\ge30\)**, \(x=\mathbf1\) already separates the trees. Put \(z=D_C\mathbf1\) and \(V_C=(n z^\top z-M_C^2)/q^2\). Then \(L_T(\mathbf1)-U_C(\mathbf1)\) has the sign of \(4M_C-V_C\). Summing the distance rows by graft and depth gave
\[
\begin{aligned}
q(4M_C-V_C)={}&(968t-28460)q^3\\
 &+(5324t^2+28996t+42187)q^2\\
 &+(968t^2+8176t+17703)q-176.
\end{aligned}
\]
At \(t=30\) the leading coefficient is already \(580\), and the linear term exceeds \(176\). This proves strict positivity throughout the untested tail as well.

Finally, the same row sums give \(M_C=(242t+296)q^2+132q-6\) and, defining \(V_T\) as for \(C\), \(V_T/q^2\to29878\) and \(V_C/q^2\to29644\). Thus each spectral enclosure at \(x=\mathbf1\) has width \(q^2V_X/(n^2M_X)=O(1/t)\). The normalized gap is therefore \(4q^2/n^2+O(1/t)\), proving the positive limit rather than extrapolating it from finite heights.
