REPORT:

**No counterexample exists in the full translation-invariant height system on \(\mathrm{AG}(3,2)\), with no bound on \(Q\) or the seven \(b_v\).** The initial box contained 48,514,167 labeled big-nef classes and no negative Euler score. Two exact polynomial identities extend that exclusion to all heights.

Write \(V=\deg(D^3)\), \(P=-\chi_M([L_D^{-1}])\), \(B_{vW}=[v\in W]\), and \(\delta_v=Q-(Bt)_v\). Set
\[
S=Q^2-\sum_Wt_W^2,\qquad H_W=c_W^2-2\sum_{v\in W}b_v^2.
\]
The identities are
\[
\begin{aligned}
V&=aS+2\sum_v(a-4b_v)b_v\delta_v+\sum_W(a-2c_W)H_W,\\
6P&=V-6S+3a+8Q-6-4\sum_Wt_W.
\end{aligned}
\]
I checked both against an independent simplicial Chow-degree and K-ring Euler computation on the 28 labeled lines and 14 labeled planes. The check used all 816 nonnegative integral inputs \((Q,b,t)\) of coordinate sum at most three. Since both sides have total degree at most three, agreement there certifies polynomial identity.

For nef data, the point witness \(z\) gives \(\sum_Wt_W^2\le z^\top Bt\le Q^2\), so \(S\ge0\). Also \(c_W\ge\sum_{v\in W}b_v\) and \(c_W\ge2\max_{v\in W}b_v\), so \(H_W\ge0\). The interval inequalities therefore give \(V\ge aS\). Summing \(Bt\le Q\mathbf1\) gives \(3\sum_Wt_W\le7Q\). Since \(Q\le a\), for every \(a\ge6\),
\[
6P\ge(a-6)S+3a-\tfrac43Q-6\ge\tfrac53a-6>0.
\]

For \(1\le a\le5\), integrality forces \(b_v\le1\) and \(c_W\le2\), so every correction in the rank-four Euler formula vanishes: \(P=\binom{a-1}{3}\ge0\). At \(a=0\) the class is not big. Equality occurs for exactly **186 labeled big classes**: 1, 57, and 128 at heights 1, 2, and 3, respectively. The largest equality volume is \(27\), attained by \(D=3\alpha\). This rules out the proposed family, not the general conjecture.
