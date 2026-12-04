REPORT:

**The fixed-\(\tau\) hypothesis holds for every even \(n\ge 10\).** Together with the replayed certificates for \(n=4,6,8\) and the deletion bound for odd sizes, it proves that every two-receiver parallel qubit RAC satisfies
\[
\min(S_1,S_2)\ \le\ \frac{S_1+S_2}{2}\ \le\ S_C(n,2)
\qquad(n\ge4).
\]
Thus **no counterexample exists for the stated qubit target**. The bound is sharp: both receivers can attain equality. This does not settle the paper’s question for \(d\ge3\).

**Exact fixed-\(\tau\) computation.** Write \(\beta=\beta_n\), \(b=\beta^2/n\), and \(\ell=k+r\), \(0\le r\le1\). Jensen leaves only \(\ell>\beta^2\) and \(u<1/b-1\). On each remaining interval, \(X\) has atoms \(z_j=|2j-k+r|\) of weights \(w_j=2^{-k}\binom{k}{j}\). The quantity certified nonnegative was exactly
\[
2\tau(\beta-\mathbb E f_\tau(X))
=2\tau\left(\beta-\sum_jw_jz_j\right)
 -\sum_jw_j(\tau-z_j)_+^2,\qquad
\tau=\frac{(\beta+\sqrt n)(n^2-(k+r)^2)}{2n\beta^2}.
\]
For even \(10\le n\le98\), there were **920 integer intervals, 851 interior knot crossings, and 1,771 polynomial cells**. On every cell, all degree-four Bernstein coefficients were nonnegative on a rational *outer* enclosure of the cell. Signs were evaluated exactly in \(\mathbb Q(\sqrt n)\). No cell needed subdivision, none failed, and none was undecided.

For even \(n\ge100\), put \(p_n=2^{-n}\binom n{n/2}\). The exact base check \(100p_{100}^2>5/8\) and recurrence \(b_{n+2}/b_n=1+1/[n(n+2)]\) give \(b\ge5/8\). For \(h=n-\ell\ge3\), round \(\ell\) up to the smallest odd \(K\ge\ell\) and set \(m=n-K-1\). Convexity, the midpoint bound on the odd atoms, and the central-binomial recurrence give
\[
\mathbb E f_\tau(X)\le\beta_K+p_{K+1}\tau^2/6,\qquad
\beta_n-\beta_K\ge m p_n/2.
\]
Writing \(x=\ell/n\), one has \(p_{K+1}/p_n\le1/\sqrt x\) and \(\tau\le(23/16)(1+x)h/\sqrt n\). The sufficient inequality
\[
(23/16)^2(1+x)^2(1-x)h\le3\sqrt x\,m
\]
passed by exact rational squaring on all four bands \([3,6],[6,12],[12,24],[24,\infty)\), using the respective lower bounds \(47/50,22/25,19/25,5/8\) on \(x\) and upper bounds \(3,2,4/3,8/7\) on \(h/m\). For \(1\le h<3\), rounding to \(n-1\) costs nothing since \(\tau<1\). For \(0<h<1\), \(\tau\le23h/80< h=\min X\), so there is no smoothing excess. At \(h=0\) the sum is already scalar.

**Why this bounds the physical scores.** In the log’s Bloch-vector reduction, the mean score is at most \(1/2+F_n/(2n)\). The reduction applies to arbitrary qubit broadcast channels: for perpendicular input directions \(a,b\), anticommuting Pauli products on the normalized Choi state give \(\|T_1a\|^2+\|T_2b\|^2\le1\). Averaging with \(a,b\) exchanged gives the common ellipsoid bound for the mean readout vectors. In the region left by Jensen, the certified smoothing inequality then gives
\[
\frac{F_n}{\sqrt q}
 \le \mathbb E f_\tau(X)+\frac{uD}{2\tau}
 \le \beta+\frac{\beta u}{1+1/\sqrt b}
 \le \beta\sqrt{1+u}.
\]
Since \(q(1+u)=1\), this proves \(F_n\le\beta_n\).

The small cases were checked before extending the conclusion. For \(n=4\), the replacement certificate used the endpoint shell, Jensen, and 49 optimized boxes, with 211 quadratic tests in the box search. For \(n=6\), one quadratic covered \(\ell\le65/16\) wherever Jensen failed; 75 knot squares gave 78 certified leaves up to \(\ell=5\), and the endpoint shell covered the rest. For \(n=8\), independent power-basis replay reproduced **108 nonnegative leaves and 69 excluded leaves** on 36 squares. These checks do not rely on the unavailable older box witnesses. Finally, one-coordinate deletion gives \(\sup F_{n+1}\le (n+1)\sup F_n/n\); for even \(n\), \(\beta_{n+1}=(n+1)\beta_n/n\) exactly.

**Sharpness, not a counterexample.** Encode the majority symbol \(g(x)\in\{1,2\}\), breaking ties toward \(1\), as \(\rho_x=|g(x)-1\rangle\langle g(x)-1|\). Use the unnormalized Choi matrix \(J=|000\rangle\langle000|+|111\rangle\langle111|\) in input–output–output order, and computational-basis readout for every setting of both receivers. The states and POVM effects are projectors, each POVM sums to \(I\), and \(J\) is positive with \(\operatorname{Tr}_{B_1B_2}J=I\). On each string both receivers guess correctly on exactly \((n+|\sum_j s_j|)/2\) coordinates. Equation (61) therefore gives \(S_1=S_2=1/2+\beta_n/(2n)=S_C(n,2)\), not a strict advantage.
