REPORT:

**No counterexample. The proposed \(A_9\) seed comparison is excluded for all powers:** every monomial in the rotated cluster \(T'\) has gap-free, log-concave, hence unimodal coordinate slices in \(T\). This does not settle seed independence for other pairs of seeds.

The exact search checked **160,241** nonempty \(03\)-rows exhaustively across five power choices, including **24,201** rows where different heights contributed to the same coefficient. All **335,942** interior log-concavity inequalities passed; the smallest ratio \(a_q^2/(a_{q-1}a_{q+1})\) was \(5/3\). A further **11,920** sampled rows at higher asymmetric powers passed. Their smallest ratio was \(5069407/4370998\): the rows flattened but did not develop a dip.

**A Ptolemy-verified mixed row.** Take
\[
M=p_{15}^3p_{59}^2p_{19}\,p_{13}^2p_{57}p_{9,11}\,p_{14}p_{58}p_{09}.
\]
In the stated seed order, fix the exponent vector to \((-4,-2,2,-2,q,-2,-1,-2,-2)\). The complete row is
\[
(a_{-5},a_{-4},a_{-3},a_{-2},a_{-1})=(12,216,408,216,12),
\qquad a_q=0\ \text{otherwise}.
\]
Three heights contribute: the row polynomial is \((1+z)^2(12z^{-5}+192z^{-4}+12z^{-3})\). Direct Ptolemy expansion agreed with the height sum on all 60,135 nonempty \(03\)-rows of this \(M\).

**Why higher powers cannot produce a failure here.** Use cyclic indices and write
\[
x=(p_{04},p_{48},p_{08}),\quad y=(p_{02},p_{46},p_{8,10}),\quad
z=(p_{03},p_{47},p_{8,11}).
\]
Write \(M=\prod_i D_i^{a_i}U_i^{b_i}V_i^{c_i}\), where \(D=(p_{15},p_{59},p_{19})\), \(U=(p_{13},p_{57},p_{9,11})\), and \(V=(p_{14},p_{58},p_{09})\). Ptolemy gives
\[
U_i=(1+z_i)/y_i,\quad V_i=(1+x_iU_i)/z_i,\quad
D_i=(1+W_i+W_iW_{i+1})/x_i,\quad W_i=x_{i-1}V_i/x_{i+1}.
\]

View each \(D_i\) choice as a path of length \(0,1,2\) starting at \(i\) on the directed three-cycle. Let \(h_i\) count uses of edge \(i\to i+1\), and let \(k_i\) count selections of \(x_iU_i\) from the \(n_i=c_i+h_i\) copies of \(V_i\). In a \(z_0\)-row, the fixed exponents
\[
\alpha_{y_i}=-b_i-k_i,\qquad
\alpha_{x_i}=-a_i+h_{i+1}-h_{i-1}+k_i
\]
fix every \(k_i\) and every height difference. Thus \(h_i=t+s_i\), with \(t=h_0\), and the endpoint counts \(m_i=a_i+h_{i-1}-h_i\) are fixed.

The key is that the core multiplicities \(H_t\) on this fiber are **Ferrers-board hit numbers**. Match the labeled starts to labeled endpoint slots of multiplicities \(m_i\). A match uses edge \(0\to1\) precisely when start \(0\) ends at \(1\) or \(2\), or start \(2\) ends at \(1\). These hit sets are nested. For their indicator matrix \(B\), the hit polynomial is
\[
\sum_t H_t u^t=\frac{\operatorname{per}(J+(u-1)B)}{\prod_i m_i!},
\]
where \(J\) is all ones. Ordering starts as \(0,2,1\) makes every column of \(B\) weakly decreasing. The monotone column permanent theorem gives real-rootedness of \(\operatorname{per}(vJ+B)\); substituting \(v=1/(u-1)\) and clearing the denominator gives real-rootedness of the hit polynomial. Its coefficients are nonnegative, so \(H_t\) is log-concave with interval support.

Finally, before the free \(z_0\) choice, the weight at height \(t\) is exactly
\[
H_t\prod_{i=0}^2\binom{n_i}{k_i}
       \prod_{i=1}^2\binom{b_i+k_i}{\alpha_{z_i}+n_i}.
\]
Each binomial is log-concave with interval support in \(t\), since \(n_i=t+\text{constant}\). Their pointwise product with \(H_t\) retains both properties. The complete row is its reversal and shift convolved with \(\binom{b_0+k_0}{\cdot}\), which also preserves both properties. Rotation covers the other two \(z\)-directions; the grading \(\deg x_i=\deg y_i=1,\ \deg z_i=0\) makes every \(x_i\)- or \(y_i\)-slice empty or singleton. Thus the height mixing is genuine, but it cannot defeat either inequality in this family.
