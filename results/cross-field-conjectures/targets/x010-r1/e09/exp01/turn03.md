REPORT:

**The unequal-slope hypothesis is ruled out.** At \(\rho=3\), the six polygon vertices alone carry a design with \(A=B>8/5\) for every \(1/3<t,s<3\) and \(0<\epsilon\le 1/16\). Thus no dictionary support bound can separate the planted path from the dictionary in this range.

The full dictionary had 20 distinct sites in every grid case, after including the leaf roots on all six sides. Minimizing over \(\alpha\in[0,1]\), the smallest numerical dictionary surplus \(L_S-8/5\) was \(0.00633916,\ 0.00153203,\ 0.000379834\) at \(\epsilon=1/16,1/64,1/256\), respectively. Each minimum occurred at \(\{t,s\}=\{1/2,2/3\}\). The sign does not depend on numerical LP accuracy: the following exact certificate covers the whole parameter range.

Set \((q_1,q_2)=(t,s)\), \((g_1,g_2)=(1,-1)\). Group \(i\) has sites \(L_i=g_iL\) and \(X_{i\sigma}=g_i(H+\sigma\epsilon d(q_i))\), \(\sigma=\pm1\). These are dictionary vertices: \(g_i(q_i u+v)=1+q_i\) exposes the corresponding short side, and \(L_1,L_2\) are the unique horizontal extrema. Define
\[
h_i=\epsilon(q_i-1)/2,\quad a_i=\frac4{1-h_i^2},\quad
r_i=\frac{\epsilon a_i(q_i-3)}4,\quad
G=3+\frac{\epsilon^2}{32}\sum_i a_i(q_i-3)^2,
\qquad
\ell_i=G+\frac{\epsilon}{2}(r_1+r_2)-\frac{a_i}{2}(1+\epsilon h_i).
\]
Give \(L_i\) raw mass \(\ell_i\) and \(X_{i\sigma}\) raw mass \(a_i(1+\sigma h_i)/2\). The nonzero raw conductances are
\[
J_{L_i,X_{i\sigma}}=\ell_i,\qquad
J_{X_{i+},X_{i-}}=\frac{2(a_i-\ell_i)-G}{4},\qquad
J_{X_{1\sigma},X_{2\tau}}=\frac{G+\sigma r_1+\tau r_2}{4}.
\]
Divide all masses and conductances by \(N=\sum_i(a_i+\ell_i)\). The three conductance classes have uniform lower bounds **before normalization** of \(248/255,\ 16091/21760,\ 223/340\), respectively; the hub masses are positive since \(|h_i|\le1/16\).

Exact symbolic substitution into (2.1) gave zero for all twelve scalar force residuals and yielded
\[
\boxed{\displaystyle A=B=\frac85+
\frac{\epsilon^2}{10N}\sum_{i=1}^2 a_i(3q_i-1)(3-q_i)>\frac85.}
\]
The split endpoints therefore replace both hubs simultaneously and strictly improve both moments. This eliminates the proposed counterexample, not the possibility of a different counterexample to Conjecture \(\Sigma\).
