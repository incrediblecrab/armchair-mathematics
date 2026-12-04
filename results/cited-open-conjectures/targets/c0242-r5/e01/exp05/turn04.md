REPORT:
**The entire 16-layer stencil family is ruled out.** For every odd \(b\ge5\), \(h\ge1\), and \(m\ge h+b+4\), the profile has deficit either \(0\) or \(2\). This excludes every qualifying \(m\ge4097\) without an upper cutoff. It does not settle Conjecture 1.1 for other profiles.

The exact gcd was \(1\) in all 2,560 cases with \(b=5,7,\ldots,23\) and \(1\le h\le256\); in each case \(\deg P=b+2\). For \(b=5\), the shift resultant after removing polynomial content had degree 54 in \(h\) and no positive integer root. The following exact obstruction explains why the search cannot succeed even at untested parameters.

Write \(C_j(t)=\binom{2j}{j+t}\), \(D_j(t)=C_j(t)-C_j(t+1)\), and \(A_j=\sum_{r\in R}(-1)^r C_j(h+r)\), taking out-of-range binomials as zero. Pairing adjacent offsets gives
\[
A_j=\sum_{t\in T}\epsilon_tD_j(t),\qquad
T=(h,h+3,h+b,h+b+3),\quad \epsilon=(+1,-1,-1,+1).
\]
Put \(w_t=\epsilon_tD_m(t)\) and \(x_t=t(t+1)\). If \(A_m=A_{m-1}=0\), then \(\sum w_t=\sum w_tx_t=0\), since
\[
2m(2m-1)D_{m-1}(t)=[m(m+1)-x_t]D_m(t).
\]

Now set \(U_t=(2t+1)/D_m(t)\). We also have \(\sum w_tU_t=\sum\epsilon_t(2t+1)=0\). But the consecutive secant slope of \(U_t\) against \(x_t\) is \(U_t/(m-t)\), and its increase to the next slope is
\[
\frac{(2t+3)U_t}{(m-t)(m-t-1)}>0.
\]
Thus the secant line \(\ell\) through the two middle points lies strictly **below** both outer points. Only the positive weights contribute to \(\sum w_t[U_t-\ell(x_t)]\), making it strictly positive. The three vanishing sums require it to be zero. Hence \(A_m,A_{m-1}\) cannot both vanish.

Finally, the paper’s zeroth and second moments, centered at \(m\) and divided by \(2(-1)^{m+h}\), are exactly \(A_m\) and \(m^2A_m-2m(2m-1)A_{m-1}\). The first centered moment vanishes by reflection. The first nonzero moment is therefore at order \(0\) or \(2\), giving the claimed deficit by Lemma 3.1. Direct integer binomial sums independently confirmed the moment identities and positive secant gap in all 132 checks, including at the support boundary and at \(m=4097\).
