REPORT:

**No counterexample exists for the proposed pair, for any \(N\ge6\) or any negative \(k\).** The graph formula (35) gave no negative coefficient in 1,521 exact specializations with \(6\le N\le18\) and \(d=-k\) as large as 621. A uniform positive formula then closed the gap between the finite search and the proposed large-\(d\) cutoff. This rules out the family, not counterexamples to Wilson’s conjecture elsewhere.

**Exact certificate.** Put \(h=N-3\), \(R=N+\binom h2+1\), \(\mu=(3,2,1^{h-2})\), and \(\lambda=(2,2,1^{h-1})\). Write \([r]=1+q+\cdots+q^{r-1}\), with \([0]=0\). The computed identity is
\[
\begin{aligned}
q^{dR}[s_\lambda]\frac{J_\mu(x;q,q^{-d})}{(q-1)^N}
={}&[d]^2[d+1]\prod_{i=1}^{h-2}[id]\;\Bigg(
 q^2[(h-1)d][(h+1)d-1]\\
&+q^3[(h-1)d-1][(h+1)d-2]\\
&+2q^{d+2}[(h-1)d][(h-1)d-1]\\
&+\sum_{j=2}^{h-1}q^{jd+2}[(2h-2j)d-2]\Bigg).
\end{aligned}
\]
Every bracket length is nonnegative: even the shortest one in the sum, at \(j=h-1\), is \(2d-2\). Thus the certificate applies starting at \(d=1\), without an asymptotic estimate. For example, at \(N=6,d=1\) the normalized coefficient is \(q^2+6q^3+10q^4+6q^5+q^6\).

**How to reproduce the identity.** Let \(F=[s_\lambda]J_\mu(x;q,t)\), and let \(c_\mu\) be the hook product (1.1). Apply the single-box Macdonald Pieri rule to \(e_1P_{(2,2,1^{h-2})}\). Besides \(\mu\), the only resulting shapes are \(\eta=(2,2,2,1^{h-3})\) and \(\lambda\), both covered by (5.1). Extracting \(s_\lambda\) by ordinary Pieri gives
\[
\frac{F}{c_\mu}
=2+r_{h-2}
-\frac{b_{0,2}}{b_{0,0}}(1+r_{h-3})
-\frac{b_{1,h}b_{0,h-2}}{b_{1,h-2}b_{0,0}},
\quad
b_{a,l}=\frac{1-q^at^{l+1}}{1-q^{a+1}t^l},
\quad
r_s=\frac{(q-1)(1-t^{s+2})}{(1-t)(1-qt^{s+1})}.
\]
Here \(r_s\) is the ratio of the \(p=\ell-1\) and \(p=\ell\) coefficients in (5.1) for a shape with \(s\) singleton rows. By simultaneous inversion in (2.1) and (1.1), the desired normalized coefficient equals \(q^4F(q^{-1},q^d)/(1-q)^N\). Substituting the rational expression above and clearing denominators gave the displayed positive formula with **exact symbolic remainder zero**, keeping \(t^h\) symbolic rather than interpolating from the tested sizes.
