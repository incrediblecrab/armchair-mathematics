I don’t have a counterexample. **The classical \(q=1\) specialization of Macdonald polynomials rules out eventual negativity on every fixed interior ray in the first hypothesis.** It does not rule out a negative coefficient at finite \(h\). For the other two hypotheses, Macdonald’s branching and Pieri rules give independent exact tests.

**1. Size eight: determine the leading sign without root isolation.** Write \(W=\sum_j\binom{\mu'_j+1}{2}\), and use the numerator \(N(q,u)=(-1)^8u^W[s_\lambda]J_\mu(X;q,u^{-1})\). This choice just fixes the allowed monomial shift. Macdonald’s specialization \(P_\mu(X;1,t)=\prod_j e_{\mu'_j}(X)\), together with (1.1) and Young’s rule, gives
\[
N(1,u)=K_{\lambda',\mu'}\prod_{i=1}^8(1-u^{w_i}),
\]
where the list \(w\) contains \(1,\ldots,\mu'_j\) for each column \(j\). The Kostka number \(K_{\lambda',\mu'}\) is strictly positive for every \(\lambda\unlhd\mu\); targets outside that dominance range are identically zero by triangularity.

In the proposed binomial sum, the coefficient of \(h^7\) is independent of the offsets \(a\), so summing over \(a\) uses exactly \(N(1,u)\). With \(x=v+\theta\) and \(y_+=\max(y,0)\), it is
\[
[h^7]P(h,\theta h)=
\frac{K_{\lambda',\mu'}}{7!}
\sum_{S\subseteq[8]}(-1)^{|S|}
\left(x-\sum_{i\in S}w_i\right)_+^7.
\]
The sum divided by \(7!\) is the convolution of the eight interval indicators \(\mathbf 1_{[0,w_i]}\), hence is **strictly positive for \(0<x<W\)**. Here \(W=13\) for \((4,3,1)\) and \(W=15\) for \((3,3,2)\). This includes \(v=0\), where the leading coefficient is simply \(K_{\lambda',\mu'}\theta^7/7!\). For \(v\ge W\), the proposed gap \(s>A\) lies beyond the numerator degree \(Wh+A\), so it contributes nothing after exact division. The worthwhile root-isolation test is therefore on the **full** polynomial \(P(mj,rj)\) for each selected slope \(r/m\): check admissible integers \(j\) in its negative intervals.

**2. Four rows: use one-variable branching before specializing.** For the starting target, its last part \(1\) makes the alternant extraction particularly small. Put \(X=(x_1,x_2,x_3)\) and \(y=x_4\). Since \(\Delta_4=\Delta_3\prod_{i=1}^3(x_i-y)\),
\[
[y]\Delta_4J_\mu(X,y)
=\Delta_3\bigl(e_3(X)[y]J_\mu(X,y)-e_2(X)J_\mu(X,0)\bigr).
\]
Macdonald’s branching rule computes \([y]J_\mu\) using only the three shapes obtained by deleting one removable cell from \(\mu\). This gives an independent three-variable check at both \(h=2\) and \(3\), without dividing by a specialized eigenvalue difference. For the wider scan, a last part \(r\le4\) needs only horizontal strips of sizes at most \(r\). Combine terms at generic \(t\) before substituting \(t=q^{-h}\).

**3. Three columns: invert vertical Pieri instead of standardizing barred letters.** Expand at generic parameters
\[
J_\mu=\sum_{\nu\unlhd\mu} C_\nu(q,t)e_{\nu'},\qquad
e_{\nu'}=\prod_j e_{\nu'_j}.
\]
The vertical Pieri rule gives the unitriangular expansion of each \(e_{\nu'}\) in the \(P\)-basis, so triangular inversion determines the \(C_\nu\) exactly. Every \(\nu\unlhd\mu\) here has width at most three: each product requires at most **three vertical-strip steps**. Applying \(\omega\) and evaluating at \((1,z)\) then gives
\[
[s_{(2^a,1^{18-2a})}]J_\mu
=\sum_{\nu\unlhd\mu} C_\nu(q,t)\,
[z^a](1-z)\prod_j(1+z+\cdots+z^{\nu'_j}).
\]
Thus one generic inversion per input serves all three targets and all three specializations. Keeping the separate \(z^a\) and \(z^{a-1}\) coefficients before subtraction gives precisely the two integers requested for a certificate, without relying on a barred-letter tie convention.
