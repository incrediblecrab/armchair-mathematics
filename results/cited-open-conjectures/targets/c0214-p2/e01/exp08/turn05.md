REPORT:

No counterexample was found. All **539,072 nonconstant coefficients** were strictly positive across 791 shapes; every constant coefficient was zero. This covers every \(1\le p<q\le40\), plus \(q=48,80,128\) with \(p\in\{1,q/4,q-1\}\), and \((p,q)=(1,200),(199,200)\). The largest polynomial had degree \(41{,}406\).

The exact computation gave a stronger certificate than the linear-term test. Write \(h=p+q+6\). For every tested pair, the order polynomial was \(F(t)/F(1)\), where
\[
F(t)=
\prod_{i=1}^{p}\prod_{j=1}^{q}(t+i+j+2)
\prod_{k=0}^{h}(t+k)
\prod_{k=2}^{h-2}(t+k)\;
Q_{p,q}\bigl(t(t+h)\bigr),
\]
and **every coefficient of \(Q_{p,q}\) was positive**. I recovered the four-entry Weyl sum by exact interpolation at its degree bound \(4(p+q)+10\), then verified the factors by exact polynomial division rather than assuming them.

For example, \((p,q)=(1,2)\) gives \(\lambda/\mu=(7,6,5,4,3)/(1)\) and
\[
Q_{1,2}(u)=112068+15040u+673u^2+10u^3,\qquad
[t]\Omega(t)=\frac{283}{51480}.
\]
An independent count directly from the row and column inequalities agreed at every \(t=0,\ldots,24\), enough to determine this degree-24 polynomial.

The linear coefficient strictly decreased in all 741 adjacent comparisons in each parameter direction on the grid, but never became negative. This family looks unpromising as a source of counterexamples: the evidence favors positivity, without proving it for untested parameters or general shifted skew shapes.
