REPORT:

**No counterexample exists in the proposed family.** For every even \(t\ge2\), the squared margin \(M_t=(2n/3)^2-s^+(G_t)\) satisfies
\[
M_t\ge \frac t3+\frac{16}{9}>0.
\]
The exact quotient calculation also confirms the predicted \(11t/6\) leading margin and identifies the next term: \(M_t=11t/6+\sqrt{t/2}+O(1)\).

**Certificate for every parameter.** The core contains a triangle. Neither \(x\) nor \(y\) sees \(A\), and their common core neighbors lie in the independent set \(C\), so no \(K_4\) exists. Thus \(\omega=3\) and \(n=3t+2\). The graph has \(m=3t^2+3t\) edges. Deleting \(x\) leaves a 3-colorable graph \(H\) with \(3t^2+3t/2\) edges: give \(y\) the color of \(A\). By Ando–Lin, \(s^-(H)\ge 2m(H)/3\), where \(s^-\) sums the squared negative eigenvalues. Interlacing then gives
\[
s^+(G_t)=2m-s^-(G_t)\le 2m-s^-(H)\le 4t^2+5t.
\]
Subtracting from \((2t+4/3)^2\) gives the claimed strict margin.

**Exact spectral computation.** In cell order \(A,B_x,B_y,\{c_0\},C\setminus\{c_0\},x,y\), with \(c_0\) the omitted neighbor, let \(P_t(z)\) be the characteristic polynomial of the cell adjacency matrix times \(\operatorname{diag}(t,t/2,t/2,1,t-1,1,1)\). All other eigenvalues are zero. At \(t=2\),
\[
P_2(z)=z^7-18z^5-24z^4+31z^3+36z^2-21z-4.
\]
Endpoint signs isolate positive roots in \((0,1),(1,3/2),(4,5)\); Descartes’ rule permits no others. Thus even these coarse intervals certify \(s^+<113/4<256/9=(2n/3)^2\).

For the trend, the exact leading coefficients of the same determinant at three scales are
\[
\begin{aligned}
t^{-5}P_t(2t+3/4+z/t)&\longrightarrow 144z+81/2,\\
h^{-8}P_{2h^2}(h-1/2+z/h)&\longrightarrow 12-32z,\qquad h=\sqrt{t/2},\\
t^{-4}P_t(z)&\longrightarrow z^2-5z/4-1/2 .
\end{aligned}
\]
The simple roots give three positive branches; interlacing with the core permits at most three. In particular, \(2n/3-\lambda_1\to7/12\), while \(s^+-\lambda_1^2=t/2-\sqrt{t/2}+O(1)\). The extra positive energy grows without bound, but not fast enough to cross (3). This settles the proposed family, not the general conjecture.
