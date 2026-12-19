REPORT:

The displaced degree-three hub gives **no counterexample**. At \(k=3,\rho=6\), the planted hub is absent from the dictionary, but a five-site dictionary design attains \(L_S=s_W=2\). The same redistribution works along the entire large-rate continuation below.

Write \(L=(6,-4)/5,\ M=(-12,-2)/5,\ N=(4,-6)/5,\ D=(16,116)/45\). Generating all Definition 8.1 contacts on the two equality sides gave these abscissae:
\[
\begin{aligned}
LD &: \quad 6/5,\quad 1,\quad (\sqrt{1513}-19)/20,\quad 16/45,\\
MN &: \quad -12/5,\quad (-34\pm2\sqrt{1153})/45,\quad 0,\quad 4/5.
\end{aligned}
\]
The missing hub has abscissa \(2/5\) on \(LD\). Testing all contact pairs, not just stars, produced a rational certificate using only the four vertices and the axis crossing \(Y=(1,0)\). In site order \((L,Y,D,M,N)\) and cable order \((LD,YD,YM,YN,DM,DN)\), it is
\[
p=\left(\frac4{19},\frac2{29},\frac{243}{1102},\frac14,\frac14\right),\qquad
J=\left(\frac{108}{361},\frac{108}{5887},\frac3{203},\frac1{29},\frac{81}{406},\frac{27}{58}\right).
\]
All other cables are zero. Exact substitution gives \(\sum p_i=1\), zero residual in (2.1) at every site, and \(A=B=2\). Both factors of \((4-4u-v)(4+u+4v)\) are nonnegative on the polygon. Its expectation is \(16-4A-4B\), since \(Eu=Ev=Euv=0\). Thus no design can exceed \(2\).

**Large-rate certificate.** Set \(t=1/k\in(0,1/3]\), \(z=(1+t)/(1-t)\), \(\rho=z/t\), and \(h=2(k-1)/(k^2+1)\). Take
\[
(H,L,M,N)=h\big((1,\rho),(k,-z),(-\rho,-1),(z,-k)\big).
\]
On \(X(s)=L+s(H-L)\), put \(Y=X(y)\), \(D=X(b)\), where \(y=t/(1+t)\) and \(b=1+at/(1-t)\), \(0<a\le1\). The polygon is \(\operatorname{conv}\{L,D,M,N\}\); \(Y\) is its \(v=0\) crossing on \(LD\). The choice \(a=t^2\) recovers the stated seed at \(k=3\).

The redistribution works because \(H=wY+(1-w)D\), with \(w=(b-1)/(b-y)\). Splitting each old cable from \(M,N\) in these proportions preserves its force at that vertex. Explicitly, let \(m=1/4\) and \(j_i=m\,i_u/(i_u-H_u)\) for \(i=L,M,N\). In the same site and cable orders as above, use
\[
p=\left(m\frac{(1-a)(1-t)}{1-t+at},\ \frac{mw}{y},\ \frac{m(1-w)}b,\ m,\ m\right),
\]
\[
J=\left(\frac{p_Lj_L}{mb},\
-\frac{w(j_M M_v+j_N N_v)}{D_v},\
wj_M,\ wj_N,\ (1-w)j_M,\ (1-w)j_N\right).
\]
Symbolic substitution gives (2.1), normalization, and \(A=B=2\) identically. All signs are nonnegative throughout the parameter range; at \(a=1\), delete the zero-mass site \(L\). The nonnegative side-slack product \((2z-z^2u-v)(2z+u+z^2v)\) has expectation \(z^2(4-A-B)\), certifying optimality. Thus even as \(\rho\to\infty\), displacing this hub does not separate the two capacities.
