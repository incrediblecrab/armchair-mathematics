REPORT:

**No counterexample for any of the three cuts.** At \(\rho=3\), the original dictionary, each cut dictionary, and each union have the same unique Pareto-maximal moment pair: \((A,B)=(3,4)\). In fact, all four polygons satisfy \(L_S=s_W=3\).

The simultaneous feasibility certificate uses four sites common to every dictionary:
\[
L=(-3,-4),\quad H=(-2,3),\quad M=(0,1),\quad T=(3/2,-1/2).
\]
Here \(L,H\) are vertices, \(M\) is an axis crossing, and \(T\) is the tangency on \(u+v=1\), where \(u+3v=0\). In that order take masses \((2,3,3,8)/16\). The only positive conductances are
\[
(J_{LH},J_{LM},J_{HM},J_{MT})=(42,18,69,128)/256.
\]
The four cable-force sums in (2.1) are respectively \((-6,-24),(-6,27),(0,9),(12,-12)\), all divided by \(16\), exactly \(p_i\Lambda x_i\). The moments are \(A=48/16=3\) and \(B=64/16=4\).

**Exact upper certificate.** Every design in \(P\) has \(Eu=Ev=Euv=0\), so the polygon slacks give
\[
3-A=E[(u+3)(1-u-v)]\ge0,\qquad
4-B=E[(v+4)(1-u-v)]\ge0.
\]
Thus the common design solves every union support LP with nonnegative weights: its value is \(3w_1+4w_2\). No other union point can separate the dictionaries, even after diagonal scaling.

For reproducibility, write \(X(r)=(r,1-r)\). The ten shared dictionary sites are
\[
C=\left\{L,H,M,T,(-3,3),(-3,0),(0,-4),(1,0),
 X\!\left(\frac{\sqrt{193}-11}{4}\right),
 X\!\left(\frac{\sqrt{22}-2}{2}\right)\right\}.
\]
The original dictionary adds \((5,-4)\) and \((-3,4/7)\). For each tested cut \(zu+z^3v\le1\), put \(b=z^{-1}+4z^2\) and \(d=1/[z(1+z)]\). Substituting each vertex into \(K_h=(2u-3h_u)v+h_vu\) and retaining roots on the sides gives the cut dictionary \(C\) together with
\[
(b,-4),\quad X(1+d),\quad
\left(-3,\frac4{2+b}\right),\quad
\left(-3,\frac d{3+d}\right),\quad
\left(\frac{12(1+d)}{8+d},-4\right),\quad
\left(\frac3{2z},-\frac1{2z^3}\right).
\]
At \(z=1/2\) the first, fifth, and sixth additions coincide. Thus the cut dictionaries have \(14,16,16\) distinct sites at \(z=1/2,2/3,3/4\), and their unions with the original have \(16,18,18\). The cuts change the dictionaries but preserve the four sites that attain both unrestricted bounds.
