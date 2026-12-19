REPORT:
**The single bridge is not a counterexample.** For the quadrilateral with cyclic vertices \(L(-1),R(-6),R(2),L(5/4)\), scaled vertically by \(\sqrt{223/178}\), I obtain exactly
\[
L_S(P,4)=s_W(P,4)=\frac{223}{109}.
\]
Three vertices and two axis crossings suffice; no nonvertex leaf root is needed.

In raw coordinates, applying Definition 8.1 with all four vertex hubs gives these contact ordinates:
\[
\begin{aligned}
L:&\quad -1,\ (71-\sqrt{5113})/6,\ 0,\ 5/4,\\
R:&\quad -6,\ (-91+\sqrt{6841})/24,\ 0,\ (-25+\sqrt{697})/6,\ 2.
\end{aligned}
\]
For every design, \(Eu=Ev=Euv=0\) gives
\[
0\le E[(u-L_u(v))(R_u(v)-u)]=\frac94-A-\frac B8.
\]
Equality forces support on the two contact sides. On their union, \((5/4-v)(R_u(v)-u)\ge0\); taking expectations gives \(15/4-B/2\ge0\). Thus even unrestricted cables on the contact dictionary cannot give raw \(B>15/2\).

**The bound \(B=15/2\) is attained.** In site order \(L(5/4),R(-6),R(0),R(2)\), take masses \((1536,355,84,105)/2080\) and nonzero conductances
\[
(J_{12},J_{13},J_{23},J_{24})
=\left(\frac{426}{845},\frac{126}{4225},\frac{21}{3380},\frac{21}{416}\right).
\]
Substitution in (2.1) gives zero force residual at every site and raw moments \((21/16,15/2)\). Give this design weight \(356/1635\) and the horizontal pair \(L(0),R(0)\) the remaining weight. The pair has masses \((4/5,1/5)\), conductance \(4/25\), and moments \((9/4,0)\). The mixture therefore has raw moments exactly \((223/109,178/109)\). After scaling, both equal \(223/109\); the side-slack bound above proves optimality over the whole polygon.

**The obstruction also fails along the proposed continuation.** For \(r>2\), take \(a=1+1/r,\ b=-2(r-1)\), \(L_r(v)=((v-r+1)/r,v)\), and \(R_r(v)=(2(v-b)/r,v)\). The exact bridge target and contact-dictionary maximum satisfy
\[
B_0=2-\frac{10r(r-2)}{25r(r-2)+18}
\;<\;2\;<\;B_{\max}=2(r-1)\min\{r-1,a\}.
\]
The two upper bounds in this minimum follow from \(A+2B/r^2\le4(r-1)^2/r^2\) and the contact-side slack \((a-v)(R_{r,u}(v)-u)\ge0\). For \(r\le1+\sqrt2\), the vertical axis pair \(L_r(r-1),R_r(b)\) attains the maximum. For larger \(r\), set \(H=L_r(a),D=R_r(b),Z=R_r(0),Y=R_r(2)\), and write \(h=H_u,\ z=Z_u,\ d=R_{r,u}(a)-h\). An exact maximizing design has unnormalized masses
\[
m_H=1,\quad m_Y=-\frac{ha}{2Y_u},\quad
m_Z=-\frac{h(2-a)}{2z},\quad m_D=-\frac{a+2m_Y}{b}
\]
and cables
\[
J_{HD}=-2b\,m_D/d,\quad J_{HZ}=z\,m_Z/d,\quad
J_{DZ}=-aJ_{HZ}/b,\quad J_{DY}=m_Y.
\]
Normalize masses and cables by the same total mass. These satisfy (2.1) identically and are positive since \(h<0\). Mixing with the horizontal axis pair reaches \(B_0\) while preserving equality in the side-slack bound, hence reproduces the bridge’s \(A_0\) as well. This rules out the tested family, not counterexamples to Σ in general.
