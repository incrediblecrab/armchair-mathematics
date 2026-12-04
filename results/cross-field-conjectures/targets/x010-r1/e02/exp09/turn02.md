REPORT:

**No counterexample: the dictionary attains \(s_W(P,\rho)=L_S(P,\rho)=1+z^2\) for every \(0<z\le 1/4\).** This rules out the entire proposed zigzag family, including the unbounded-rate tail \(z=1/m\), \(m\ge4\). At \(m=4\), the rate is \(18\), the exact maximum of \(A\) on dictionary contacts is \(289/160\), and the capacity is \(17/16\).

**Exact certificate.** Write \(k=1+z^2\). The extended rails are the images of \(f=1-q/2\) and \(f=-3/2-q\), for \(-3\le q\le3\), under \((q,f)\mapsto(q+zf,f-zq)\). Their four axis crossings are dictionary sites throughout \(0<z\le1/4\):
\[
(a,0)=\left(-\frac{3k}{2(1+z)},0\right),\quad
(b,0)=\left(\frac{2k}{1+2z},0\right),\quad
(0,c)=\left(0,-\frac{3k}{2(1-z)}\right),\quad
(0,d)=\left(0,\frac{2k}{2-z}\right).
\]
Set \(A_0=-ab\), \(B_0=-cd\). The upper and lower rail lines are \(h(u)=d(1-u/b)\) and \(\ell(u)=c(1-u/a)\). Their slack product is nonnegative on the whole polygon. Using \(Eu=Ev=Euv=0\) from (2.1) gives the exact bound
\[
0\le E[(h(u)-v)(v-\ell(u))]
=B_0\left(1-\frac{A}{A_0}-\frac{B}{B_0}\right).
\]

The horizontal pair attains \((A_0,0)\), so \(A_0\) is the contact-LP maximum of \(A\), not just a lower bound. The vertical pair attains \((0,B_0)\). Indeed, for either axis pair with coordinates \(r<0<s\), take masses \((s,-r)/(s-r)\) and conductance \(J=\lambda p_-p_+\), with the corresponding axis rate \(\lambda\); this satisfies (2.1) at both sites. Give the horizontal design weight
\[
w=\frac{k}{A_0}=\frac{(1+z)(1+2z)}{3k},
\qquad
1-w=\frac{k}{B_0}=\frac{(1-z)(2-z)}{3k}.
\]
Both weights are positive on the stated interval. The mixture has \(A=B=k\), and the slack bound forbids any larger minimum. At \(m=4\), \(B_0=289/112\) and \(w=10/17\).

**Tail root check.** Exact root isolation found one change in the number of leaf roots on the contact rails. For the upper rail and the lower-rail hub at \(q=3\), the count drops from two to zero as \(z\) increases through the unique root of \(4z^4+156z^3+233z^2-156z+4\) in \((0,1/4]\), isolated in \((8657/323904,\;15284/571855)\). Neither root is needed: the four axis contacts certify equality on both sides and at the transition.
