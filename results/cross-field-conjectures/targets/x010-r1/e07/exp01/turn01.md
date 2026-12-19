REPORT:

**The rotation hinges extend the facet exactly.** At \(\rho=4\), every design in the five-knot polygon satisfies \(kA+B\le C\), and two dictionary designs attain equality at distinct moment pairs. Thus this facet cannot yield a counterexample to Conjecture \(\Sigma\). The general conjecture remains open.

**Endpoint designs.** Label the lower knots \(g_-,h_-,o,h_+,g_+\) in increasing abscissa order. The second right leaf is
\[
T=(t,4+t/4),\qquad t=\frac{-16+8\sqrt7}{3}.
\]
Indeed, on the cap, \(4K_{h_+}(u,4+u/4)=3u^2+32u-64\). A useful exact identity is
\[
k=\frac{99+9t}{10+6t}.
\]

Both designs are paths \(g_-,h_-,o,h_+,X\), with \(X=(x,y)\) either \(g_+\) or \(T\). Put
\[
d=y+5-2x,\quad e=y+12x-9,\quad
m=\frac{90d}{e},\quad n=\frac{1260(x-1)}{xe},\quad Z=73+m+n.
\]
The masses and the four consecutive conductances are respectively
\[
p=\frac{(35,20,18,m,n)}{Z},\qquad
J=\frac{(70,90,90,1260/e)}{Z}.
\]
All entries are positive. Before division by \(Z\), the first three cable resultants are \((-70,420),(-20,-240),(0,-360)\); the last two are \((m,-12m)\) and \(n(x,4y)\), using \(K_{h_+}(X)=0\). This verifies (2.1). The exact moment pairs are
\[
(A,B)=\frac1Z\bigl(160+m+x^2n,\;945+9m+y^2n\bigr).
\]
For \(g_+\) this is \((5/2,45/4)\). For \(T\), \(A<5/2\): the first four sites obey \(v=2u^2-5\), whereas \(T\) lies strictly above that parabola and \(Ev=0\).

**Hinge certificate.** Write \(Q(u,v)=(-v,u)\) and \(H(h,d;x)=\mathbf1_{\det(d,x-h)>0}Q(x-h)\). Set
\[
w=\frac{k+36}{18},\qquad b=w-\frac34>0,\qquad V=\left(\frac32,-\frac1{16}-\frac{k}{8}\right).
\]
The field is
\[
U(x)=V-wQ(x-h_+)
+bH(h_+,T-h_+;x)
+\frac32H(o,(0,1);x)
+bH(h_-,(0,1);x).
\]
The cable union explains the cut choices. A cut from \(h_-\) or \(o\) to the cap at or to the right of \(T\) fails the zero-work test on \(h_+T\), including one trace when the cut ends at \(T\). The two vertical cuts avoid this cable. The third cut runs *along* \(h_+T\), so even its trace jump does zero work there. Each retained hinge does zero work on every path cable, and has nonnegative work on every pair in the polygon.

**Exact trace check.** Let \(F=ku^2+v^2+U\cdot\Lambda x\). In the left and right outer cells, respectively,
\[
\begin{aligned}
F-C&=(v+6u+9)(v+ku/6-C/9),\\
F-C&=(v-6u+9)(v-ku/6-C/9).
\end{aligned}
\]
The first factors are polygon slacks. On the left, \(u\le-1\) and the cap bounds the second factor by \(5/2-4k/9<0\), since \(k>45/8\). On the right, the second factor is negative at \(h_+\), zero at \(T\) by the identity for \(k\), and decreases along the cap to the right of \(T\). It is therefore nonpositive on the whole right cell.

In the two inner cells the rotation coefficients are \(+3/4\) and \(-3/4\). Both quadratics are strictly convex: \(\det(\nabla^2F/2)=k-81/64>0\). Their vertex traces equal \(C\) at the incident lower knots and at \(T\); the only remaining vertex values are
\[
F(-1,15/4)=315/16-7k/8<C,\qquad F(0,4)=27-2k<C.
\]
This checks both traces of every cut. There is no missed interior edge maximum: the outer lower traces are flat, the vertical and cap traces are convex, and on \(h_+T\) the outer trace has quadratic coefficient
\[
(\Delta v-6\Delta u)(\Delta v-k\Delta u/6)>0,
\qquad \Delta v/\Delta u=1+16/t>6.
\]

Consequently \(F\le C\) throughout the polygon. Summing (2.1) against \(U\) gives \(kA+B\le C\); both paths attain equality because all their site traces equal \(C\) and all their cable work vanishes. In particular, adding two movable sites on different flanks, even with a cable between them, cannot improve this support direction.
