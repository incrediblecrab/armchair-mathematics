REPORT:

**No counterexample.** At each of \(\rho=16,32,64\), on both sides of the collision and at the collision itself, every positive upper-frontier vertex of \(T\) is attained on \(S\). Thus the two prescribed mates add no undominated moment pair, even after mixing. The collision changes the frontier, but the dictionary captures that change exactly.

| \(k\) | Size \(S\to T\) | Frontier vertices at each rate | Exact capacity at \(\rho=16\) |
|---:|---:|---:|---:|
| \(-1\) | \(20\to22\) | 3 | \(502900846216/761235182361\) |
| \(0\) | \(19\to21\) | 3 | \(381427/577152\) |
| \(1\) | \(20\to22\) | 5 | \(33131938048/50114837097\) |

For example, at \((\rho,k)=(16,0)\) the common frontier vertices are \((5/14,1783/2088)\), \((15/16,26333/54288)\), and \((1,4/9)\). For \(k=1\), the two additional corners involve quadratic leaf roots already in \(S\). The frontier checks used exact dictionary force balances for each vertex and monotone-field bounds on all of \(T\) for every intervening edge.

**Stronger capacity result.** Write \(r=\rho,\ z=1/3,\ g=2/3\). For every \(r\ge16\) and \(2/3\le r(w-z)\le5/6\), a band containing every prescribed \(|k|\le1\), I obtained
\[
s_W(P,r)=L_S(P,r)=\frac{q+g^2+h}{1+q},\qquad
h=\frac{(1-g^2)(w^2-z^2)}
{(1-w^2)(1+z)[r(2-z-w)-2]},\qquad
q=\frac{1-g^2}{1-w^2}-rh .
\]

The certificate is reproducible using only the six vertices. Label them \(a,b,c,d,e,f\) cyclically starting at \((-1,-g)\), with \(b=(w,-1)\) and \(e=(z,1)\). For the lower bound, solve (2.1), normalization, and \(A=B\) on the eight cables \(ab,af,bc,bd,be,bf,cd,ef\). All six masses and eight conductances are strictly positive throughout the band.

For the upper bound, cut from \(b\) to the midpoint of \(de\). On the right use
\[
F_R=q u^2+v^2+hu-h(r-1+rw)v(u-1);
\]
on the left use \(F_L=F_R+2hK_b\). The added term is a positive boundary hinge, so \(qA+B\le E[F]\) by (2.1). Both branches are convex, equal \(q+g^2+h\) at their incident polygon vertices, and are strictly below it at the cut midpoint. This bounds the **whole polygon**, not just \(T\). The positivity, convexity, and midpoint signs were checked with exact rational Bernstein coefficients after substituting \(x=16/r,\ y=6r(w-z)-4\).

The prescribed collision mechanism is therefore ruled out for capacity throughout this band; the general conjecture remains open.
