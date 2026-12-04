REPORT:

The five-knot hypothesis is **ruled out**. The exact first dictionary slope is
\[
R=\frac{635+224\sqrt7}{218}.
\]
No admissible choice of the two flanks, even asymmetric ones, satisfies \(B-45/4>R(5/2-A)\). The best slope is attained, but the path attaining it is already in the dictionary. This does not settle \(\Sigma\) for other polygons.

**Attaining path.** Write \(H\) for the leaf height on a flank, \(b=6y-9\), and \(r=4yH/(3H+b)\). Normalize the horizontal force from the centre to each neighbour to one; the two forces must agree by centre balance. Solving (2.1) gives the flank’s share of the centre mass, neighbour mass, and leaf mass as
\[
m_c=\frac{b+5}{20y},\qquad
m_y=\frac{3H-5}{3y(H-b)},\qquad
m_r=\frac{5-3b}{3r(H-b)}.
\]
The two conductances are \(1/y\) and \(m_r r/(r-y)\). Take \(y=1\) on both sides, \(H=3\) on the left, and \(H=h=(8+2\sqrt7)/3\) on the right. The right leaf is the upper-side leaf root attached to \((1,-3)\). The left flank contributes zero deficit and gain relative to the anchor. On the right their ratio is
\[
\left.\frac{9(H-1)(4H-5)}{2(9H-5)}\right|_{H=h}=R,
\]
with strictly positive raw deficit \(91/12-21\sqrt7/8\).

**Full-dictionary upper certificate.** Set \(C=45/4+(5/2)R\), \(c=(11-2R)/16\). On the 20 dictionary sites use
\[
U(u,v)=
\begin{cases}
\bigl(\operatorname{sgn}(u)(33+9v)/4,\ c+(6-9|u|)/4\bigr),&u\ne0,\\
(0,c),&u=0.
\end{cases}
\]
Exact substitution at the vertices, axis crossings, normal tangencies and side leaf roots gave \(C-Ru^2-v^2-U\cdot\Lambda x\ge0\) at all 20 sites, with equality precisely at the five knots and the right cap leaf. Of the 190 pair works, 75 were zero and 115 strictly positive. Summing against masses and conductances proves \(RA+B\le C\).

**Exact flank feasibility test.** Put \(m=m_c+m_y+m_r\), \(D=5m/2-m_y y^2-m_r r^2\), and \(G=25m_c+b^2m_y+H^2m_r-45m/4\). Containment and \(r\le2\) imply \(3\le H\le9/2\); even the less restrictive right cap requires \(y\ge3(H-4)(H-3)/(24-5H)\). All displayed masses and conductances are positive on the admissible domain.

The following coefficient check certifies \(RD-G\ge0\) without sampling. Form the polynomial \(P=72Hy(H+2y-3)(RD-G)\); its prefactor is positive. On each row substitute \(y=(Y+(5/4)z)/(1+z)\) and then \(H=(a+b'w)/(1+w)\), for \(z,w\ge0\), clearing positive denominators at each step:

| Height interval \([a,b']\) | Lower endpoint \(Y\) for \(y\) | Positive coefficients | Negative coefficients |
|---|---|---:|---:|
| \([3,h]\) | \(1\) | 10 | 0 |
| \([h,9/2]\) | \(3(H-4)(H-3)/(24-5H)\) | 20 | 0 |

The signs were computed in \(\mathbb Q(\sqrt7)\); endpoints follow by continuity. Thus **each flank separately** has nonpositive excess \(G-RD\). Adding the flanks and normalizing cannot produce a strict gain.
