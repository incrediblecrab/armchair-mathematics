REPORT:
**H2 is ruled out.** Gluing three projective planes at a point and then deleting that point always gives a dual Chow polynomial with **six distinct negative zeros**, even when the planes have different characteristics. All 220 prescribed prime-power triples passed; the symbolic certificate covers every order triple, not just the grid.

I computed the 64 flag counts from the 53 flat types. With rows indexed by upper local type and columns by lower local type, the containment matrices were
\[
\begin{pmatrix}1&0&0\\1&1&0\\1&q+1&1\end{pmatrix}
\quad\text{within either branch},\qquad
\begin{pmatrix}1&0&0\\1&q&0\\1&q(q+1)&q^2\end{pmatrix}
\quad\text{from a lower nonspanning to an upper spanning type}.
\]
Multiplying the three local counts per fixed upper flat, then applying flag inclusion–exclusion and Theorem 4.9, gives \(G(t)=g_0+g_1t+g_2t^2+g_3t^3\), with \(g_0=(q_1q_2q_3)^3-q_1q_2q_3\).

**Exact positivity certificate.** By symmetry, sort the orders and set \(q_1=2+u,\ q_2=q_1+v,\ q_3=q_2+w\). Expansion over \(\mathbb Z[u,v,w]\) gave:

| Polynomial | Total degree | Nonzero coefficients | Smallest nonzero coefficient | Constant term |
|---|---:|---:|---:|---:|
| \(g_0\) | 9 | 140 | 1 | 504 |
| \(g_1\) | 9 | 140 | 20 | 20,541 |
| \(g_2\) | 9 | 140 | 40 | 71,658 |
| \(g_3\) | 9 | 140 | 6 | 17,388 |
| \(\operatorname{disc}_t G\) | 36 | 5,525 | 277,428 | 1,052,085,272,083,924,500 |

Thus increasing the base order \(u+2\) or either gap \(v,w\), holding the others fixed, cannot decrease the discriminant. It is strictly positive throughout the ordered region. The cubic therefore has three distinct real roots, all negative because its coefficients are positive. Each root \(t<0\) gives two distinct negative reciprocal zeros of \(H^*(x)=(1+x)^6G(x/(1+x)^2)\), since \(x+x^{-1}=t^{-1}-2<-2\).

At \((2,2,2)\), the exact dual Chow polynomial is
\[
504(1+x^6)+23565(x+x^5)+161382(x^2+x^4)+294030x^3.
\]
A separate Möbius computation agreed with the flag calculation there and at \((2,3,125),(4,9,25),(125,125,125)\). This supports Conjecture 7.3 but does not settle it outside this family.
