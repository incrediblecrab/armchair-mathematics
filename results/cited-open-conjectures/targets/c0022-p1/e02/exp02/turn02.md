REPORT:

**No counterexample among all 14,329 nonempty inverse-closed Weyl-relation unions tested.** Only four graphs were both distance-regular and of diameter at least five: the ordinary flag graph \(U=\{s,t\}\) for each of the four hexagons. In every case the maximum in (2) was attained uniquely at \(i=d=6\).

| Flag geometry | \(q\) | Unions per \(q\) | Connected unions with \(d\ge5\) per \(q\) | Distance-regular survivors per \(q\), by diameter |
|---|---|---:|---:|---|
| Split Cayley hexagon \(H(q)\) | \(3,5,7,11\) | 511 | 3 | \(d=1:1,\ d=2:2,\ d=6:1\) |
| Ree–Tits octagon of order \((q,q^2)\) | \(2,8,32\) | 4,095 | 5 | \(d=1:1,\ d=2:2\) |

I computed distance shells by BFS on the support of the unnormalized Hecke product. For each connected union \(U\) and shell \(C\), I checked that the coefficient of \(T_w\) in \(T_C T_U\) was constant as \(w\) ranged over each shell. These integer coefficients are the required neighbor counts.

**Exact score certificate.** The four diameter-six survivors have intersection array
\[
\{2q,q,q,q,q,q;\ 1,1,1,1,1,2\}.
\]
The second-largest root of the shell matrix is \(\theta_1=q-1+r\), where \(r=\sqrt{3q}\). Put \(C=q^2(q+1-r)\). Recurrence (7) gives the eligible scores
\[
(R_4,R_5,R_6)=
\left(
\frac{16C}{2q^3+q-(q-1)r},\
\frac{25C}{2q^3-q+1+r},\
\frac{36C}{2q^3+2}
\right).
\]
Exact algebraic sign comparisons gave \(R_4<R_5<R_6\) for every tested \(q\). For example, at \(q=3\) the scores are \(48/17,\ 45/11,\ 81/14\). Thus the sole eligible interior index, \(i=4\), loses to **both** endpoints. This rules out the proposed flag-union search at the stated parameters; it does not prove the conjecture in general.
