REPORT:

**No counterexample occurs in the 17 matched pairs, at any bridge length \(d\ge1\).** Let \(G_n=\min_k g(C(k,n-2k))\). The smallest ratio \(g(T_d)/G_n\) was between **3.904369 and 3.904370**, at order 15. Restricted to \(n\ge21\), the smallest ratio was between **10.781490 and 10.781491**. The hypothesis is ruled out for these pairs, not for unequal-order heads in general.

**Closest case in the unresolved order range.** Join roots \(a,b\) by an eight-edge path. At \(a\), attach two leaves and a vertex bearing two leaves. At \(b\), attach one leaf and two disjoint three-edge pendant paths. The resulting tree has order 21. Rational isolation of the two largest adjacency roots gave
\[
\begin{aligned}
2^{72}g(T)&\in[69922271967107629490,\;69922271967107629491],\\
2^{72}G_{21}&\in[6485399383107278372,\;6485399383107278373].
\end{aligned}
\]
The unique winning comet parameter at this order was \(k=5\), giving \(C(5,11)\). The closest case without the order restriction was pair 1 below at \(d=4\), against \(C(3,9)\).

**Enumeration and finite comparisons.** The 715 rooted heads of orders 5–10 with root degree at least two gave 695 distinct half-line Perron energies and 17 unequal-order matching pairs. No joined trees were duplicates. Each bridge is a maximal path with degree-two interior and branching endpoints. If a distinct such path gives another presentation, the original path lies in one head of that presentation, so both bridge lengths are at most nine. Exact unrooted tree encodings found no duplicates through that length.

Each head code below lists its numbers of children in preorder; `0` denotes a leaf. \(D_1,D_{11}\) are certified cutoffs: the ratio exceeds \(1\), respectively \(11\), **for every** \(d\) at or above the indicated value.

| Pair | Head A | Head B | \(D_1\) | \(D_{11}\) |
|---:|:---|:---|---:|---:|
| 1 | `20200` | `2110110` | 14 | 18 |
| 2 | `300200` | `30110110` | 16 | 22 |
| 3 | `203000` | `2210101200` | 11 | 16 |
| 4 | `4000200` | `400110110` | 17 | 26 |
| 5 | `3010200` | `310110110` | 12 | 19 |
| 6 | `2020200` | `202110110` | 10 | 15 |
| 7 | `2020110` | `2120011110` | 7 | 12 |
| 8 | `2021010` | `212001200` | 9 | 14 |
| 9 | `50000200` | `5000110110` | 17 | 33 |
| 10 | `40010200` | `4010110110` | 11 | 21 |
| 11 | `30020200` | `3002110110` | 8 | 15 |
| 12 | `30021010` | `3012001200` | 8 | 14 |
| 13 | `30200200` | `3200110110` | 8 | 16 |
| 14 | `30200110` | `3110110110` | 8 | 14 |
| 15 | `20300200` | `2030110110` | 8 | 15 |
| 16 | `20120200` | `2012110110` | 6 | 10 |
| 17 | `21020200` | `2102110110` | 6 | 12 |

For \(1\le d<D_1\), all **159** trees, of orders 12–33, strictly lost by rational root isolation against the minimum over **every** admissible comet. Their characteristic polynomials were all distinct. For the **116** additional cases \(D_1\le d<D_{11}\), rational gap isolation and the paper’s comet upper bound certified ratios greater than \(40357/1000\). Thus neither reported closest case can be displaced by an unchecked intermediate length.

**Infinite-tail certificate.** Put \(y=z^2\), \(x=z+z^{-1}\), and for a head of order \(h\) set \(B=z^hP(x)\), \(E=z^{h-1}D(x)\), \(F=B-yE\), \(q=E-B\). Exact factorization and rational isolation identified the common \(y_0=z_0^2\) as the smallest root in \((0,1)\) of both \(F\)'s and verified that it is simple. The joined characteristic polynomial satisfies
\[
(1-y)z^nP_{T_d}(x)=F_A F_B-y^d q_Aq_B.
\]

For each pair, let \(l=2^{-20}\lfloor2^{20}y_0\rfloor\) and \(I=[l,l+2^{-20}+1/64]\). On \(I\), rational midpoint Taylor bounds gave \(|F_i'|\le M_i\), \(q_i\ge Q_i>0\), with
\[
\frac{Q_AQ_B}{M_AM_B}>\frac{3439}{1000}\cdot\frac1{16^2}
\]
for every pair. For \(d\ge5\), the interval \([y_0,y_0+z_0^d/16]\) lies in \(I\). The bridge determinant is strictly negative throughout it: the product \(|F_AF_B|\) is at most \(M_AM_B y_0^d/16^2\), strictly below \(y^d q_Aq_B\).

At \(x(y_0)\), both root-deleted heads and the bridge interior have smaller spectral radius, as checked for the heads by isolating the zeros of \(E\). Two-vertex interlacing and the negative determinant therefore place exactly one eigenvalue above \(x(y_0)\). No eigenvalue is crossed on the indicated interval, and \(-dx/dy>1/2\) there. This gives the uniform bound
\[
g(T_d)>\frac{z_0^d}{32}\qquad(d\ge5).
\]
Finally, \(6l>1\) for all 17 pairs. With \(H=|A|+|B|\), comparison to the fixed \(k=7\) comet gives
\[
\left(\frac{g(T_d)}{G_n}\right)^2>
\frac{6^{H-17}(6l)^d}{32^2}.
\]
The right side exceeds \(1\) at each listed \(D_1\), exceeds \(121\) at each \(D_{11}\), and increases thereafter. Thus the tail exclusions do not rely on extrapolating numerical gaps.
