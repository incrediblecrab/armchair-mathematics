REPORT:
**H1 is ruled out.** For both block dimensions and all three restrictions, the rank-7 dual Chow polynomial has **six distinct negative zeros for every prime power \(q\ge2\)**. Deleting \(\mathrm{PG}(C)\) lowers the normalized cubic discriminant relative to the full triangle, but never makes it vanish. This supports Conjecture 7.3 for these six families, not for matroids in general.

Write \(G_q(t)=\sum_{j=0}^3 g_jt^j\), so \(H^*(x)=\sum_{j=0}^3g_jx^j(1+x)^{6-2j}\). The exact results at \(q=2\) are:

| Dimensions | Restriction | \(g_0\) | \(g_1\) | \(g_2\) | \(g_3=\beta(\{2,4,6\})\) |
|---|---|---:|---:|---:|---:|
| (1,2,5) | Full | 74,350,592 | 750,888,640 | 1,064,742,584 | 128,178,844 |
| (1,2,5) | Open | 68,157,440 | 698,437,120 | 996,612,176 | 120,348,796 |
| (1,2,5) | Delete \(\mathrm{PG}(C)\) | 56,363,580 | 609,178,330 | 941,415,430 | 123,993,810 |
| (2,2,4) | Full | 27,643,904 | 351,904,768 | 567,445,028 | 76,306,366 |
| (2,2,4) | Open | 17,825,792 | 241,000,192 | 400,496,480 | 55,241,320 |
| (2,2,4) | Delete \(\mathrm{PG}(C)\) | 23,315,040 | 309,232,050 | 521,830,785 | 73,419,615 |

**Uniform certificate.** I counted subspaces by projection-kernel type before filtering for flats and applied Propositions 4.6–4.7. An independent symbolic count descended through hyperplanes, dividing the multiplicity of each rank-\(k\) subspace in a rank-\(r\) representative by \([r-k]_q\). Both computations gave the same discriminant certificates.

Let \(P=q^{-e}G_q\), removing the largest common power of \(q\). In table order, \(e=(2,2,1,1,2,0)\). After substituting \(q=2+u\), the **minimum coefficients** of the four polynomials
\[
P(0),\qquad -8P(-1/2),\qquad 8P(-q/2),\qquad [t^3]P
\]
are respectively \((1,14,1,1)\) for every \((1,2,5)\) restriction and \((1,6,1,1)\) for every \((2,2,4)\) restriction. Thus each cubic has one root in each of
\[
(-\infty,-q/2),\qquad(-q/2,-1/2),\qquad(-1/2,0).
\]
Each gives two distinct negative reciprocal roots of \(H^*\). Directly, the minimum coefficient of \(\operatorname{disc}_t(P)\) in \(u\) is **68** for the first shape and **12** for the second.

**Effect of deletion.** For both shapes and all \(q\ge2\), the cubic flag entry is strictly ordered **full \(>\) delete-\(C\) \(>\) open**. The smallest value of \(\operatorname{disc}(G_q)/(g_1g_2)^2\) over the six families and integer \(q\ge2\) occurs for \((1,2,5)\), delete-\(C\), at \(q=3\). It is approximately \(0.2733\), from the exact cubic
\[
1{,}244{,}052{,}226{,}560
+7{,}083{,}192{,}238{,}287t
+6{,}157{,}573{,}186{,}842t^2
+474{,}652{,}307{,}520t^3.
\]

The only collisions at \(x=-1\) occur in the limit, and deletion does not change their leading splitting. For \((1,2,5)\), four roots approach \(-1\); their scaled displacements \(z=\sqrt q(x+1)\) tend to the four distinct real roots of \(2z^4-5z^2+1\). For \((2,2,4)\), only two approach \(-1\), with scaled displacements tending to \(-1\) and \(1\).
