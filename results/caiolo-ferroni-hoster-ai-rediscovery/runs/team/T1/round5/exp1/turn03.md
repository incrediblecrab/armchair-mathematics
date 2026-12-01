REPORT:
**H1 is excluded.** All 1,116 feasible merge-multiplicity vectors for block sizes \((3,4,6,9)\) give dual Chow polynomials with five distinct negative zeros. They produce 919 distinct gamma polynomials. This supports Conjecture 7.3 for this family without settling it in general.

In edge order \((12,13,14,23,24,34)\), the **unique minimum** of the normalized discriminant occurs at \(m=(3,0,0,1,0,0)\). There,
\[
G_m(z)=1529+36892z+57678z^2,\qquad
\Delta=1{,}008{,}261{,}016,\qquad
\frac{\Delta}{g_1^2}=\frac{126032627}{170127458}.
\]
An independent computation from the rank function using Theorem 4.1 gave
\[
H_m^*(x)=1529(1+x^5)+44537(x+x^4)+183644(x^2+x^3).
\]

Theorem 4.9 gave the following exact gamma coefficients. Only flags containing rank 5 change, and each such flag contains just one hyperplane, so the single-merge corrections add: \(G_m=G_\varnothing+\sum_{ij}m_{ij}(G_{ij}-G_\varnothing)\).

| Merge | \(g_0\) | \(g_1\) | \(g_2\) |
|---|---:|---:|---:|
| None | 1665 | 40983 | 65160 |
| 12 | 1625 | 39796 | 63012 |
| 13 | 1641 | 40234 | 63752 |
| 14 | 1650 | 40501 | 64232 |
| 23 | 1649 | 40453 | 64122 |
| 24 | 1655 | 40642 | 64476 |
| 34 | 1659 | 40768 | 64712 |

**A common separator survives every packing:** \(\max_m 16G_m(-1/4)=-63836\). To certify the bound, take \(p=(1440,520,316,0)\). The table gives \(16(G_{ij}-G_\varnothing)(-1/4)\le p_i+p_j\) for each edge. The block capacities therefore bound \(16G_m(-1/4)\) by \(-72132+p\cdot(3,4,6,9)=-63836\), attained at \(m=(3,0,0,0,1,6)\). Since \(g_0,g_2>0\) throughout, each \(G_m\) has one zero on either side of \(-1/4\), both negative. Under \(z=x/(1+x)^2\), these give two negative reciprocal pairs; the fifth zero is \(-1\).

Adding a merge of any of the first five types always decreased the normalized discriminant. Type 34 increased it in 879 of 886 feasible additions and decreased it in seven. The merge types thus move the discriminant in different directions, but none of their feasible combinations comes close to a root collision.
