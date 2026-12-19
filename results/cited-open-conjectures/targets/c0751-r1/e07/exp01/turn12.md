REPORT:

**No counterexample.** Every set whose \((x,y)\) and \((z,y)\) shadows are respectively \(A_1\) and \(A_k\) has an odd plane direction for \(k=5,9,10,11\). The \(k=5\) control reproduced the known exclusion; \(k=9,10,11\) are new exclusions. Together with the supplied log, this closes the aligned two-shadow family through \(k=11\), without assuming consecutive or symmetric fibers.

| \(k\) | Unequal outer-column ratios passing the extreme-middle tests | Of these, monomial ratios | Raw nonmonomial factor tuples | Distinct outer pairs realizing both outer shadows | Pairs passing both pencils |
|---:|---:|---:|---:|---:|---:|
| 5 | 6 | 6 | 0 | 0 | 0 |
| 9 | 34 | 12 | 50 | 0 | 0 |
| 10 | 38 | 14 | 244 | 8 | 0 |
| 11 | 38 | 14 | 7,108 | 8 | 0 |

**Why the factor search is finite.** Every allowed middle cell is congruent to the apex modulo \(2\) in both coordinates. Thus, writing \(A=P_{-L}\) and \(B=P_R\), the two-layer line tests force \(AB\) to be a square. The extreme-column identities give, in the normalized outer grid,
\[
(A_0,B_0,\widetilde A_3,\widetilde B_3)
=T(u^3,ur^2,r^3,u^2r),
\]
where the tilde reverses all \(2k+2\) positions in a column and \(u,r\) are coprime. Hence both degrees are at most \(\lfloor(2k+1)/3\rfloor\). Unequal monomial ratios would translate the entire outer mask in \(z\), contradicting its prescribed endpoints. The equal-ratio case forces \(A=B\); the only possible middle asymmetry is at \(\pm(1,1)\), so the \(x-z\) levels are symmetric and include zero, giving odd \(m_S(1,0,-1)\). The final enumeration compared square classes **after** substituting \(t^3\), retaining odd monomial shifts.

**Exact rejection of the last masks.** At each of \(k=10,11\), four of the eight outer pairs passed only the pencil \(m_S(1,b,1)\), and four passed only \(m_S(1,b,-1)\). Independently, fixing each outer pair and allowing every middle-cell bit to vary gave inconsistent joint occupied-line equations over \(\mathbb F_2\). The coefficient/augmented ranks were \(710/711\) and \(709/710\) for four pairs each at \(k=10\), and \(779/780\) for all eight at \(k=11\).

One short certificate directly from the definition of \(m_S\): at \(k=10\), take the four column masks of \(A\) to be `(67f3,3f07e,618c3,3cf79e)` and of \(B\) to be `(618c3,3cf79e,67f30,3f07e0)`, in hexadecimal. Bit \(j\) of column \(i\) denotes \((-5+3i,-32+3j)\) in \(-L\) or \(R\), respectively. For normals \((1,b,-1)\) with \(b=-33,-60,0,-96\), the outer layers and apex occupy exactly **42, 43, 21, 43** levels. Their sum is 149. Every possible middle level \(x-z\) is absent from an even number of those four fixed level sets, so adding *any* middle mask preserves the odd sum. At least one of the four normals therefore has odd \(m_S\).

The matching-factor hypothesis worked as an exclusion tool. No candidate survived to require a cross-product-normal certificate. The evidence favors a positive answer in this family; it does not settle Question 1.1 in general.
