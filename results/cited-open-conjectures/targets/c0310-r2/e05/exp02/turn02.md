REPORT:
No counterexample occurs in the specified triple-replacement family. All **23,550 ordinary coefficients** of the 155 minors were strictly positive. This rules out the hypothesis for these column choices; it supports but does not prove Conjecture 8.1.

| Rank \(r\) | Appended columns \(E\) | Interior triples tested | Degree range | Positive coefficients | Zero or negative |
|---:|---|---:|---:|---:|---:|
| 9 | \((10,13,18)\) | 35 | 95–107 | 3,570 | 0 |
| 12 | \((13,16,21)\) | 120 | 155–176 | 19,980 | 0 |

For each \(I=(0,\ldots,r-1)\) and sorted \(J=(I\setminus H)\cup E\), I used \(C_n(1,t)=\prod_{h=1}^n(h+(n+1-h)t)\) and exact interpolation of the signed replacement determinant. By homogeneity, each recovered coefficient \(c_k=[t^k]F(1,t)\) is exactly \([a^{D-k}b^k]F(a,b)\), where \(D=\sum I+\sum J\). Every coefficient list was symmetric and rose strictly through \(k=\lfloor D/2\rfloor\). Every constant term independently matched the sorted-column factorial determinant \(\prod_{j\in J}j!\prod_{u<v\in J}(v-u)\), checking the replacement signs.

As a reproducible interior value, \(r=9\), \(H=(1,2,3)\), \(J=(0,4,5,6,7,8,10,13,18)\) gives \(D=107\) and
\[
[a^{54}b^{53}]F=
43378132034990547703188849437128880420696453439649701438718280206601813692404700582466733052276402482558899060736.
\]
