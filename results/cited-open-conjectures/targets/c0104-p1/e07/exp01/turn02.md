REPORT:
**The five-layer hypothesis is confirmed.** All 443,286 gap-Newton coefficients tested at the origin were nonnegative: 443,068 were positive and 218 were zero. No translation or subdivision was needed. This certifies every nonnegative integer gap vector, not just the interpolation points.

| \((r,d)\) | Splits tested up to symmetry | Positive Newton coefficients | Zero | \(\min_g F_0(g)\) | \(\min_g F_{\lfloor d/2\rfloor}(g)\) |
|---|---:|---:|---:|---:|---:|
| \((3,11)\) | 6 | 5,652 | 162 | 0 | 0 |
| \((4,13)\) | 7 | 21,364 | 56 | 0 | 0 |
| \((5,16)\) | 9 | 55,692 | 0 | 12 | \(167519917/72\) |
| \((6,20)\) | 11 | 88,088 | 0 | 6,072 | \(2354541669859/240\) |
| \((7,26)\) | 14 | 272,272 | 0 | 168,542 | \(5193732561128441/360\) |

The certificate uses \(F_p(g)=[z^dt^p]\det[P_{i+j}(1;z,zt)]_{i\in I_0,j\in J(g)}/\Delta(J(g))\), computed from (8.1) by exact integer extraction and interpolation. With \(m=2(d-\binom r2)\), every entry \(A_{\alpha,p}=\Delta_g^\alpha F_p(0)\) through \(|\alpha|=m\) was nonnegative. Thus
\[
F_p(g)=\sum_{|\alpha|\le m}A_{\alpha,p}\prod_i\binom{g_i}{\alpha_i}\ \ge\ F_p(0)
\]
for every integer \(g\ge0\), so the reported minima are attained at \(J=I_0\).

Symmetry in \(a,b\) extends the 47 tested splits to all 91 splits. The Schur-product reduction extends nonnegativity from \(I_0\) to arbitrary row lists at these same \((r,d)\). **No counterexample can occur in these five layers.** This supports, but does not prove, the full joint-positivity conjecture.
