REPORT:

**No counterexample in the six prescribed \(A_4\) monomials.** I tested every \(p_{16}\)-row in the seed \((p_{16},p_{15},p_{25},p_{24})\), exhausting all source totals rather than just the proposed grid. All **4,020,864** triples with \(LR>0\) satisfied \(M^2>LR\). The enumeration did not require \(M>0\), so it also checked for zero midpoints.

| Powers \((a,b,c,d)\) of \((p_{03},p_{04},p_{13},p_{46})\) | Triples with \(LR>0\) | Min \(M^2/(LR)\) | Min \(M^2-LR\) |
|---|---:|---:|---:|
| \((4,8,5,7)\) | 19,321 | \(11/6\) | 1,015 |
| \((4,8,7,5)\) | 20,135 | \(7/4\) | 1,015 |
| \((8,16,9,15)\) | 316,862 | \(105/76\) | 14,445 |
| \((8,16,15,9)\) | 335,186 | \(117/88\) | 14,445 |
| \((12,24,13,23)\) | 1,614,255 | \(217/174\) | 69,667 |
| \((12,24,23,13)\) | 1,715,105 | \(247/204\) | 69,667 |

For reproducibility, let \((X,Y)\) be the source totals at \(16,25\) and \((Z,W)\) the moving heights at \(15,24\). I expanded the four-factor bit enumerator with integer coefficients. By Ptolemy, its bit monomial \(x^Xy^Yz^Zw^W\), including the Laurent prefactor, has exponent in seed order
\[
(Z-a-b,\ a+b+c-X-Y,\ Z+W-a-b-c-d,\ b+d-Y).
\]
Thus \((Z-1,W+1),(Z,W),(Z+1,W-1)\) give consecutive Laurent coefficients with only the \(p_{16}\) exponent changing.

The **least raw minor** in each table row occurs at \((X,Y)=(m,m+2)\), \((Z,W)=(m+1,m+1)\), with Laurent center \((1-2m,m+c-2,2-4m,m+d-2)\) and triple \(\bigl(\binom c2,cd,\binom d2\bigr)\). For example, the first row gives \((10,35,21)\) centered at \((-7,7,-14,9)\), so \(35^2-10\cdot21=1015\).

The **least ratio** was \(247/204\), at powers \((12,24,23,13)\), sources \((36,72)\), moving heights \((24,17)\), and Laurent center \((-12,-49,-31,-35)\). Its exact triple was
\[
(264736928487150098733600,\quad
 286798339194412606961400,\quad
 256609040331842858860200).
\]
The ratios decreased as \(m\) grew, but **all six minima were attained with every source selected**, where the moving-height polynomial is simply \((1+z)^{a+b+d}(1+w)^{a+c}\). No mixture produced a smaller ratio. That makes the proposed mixing mechanism unpromising on these data; it does not exclude other powers or settle \(A_4\) or \(A_6\).
