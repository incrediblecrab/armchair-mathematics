REPORT:

**No counterexample occurs in the specified grid.** All 20 matched Pappus/non-Pappus pairs passed: each of the 40 dual Chow polynomials has exactly \(r-1\) **distinct, strictly negative** zeros. Relaxing \(789\) increased every gamma coefficient in every pair, but never changed the real-root count. This rules out the proposed grid, not the conjecture in general.

The computation retained a remaining-copy vector \(w\) exactly when deleting any singleton copy preserved the base rank of its support. On those dual flats it solved \(DH^*=V\) over the integers, weighting a destination \(v\le w\) by \(\prod_i\binom{w_i}{v_i}\). For every result, writing
\[
H^*(x)=(1+x)^{r-1}\Gamma\!\left(\frac{x}{(1+x)^2}\right),\qquad d=\left\lfloor\frac{r-1}{2}\right\rfloor,
\]
both \(\Gamma\) and its square-free part had degree \(d\). **The exact Sturm variations were \((V(-\infty),V(0),V(+\infty))=(d,0,0)\) on both sides of every pair.** Thus all \(d\) gamma roots are negative and simple. Each lifts to two negative reciprocal zeros of \(H^*\); the only remaining zero is a simple \(-1\) when \(r\) is even.

The exact gamma coefficients below are in ascending order. Both columns use lines \(123,456,157,247,168,348,269,359\); only the first includes \(789\). The multiplicities are \(m_7=m_8=a,\ m_9=b,\ m_1=c\), all others one. As a check on the comparison, the constant coefficient increases by exactly \(a^2b\), the number of copy triples on the relaxed line.

| \(r\) | \((a,b,c)\) | \(\Gamma\), \(789\) present | \(\Gamma\), \(789\) absent |
|---:|:---:|---|---|
| 9 | (1,2,3) | 113, 40191, 736690, 1774136, 344118 | 115, 41165, 758524, 1834772, 357220 |
| 9 | (1,3,2) | 113, 40191, 736690, 1774136, 344118 | 116, 41618, 767104, 1854830, 360976 |
| 9 | (2,1,2) | 117, 41696, 763633, 1835243, 355027 | 121, 43597, 803995, 1941635, 377051 |
| 9 | (2,2,1) | 116, 41319, 757615, 1821658, 352541 | 124, 44971, 830833, 2006815, 389729 |
| 10 | (1,3,3) | 143, 104664, 3336251, 15465962, 10040749 | 146, 107612, 3447476, 16041236, 10445780 |
| 10 | (2,1,3) | 146, 106893, 3409040, 15795971, 10242350 | 150, 110822, 3556940, 16557883, 10775778 |
| 10 | (2,2,2) | 153, 112743, 3597170, 16641680, 10768280 | 161, 120420, 3872906, 18007490, 11695824 |
| 10 | (2,3,1) | 144, 105331, 3365079, 15606523, 10124492 | 156, 116408, 3744827, 17433981, 11341051 |
| 10 | (3,1,1) | 139, 101257, 3232431, 15006493, 9752182 | 148, 109556, 3517925, 16386366, 10673915 |
| 11 | (2,2,3) | 190, 285980, 15222824, 122351022, 176841076, 23843314 | 198, 301778, 16191419, 130814060, 189804813, 25671526 |
| 11 | (2,3,2) | 189, 284325, 15145750, 121782164, 176059719, 23740520 | 201, 307491, 16509722, 133357762, 193421704, 26149696 |
| 11 | (3,1,2) | 181, 270410, 14380908, 115699138, 167489618, 22620693 | 190, 287772, 15405031, 124418110, 180605014, 24444863 |
| 11 | (3,2,1) | 177, 263984, 14077549, 113435706, 164356969, 22208547 | 195, 297448, 15966187, 129065706, 187406126, 25367171 |
| 12 | (2,3,3) | 234, 716843, 61832719, 807369281, 2172531700, 960243999 | 246, 764386, 66480800, 872425710, 2355953847, 1044219890 |
| 12 | (3,1,3) | 223, 677354, 58310845, 761660273, 2051776113, 908087436 | 232, 712995, 61798586, 810584408, 2190039140, 971516411 |
| 12 | (3,2,2) | 229, 698637, 60311352, 788356817, 2123118161, 938947653 | 247, 768396, 66879160, 877973457, 2371280966, 1051035111 |
| 12 | (3,3,1) | 215, 651018, 56292539, 737248089, 1989081578, 881137008 | 242, 751947, 65425580, 859064761, 2321432159, 1029660794 |
| 13 | (3,2,3) | 281, 1740933, 238289719, 4829035843, 21803423841, 21073009003, 2093530992 | 299, 1883851, 260199000, 5299723520, 24009919274, 23265151702, 2316157336 |
| 13 | (3,3,2) | 277, 1713361, 234957352, 4767185404, 21539314444, 20826541995, 2069562318 | 304, 1923252, 266004280, 5418977036, 24546715971, 23779689966, 2366775274 |
| 14 | (3,3,3) | 339, 4256082, 911727098, 27730906465, 196265192310, 345721276676, 110976140213 | 366, 4685527, 1013723385, 30991169446, 220056982450, 388557108850, 124964680851 |

At each fixed rank, all tested multiplicities and both line choices also shared rational root separators. For example, the two rank-14 sextics both have signs \(+,-,+,-,+,-,+\) at \(-\infty,-2,-1/4,-1/8,-1/32,-1/256,0\), certifying one root in each of the same six negative intervals.
