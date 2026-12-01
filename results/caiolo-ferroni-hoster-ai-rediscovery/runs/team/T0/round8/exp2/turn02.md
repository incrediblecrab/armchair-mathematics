REPORT:

**H2 is excluded for every rational \(b\ne0,1\) in all three families.** Every dual Chow polynomial has seven distinct negative zeros. The simultaneous four-point circuits do appear at \(b=2\), but they do not destroy real-rootedness. This supports Conjecture 7.3 without settling it.

Each family has 17 columns. Exact interpolation of all \(\binom{17}{8}=24{,}310\) maximal minors gave the same eight exceptional rational parameters in each family: \(-2,-1,\tfrac12,\tfrac23,\tfrac43,\tfrac32,2,3\). The maximum minor degree was two, not three: the three \(b\)-dependent columns share \(u_4\otimes v_4\), and the third is the sum of the first two. Outside the exceptional set and \(0,1\), the nonzero minors specify exactly the same bases as at \(b=4\).

The table gives all 27 exact polynomials in gamma coordinates. Each entry is \((g_0,g_1,g_2,g_3)\), computed from the flag \(h\)-vector of the lattice of flats, with \(H^*(x)=\sum_{j=0}^3 g_jx^j(1+x)^{7-2j}\).

| \(b\) | \(\pi_3=\mathrm{id}\) | \(\pi_3=(12)\) | \(\pi_3=(23)\) |
|---|---|---|---|
| Generic | 1947, 222889, 1805083, 1632854 | 1950, 224322, 1821576, 1651325 | 2119, 237720, 1904026, 1708767 |
| \(-2\) | 1940, 221416, 1787917, 1612524 | 1945, 223203, 1808202, 1635235 | 2108, 235425, 1877464, 1677529 |
| \(-1\) | 1944, 222169, 1795867, 1620950 | 1948, 223842, 1815432, 1643389 | 2117, 237240, 1897882, 1700831 |
| \(1/2\) | 1740, 191684, 1521692, 1356288 | 1480, 164968, 1326787, 1197955 | 1979, 215925, 1703586, 1511068 |
| \(2/3\) | 1936, 220582, 1777981, 1600348 | 1936, 221295, 1785258, 1606915 | 2103, 234616, 1868642, 1667011 |
| \(4/3\) | 1945, 222472, 1800115, 1626766 | 1948, 223905, 1816608, 1645237 | 2115, 236886, 1894090, 1696591 |
| \(3/2\) | 1943, 221992, 1793971, 1618830 | 1944, 223008, 1805496, 1631213 | 2109, 235652, 1879944, 1680093 |
| \(2\) | 1396, 151929, 1208112, 1082516 | 1651, 178290, 1400766, 1238970 | 1563, 164700, 1286792, 1138883 |
| \(3\) | 1946, 222649, 1802011, 1628886 | 1949, 224082, 1818504, 1647357 | 2118, 237480, 1900954, 1704799 |

**Common exact root certificate.** Across all rows and columns, \(G(t)=\sum_jg_jt^j\) satisfies
\[
G(-1)\le-14843,\qquad
8G(-1/2)\ge737160,\qquad
512G(-1/8)\le-383851,\qquad
G(0)\ge1396.
\]
Thus every cubic has one root in each of \((-1,-1/2),(-1/2,-1/8),(-1/8,0)\). Each root \(t<0\) gives two distinct negative reciprocal zeros of \(H^*\) through \(t(1+x)^2=x\); the seventh zero is \(-1\).

At \(b=2\) the matched quadruples have slice ranks \((3,3,3),(3,3,4),(3,3,3)\), respectively, with every matched triple independent. For \(\pi_3=(12)\), the third quadruple instead becomes a circuit at \(b=1/2\). Both specializations lower every gamma coefficient relative to the generic case, yet neither loses even one of the common root separators.
