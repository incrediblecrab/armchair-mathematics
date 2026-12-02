REPORT:

**No counterexample among the 32 matroids tested.** For all 16 triples \(1\le a\le b\le c\le4\) with \(a+b+c\ge6\), both the expanded non-Pappus dual and its Pappus control have exactly \(r-1\) distinct, strictly negative dual Chow zeros. This rules out the proposed counterexample mechanism in the scanned range, not for arbitrary expansions or matroids.

I computed \(H^*\) by solving \(AH^*=B\) on dual flats. For a complement occupancy vector \(v\), the dual corank is \(|v|-r_N(v)\); I kept \(v\) exactly when deleting any single copy preserved \(r_N(v)\). An extension to complement occupancy \(u\le v\) was counted with multiplicity \(\prod_i\binom{v_i}{u_i}\). In every case \(H^*(0)\) also agreed with an independent signed count of independent primal subsets.

**Exact root certificate.** Write \(H^*(x)=(1+x)^{r-1}G(x/(1+x)^2)\). At each rank, every computed \(G\) has degree \(n=\lfloor(r-1)/2\rfloor\), and its square-free Sturm variations at \((-\infty,0)\) are \((n,0)\). The following rational points also separate the roots: every \(G\) in a row has alternating signs at \(-\infty\), the listed points in order, and \(0\).

| Rank | Polynomials | \(n\) | Common separators |
|---:|---:|---:|---|
| 9 | 6 | 4 | \(-4,-1/3,-1/17\) |
| 10 | 6 | 4 | \(-1,-1/5,-1/28\) |
| 11 | 6 | 5 | \(-6,-1/2,-1/8,-1/46\) |
| 12 | 6 | 5 | \(-1,-1/3,-1/12,-1/74\) |
| 13 | 4 | 6 | \(-8,-1/2,-1/5,-1/18,-1/118\) |
| 14 | 2 | 6 | \(-2,-1/3,-1/7,-1/26,-1/185\) |
| 15 | 2 | 7 | \(-11,-1,-1/4,-1/10,-1/37,-1/288\) |

**Rank-twelve comparison.** The closest gamma roots were always the two nearest zero. Balancing the expansion narrowed their gap slightly, and relaxing line \(789\) narrowed it further, but no pair disappeared. Each table entry gives the gap in units of \(10^{-8}\), with absolute error at most one unit from rational root isolation.

| \((a,b,c)\) | Non-Pappus gap | Pappus gap |
|---|---:|---:|
| \((1,4,4)\) | 1,326,123 | 1,332,627 |
| \((2,3,4)\) | 1,321,565 | 1,329,325 |
| \((3,3,3)\) | 1,320,812 | 1,328,796 |

For the closest of these six cases, the non-Pappus dual at \((3,3,3)\), the exact gamma polynomial is
\[
G(t)=242+751947t+65425580t^2+859064761t^3
       +2321432159t^4+1029660794t^5.
\]
Its five negative roots lift to five negative reciprocal pairs of \(H^*\) zeros; the eleventh zero is \(-1\).
