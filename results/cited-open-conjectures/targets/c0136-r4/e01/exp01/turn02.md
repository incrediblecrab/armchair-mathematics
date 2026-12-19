REPORT:

**No counterexample among the 11 prescribed tuples.** In each of the three \((p,m)\) cases, the largest denominator exponent observed was \(m-1\), one below the Liu–Xu prediction and two below the \(m+1\) needed for an excess. Every residue \(p^{m+1}I\bmod p\) was zero.

I used memoized DVV on the integer normalization \(24^g g!\prod_i(2a_i+1)!!\,I\), counting equal marks with their labeled multiplicities. Each row starts with \(m\) copies of \(d=3(p-1)/2+1\) and replaces \(j\) disjoint pairs by \((d-p,d+p)\).

| \((p,m,g)\) | \(j\) | \(\nu_p(\operatorname{denom} I)\) | Reduced integral \(I\) |
|---|---:|---:|---|
| \((5,5,11)\) | 0 | 4 | `1662075008292983/1479412222525440000` |
| \((5,5,11)\) | 1 | 4 | `148178458379613787/3808007060780482560000` |
| \((5,5,11)\) | 2 | 4 | `61588057127623051/45696084729365790720000` |
| \((5,6,13)\) | 0 | 4 | `2879550732759998084569/23859960324890296320000` |
| \((5,6,13)\) | 1 | 3 | `2445182988793990819909/584909884535882121216000` |
| \((5,6,13)\) | 2 | 4 | `715366633710350750890679/4940112327922276903157760000` |
| \((5,6,13)\) | 3 | 5 | `27725796997394428126459/5527398408864086045491200000` |
| \((7,7,22)\) | 0 | 6 | `1831602526848647224860660927372200110224968161/3226255020320710411772610207270763464386150400` |
| \((7,7,22)\) | 1 | 6 | `324271390798780588477781342315778292805108773/70315814545451380769403042978978178069954560000` |
| \((7,7,22)\) | 2 | 6 | `451585477276088024943100996303755224036101880629/12054835067495960947751427837480666574192902144000000` |
| \((7,7,22)\) | 3 | 6 | `2243341911725749472280275522969496186947789/7372142379694047898330575446229051148075008000000` |

Pair replacement changed the valuation only in genus 13. The proposed excess is ruled out for these tuples. Their smaller exponents do **not** show a deficit in \(D_g\): it is the lcm over all eligible tuples, not just this family.
