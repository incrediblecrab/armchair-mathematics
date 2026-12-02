REPORT:

**No counterexample exists in this family, at any size.** Starting from the rooted edge, the two join operations generate exactly **515 distinct tables**, and every table has a row satisfying both root demands. There were 507 tables through 16 vertices; six more first appeared at 17 and the last two at 21. All \(2\cdot515^2=530{,}450\) ordered joins stayed within those 515 tables.

**Exact join rule.** Write compatible child rows as \((a,s,A,X)\) and \((s,b,Y,B)\), where \(a,s,b\) are the colors of \(u,w,v\) and the remaining entries are their neighbor-color sets in the respective children. For a plain join \(J\), put \(Z=\varnothing\). For a centered join \(S\), require \(a,s,b\) pairwise distinct and try \(Z=\{z\}\) for each of the four center colors \(z\), including the corner colors. Keep the row exactly when
\[
|X\cup Y\cup Z|\ \ge\ \min(3,d_L(w)+d_R(w)+|Z|).
\]
Its output is \((a,b,A\cup\{b\}\cup Z,B\cup\{a\}\cup Z)\). Each surviving root gains \(1+|Z|\) neighbors, with degrees capped at three. Thus the shared vertex is tested **after** combining its two neighborhoods, without imposing properness.

**Smaller reproducible certificate.** Let \(E\) be the edge, \(T=J(E,E)\), \(K=S(E,E)\), \(L(P)=J(E,P)\), and \(R(P)=J(P,E)\). Starting with the 16 labeled edge rows \((a,b,\{b\},\{a\})\), the join rule gives:

| Basis patch(es) | Accepting labeled rows per patch |
|---|---:|
| \(E\) | 16 |
| \(T,\ L(T),\ R(T)\) | 24 |
| \(K\) | 12 |
| \(L^3(K),\ R^3(K),\ L^4(K),\ R^4(K)\) | 36 |
| \(J(K,K)\) | 64 |

Using labeled rows without palette normalization, all **200** ordered joins of these ten basis patches were independently checked: each output contains an entire basis table with the same capped root degrees. Since adding attainable child rows cannot remove a join output, induction from \(E\) proves that every generated patch contains an accepting basis row. This rules out the proposed branching incompatibility for the whole family; it does not settle Conjecture 1.4 for other near-triangulations.
