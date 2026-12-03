REPORT:
No counterexample. The joint edge, bag-size, and Gram search produced **1,603 distinct weighted templates**, all certified to satisfy (3) using their actual clique number. The unrestricted search found 24 equality cases, all balanced complete multipartite graphs. A further 1,356 objects passed the screen excluding templates that partition into a triangle-free block and \(\omega-2\) independent sets; every one satisfied (3) strictly.

Let \(R=s^+/[n^2(1-1/\omega)^2]\), so a violation requires \(R>1\). For the strongest screened example at each budget, isolating the positive roots of \(A_{\rm type}\operatorname{diag}(w)\), with multiplicity, gave these exact rational enclosures. The independent-bag blow-up adds only zero eigenvalues.

| \(\omega\) | Types | \(n\) | Exact enclosure for \(10^{12}R\) | Mass in an induced complete \(\omega\)-partite subgraph |
|---:|---:|---:|---:|---:|
| 3 | 20 | 960 | \([997792247070,997792247071]\) | 957 |
| 4 | 20 | 960 | \([998099856355,998099856356]\) | 957 |

The \(\omega=4\) near-miss is reproducible: its edge mask is `0x2f5babdeeeedddbebffeffe7ff1a76057ffbb7fddbf776fc`, with bit 0 indexing the first lexicographic unordered pair of types \(0,\ldots,19\). Its independent-bag sizes are `[20,42,73,1,1,36,143,59,1,42,66,58,37,46,47,92,26,50,69,51]`. Only types \(3,4,8\) lie outside the complete four-partite subgraph. An exact PSD upper certificate still rules out a violation when those three bags independently range from 1 to 82 vertices and their mutual edges are changed arbitrarily subject to the clique budget, with everything else fixed.

The search approached equality by concentrating mass on complete multipartite subgraphs, even though none was forced. That makes these near-misses unpromising as counterexamples. The evidence favors (3), but the alternating search was not exhaustive and does not prove it in general.
