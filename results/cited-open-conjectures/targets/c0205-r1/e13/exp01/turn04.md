REPORT:

**The mixed-witness hypothesis is excluded.** At \((k,n)=(3,15)\), no minimally strongly 3-connected digraph with the specified degree profile and four interface arcs admits a heavy-arc separator \((L,S,R)\) with both \(L\cap X\ne\varnothing\) and \(R\cap Y\ne\varnothing\).

| \(a=|S\cap X|\) | Result | Independently verified RUP additions |
|---:|---|---:|
| 0 | UNSAT | 78 |
| 1 | UNSAT | 58,106 |
| 2 | UNSAT | 58 |

For \(a=0,2\), the planted cut already contradicts the degrees and the necessary three-vertex boundary conditions on subsets of \(X\) and \(Y\). For \(a=1\), the cut **is** realizable: four sampled graphs passed all 121 vertex-deletion checks. The best sampled graph had only **2 of 12** heavy arcs critical. The exhaustive refutation required a separator for every present heavy arc **in the same graph**; it used neither a heavy-forest constraint nor fragment disjointness. Its checked proof SHA-256 is `59b56965bc859076e7b54b5e2286b32e470364d8f2456ed0c3fabfcf360eb14f`.

Thus any counterexample with this exact interface and profile would need **exclusively nonmixed heavy-arc witnesses**. That case, the rest of the \(h=12\) layer, and the general \(k=3\) question are not excluded.
