REPORT:
**No counterexample exists at \((k,\nu)=(5,20)\).** Lemma 3.2 leaves only \(\delta(G)\ge12\) to exclude, equivalently \(\Delta(H)\le7\) for \(H=\overline G\). Both non-induced root searches finished exhaustively.

| Cut crossed by \(uv\) in \(H+uv\) | Minimum nonedge codegree \(c=0\) | \(c=1\) | \(c=2\) |
|---|---|---|---|
| \(K_{3,7}\) | UNSAT | UNSAT | UNSAT |
| \(K_{5,5}\) | UNSAT | UNSAT | UNSAT |

The roots cover every case: at a degree-\(d\) vertex of \(H\), counting two-edge walks gives \(c(19-d)\le6d\), so \(c\le3\). For each \(c\), the exact Tutte-partition audit tested 17 size patterns for a deletion witness at a minimum-codegree pair. None survived for \(c=3\); for \(c=0,1,2\), only the empty-barrier splits \(3+7\) and \(5+5\) survived.

The two initially open \(K_{3,7}\) cases closed because the seven-side has at most 29 edges to the ten outsiders. Some outsider therefore has at most two neighbors on that side. An independent enumeration of 9,888 placements for its deletion-witness partition left six possible secondary-root types, all covered by the eight secondary-root searches that returned UNSAT.

Thus every minimally 5-extendable graph on 20 vertices has \(\delta(G)\in\{6,10,11\}\). This settles the tested parameter pair, not the general conjecture.
