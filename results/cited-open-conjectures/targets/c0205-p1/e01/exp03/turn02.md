REPORT:

**No counterexample exists in the specified four-class family for \(m=3\) or \(4\).** Every strongly 3-connected survivor remained strongly 3-connected after deleting any single heavy arc. Thus none was minimal.

| \(m\) | Degree-valid parameter choices | Strongly 3-connected | Exactly 0 / 1 / 2 / 3 critical heavy representatives |
|---:|---:|---:|---:|
| 3 | 18,252 | 18,252 | 18,252 / 0 / 0 / 0 |
| 4 | 1,127,844 | 968,256 | 968,256 / 0 / 0 / 0 |

The exact test used all vertex-deletion sets \(S\) of size at most two, up to translation: 27 orbits for \(m=3\) and 37 for \(m=4\). For each \(S\), it enumerated partitions of \(V\setminus S\) into nonempty \(X,Y\). No arc from \(X\) to \(Y\) certifies failure of strong connectivity; exactly one crossing arc \(e\) certifies failure after deleting **that individual arc**, not its orbit. No heavy arc had such a witness in any survivor.

The construction therefore fails at minimality, not at avoiding vertices of degree \((3,3)\). This exhausts the two proposed lift sizes but does not settle the general \(k=3\) question.
