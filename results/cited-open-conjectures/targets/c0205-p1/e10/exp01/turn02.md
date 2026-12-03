REPORT:

Every minimally strongly 3-connected digraph containing one of the three specified spanning bidirected thetas has a \((3,3)\) vertex. The exact SAT search returned **UNSAT** for all three cores with arbitrary additional arcs allowed.

| Branch lengths | Vertices | Optional arcs | Deletion sets \(S\) | Ordered cuts with 0 / 1 outgoing core arcs | Result with \((3,3)\) forbidden |
|---|---:|---:|---:|---:|---|
| \((4,4,5)\) | 12 | 106 | 79 | 44 / 1,326 | UNSAT |
| \((4,5,5)\) | 13 | 128 | 92 | 52 / 1,716 | UNSAT |
| \((5,5,5)\) | 14 | 152 | 106 | 60 / 2,172 | UNSAT |

For every \(|S|\le2\), each cut with no outgoing core arc had to be crossed by a selected chord. Every present arc, core or chord, also had to be the **sole outgoing arc** of some cut after such a deletion. These conditions enforce strong 3-connectivity and arc-minimality on the *same* completion.

Allowing \((3,3)\) vertices gave verified minimal completions for all three cores: respectively 37, 40, and 46 arcs, with 10, 12, and 11 such vertices. Each passed forward and reverse reachability for every deletion set and had a sole-crossing witness for every arc.

The proposed family is therefore **ruled out**, not merely unsuccessful in sampling. No counterexample was found; the unrestricted \(k\ge3\) question remains unresolved.
