REPORT:

No counterexample was found. The computation supports a sharper necessary condition: **a rank-three counterexample with smaller private block eight must reduce to an all-unsafe core of size \((1,8,8)\) or \((1,8,9)\)**, using the supplied exclusions outside the tested range. The diagram and real-direction tests excluded cores at \(b=10,11\); the searches at \(b=8,9\) remain incomplete.

| \(b\) | Ordered profile pairs after summed subfamily Melchior | Also passing line capacities and witness packing | Core search |
|---:|---:|---:|---|
| 8 | 3,607 | 660 | Unresolved |
| 9 | 8,073 | 1,150 | Unresolved |
| 10 | 4,135 | 560 | Excluded |
| 11 | 1,219 | 326 | Excluded |

At \(b=10\), the two blue diagrams left unresolved by the coupled projection-order test had nontrivial flat masks `(31,1008)` and `(71,153,298,564,960)`, with bit \(i\) denoting blue label \(i\). Splitting by exceptional secants and the position of \(h\) gave respectively **8 and 44 UNSAT cases**, with none unresolved. At \(b=11\), the search reduced to 22 red witness assignments and 42 projective blue diagrams. The two-axis cases were excluded because they require at least four distinct scalar copies overlapping a five-element set in at least four entries, whereas the forced geometric progression allows only three multipliers. An audit recovered one omitted red–blue diagram pairing; all **27** of its projection-order cases were UNSAT.

At \(b=8\), excluding six collinear private points of either color leaves **217 ordered pairs of marked one-color diagrams**, not 217 realizations. At \(b=9\), even the subcase with six reds and \(h\) collinear remains open: **all 731** exceptional-pair orbit tests reached their SAT conflict budget. None counts as an exclusion or a realization.

The hypothesis is useful as a reduction, not as evidence of a counterexample. No surviving diagram was certified as a real nice arrangement, so none reached the all-base distance-polynomial and join tests. The base-region question remains undecided.
