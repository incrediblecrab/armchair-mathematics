REPORT:
**No counterexample.** The twists eliminated every sheet-constant colouring in 12,141 rim assignments and all 36 join assignments. Every one still admitted a \((1,1,2,3)\)-packing colouring. The hypothesis is exhausted for the specified families; the general question is not settled.

**16-rim.** Enumerating all 608 labelled base colourings gave exactly six inclusion-minimal sets of twisted chords whose triangles meet the \(B\) class of every colouring. In chord order \((02,13,46,8\!-\!10,11\!-\!13,12\!-\!14)\), with the first chord as bit 0, their decimal masks are **15, 30, 39, 51, 57, 60**. Including supersets gives 13 supports. Every other support admits a sheet-constant colouring: a path of length at most three between distinct lifts of the same vertex must project to a triangle, and only \(B\) forbids distance three.

| Sheets | Hitting-support shift assignments | Tested up to sheet relabelling | Uncolourable |
|---:|---:|---:|---:|
| 2 | 13 | 13 | 0 |
| 3 | 352 | 176 | 0 |
| 5 | 11,776 | 2,944 | 0 |

For each representative, the unrestricted CNF used distances in the intact lift, and its colouring was independently checked against all walks of forbidden lengths. For example, with two sheets and shifts \((1,1,1,1,0,0)\), the two sheet strings in vertex order \(0,\ldots,15\) are `1010101213121030` and `2101020101012010`, where `2` denotes \(A\) and `3` denotes \(B\).

**22-join.** All 36 permutation pairs were UNSAT with sheet equality imposed and SAT without it. No core state was prescribed: all 108 standalone states were allowed independently on each core. For permutations with image tuples \((2,1,0)\) on \(3\to16\) and \((1,2,0)\) on \(8\to19\), a witness in sheet order is `0011031210211011100322`, `0101321022101032011000`, `2100321001101031021000`. Its exact minimum same-colour distances in the intact 66-vertex graph are **\(2,2,3,4\)**.
