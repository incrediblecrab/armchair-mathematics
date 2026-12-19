REPORT:

**No counterexample exists in the specified order-18 family.** The exact maximum in a strongly 4-connected completion is **4 of 9 heavy orbits**, or **6 of 15 heavy arcs**. One graph attains both maxima. Thus every strongly 4-connected completion has at least nine heavy arcs that are individually removable.

I tested all 1,260 light-pair placements through their 54 symmetry representatives. Each requested orbit had to supply a cut \((U,S,W)\), with \(|S|=3\), whose sole crossing was its representative arc. The cuts shared one internal adjacency matrix; no cut was required to be symmetric. Requiring five jointly witnessed orbits was UNSAT for all 54 representatives. Maximizing the number of actual critical heavy arcs gave:

| Maximum critical heavy arcs | Representatives | Labeled placements |
|---:|---:|---:|
| 2 | 3 | 15 |
| 4 | 21 | 441 |
| 6 | 30 | 804 |

**Attaining graph.** Use triples centered at \(0,3,6\), the prescribed heavy arcs, and light pairs \(\{0,1\},\{2,3\},\{4,6\}\). The internal \(A\) row masks are `[304, 200, 131, 194, 292, 278, 138, 308, 53]`, where bit \(j\) in row \(i\) means \(A_i\to A_j\). Use the transpose on \(B\). Every \(A_i\) has \((d^-,d^+)=(5,4)\), and every \(B_i\) has \((4,5)\). All **988** deletions of at most three vertices left a strongly connected digraph.

Here are the four sole-crossing certificates in that same graph. Bits \(0,\ldots,8\) denote \(A_0,\ldots,A_8\); bits \(9,\ldots,17\) denote \(B_0,\ldots,B_8\); \(W=V\setminus(U\cup S)\).

| Sole arc \(U\to W\) | \(U\) mask | \(S\) mask |
|---|---:|---:|
| \(B_0\to A_2\) | 158282 | 65665 |
| \(B_3\to A_3\) | 37301 | 1090 |
| \(B_6\to A_6\) | 37301 | 1034 |
| \(B_6\to A_8\) | 257614 | 4225 |

Converse symmetry supplies the certificates for \(B_2\to A_0\) and \(B_8\to A_6\). All 66 light arcs are critical by their degree-four tail or head. To see concretely why the graph is not minimal, \(B_0\to A_0\) has four internally vertex-disjoint bypasses, with internal vertex sequences \((A_2)\), \((B_2)\), \((A_1,A_7,A_8)\), and \((B_8,B_7,B_1)\). No three vertex deletions can block all four while preserving the endpoints.

This rules out the branched, converse-symmetric family, not the general \(k\ge3\) possibility.
