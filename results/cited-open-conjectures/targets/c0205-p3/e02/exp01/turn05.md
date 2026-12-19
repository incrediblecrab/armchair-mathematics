REPORT:

No counterexample was found. The unrestricted matrix search finished for **all 15 scopes** \(8\le n\le12\), \(k\in\{3,4,5\}\). In every scope, no perfect matching both contained every 1 lacking a private rectangle and avoided pairing a row and column of sum \(k+1\).

| \(k\) | \(n=8\) | \(n=9\) | \(n=10\) | \(n=11\) | \(n=12\) |
|---|---:|---:|---:|---:|---:|
| 3 | 1 | 1 | 6 | 7 | 31 |
| 4 | 0 | 0 | 1 | 1 | 6 |
| 5 | 0 | 0 | 0 | 0 | 1 |

The entries count possible tight-row-to-tight-column blocks up to relabeling, **not** sampled digraphs. A zero means Mader’s lower bound of \(k+1\) tight vertices on each side already forces a \((k,k)\) vertex by overlap. All **55** remaining block cases were UNSAT. Fixing the proposed matching to the diagonal loses no generality: any matching can be put there by permuting columns. The search used the paper’s heavy-arc forest and fragment-disjointness results; each heavy arc required a cut in which it was the sole crossing arc. Arcs with a tight tail or tight head have a blocker consisting of the other \(k-1\) neighbors.

Rematching the explicit \(k=3\) near-misses exposed the obstruction directly:

- **Three eight-vertex chambers:** All 105 matrix ones had private rectangles, but the minimum over perfect matchings was still **six \((3,3)\) vertices**.
- **Two six-vertex chambers:** For every one of the 36 seam choices, exactly six ones lacked private rectangles. They formed a matching, but every perfect matching extending them produced **at least six \((3,3)\) vertices**. Joint-free perfect matchings existed, but every one missed **all six** forced entries, leaving six removable arcs.
- **After trimming those six arcs:** All 48 remaining matrix ones had private rectangles, but every perfect matching produced **twelve \((3,3)\) vertices**.

The hypothesis is ruled out in the requested finite range, not in general. The evidence supports the higher-\(k\) analogue at these orders; it neither proves that analogue nor challenges the quoted \(k=2\) theorem.
