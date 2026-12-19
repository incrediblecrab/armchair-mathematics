REPORT:
**The three-ring hypothesis is ruled out.** With the exceptional vertex fixed at \((1,0)\), exactly 2,419,170 completions were strongly 4-connected. None was minimal: every one had at least **15 dispensable arcs** out of 77, and that bound was attained.

| Undirected host edges retained | Degree completions | Strongly 4-connected | Maximum critical arcs | Completions attaining maximum |
|---|---:|---:|---:|---:|
| All 45 | 1,361,144 | 1,247,286 | 62/77 | 12 |
| Fewer than 45 | 1,240,512 | 1,171,884 | 61/77 | 8 |

The enumeration covered all 11,440 assignments of \(P\), of which 11,050 admitted the prescribed degrees. The decisive test did **not** assume the heavy-forest theorem. For all 680 deletion triples \(S\), it tested ordered cuts \((X,S,Y)\): zero crossing arcs disprove strong connectivity, and a sole crossing certifies that arc as critical. Row and column degree bounds guaranteed at least two crossings for all but 6,240 cuts. Direct reachability after vertex and arc deletion independently reproduced both maxima.

**One sharp nonexample** can be rebuilt by labeling \((j,i)=5j+i\), with caps 15 and 16 on rings 0 and 2. Start with the bidirected host and omit these 13 arcs:
`0→4, 1→6, 2→8, 15→3, 5→9, 5→10, 6→7, 6→11, 7→8, 7→13, 8→9, 9→14, 12→16`.
It passed all 680 deletion triples and had exactly 62 critical arcs. For a concrete certificate that `3→2` is dispensable, its four detours `3→15→2`, `3→8→2`, `3→4→0→1→2`, and `3→9→5→6→12→7→2` have pairwise disjoint interiors. Any three deleted vertices avoiding the endpoints leave a replacement path.

This excludes the specified host and degree profile, not the general \(k\ge3\) analogue. It gives no counterexample to the paper’s statement.
