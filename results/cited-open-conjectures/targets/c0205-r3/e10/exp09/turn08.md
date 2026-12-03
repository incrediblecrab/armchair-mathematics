REPORT:

**The shared-root two-sheet family is ruled out.** No signing produces a minimally strongly 3-connected digraph. This excludes the proposed 21-vertex construction, not a counterexample elsewhere for \(k=3\); it does not challenge the \(k=2\) theorem.

| Necessary condition | Labelled 11-vertex bases remaining |
|---|---:|
| Prescribed degrees and fixed \(A\to B\) matching | 5,678,826,694,572 |
| Heavy arcs lift to two trees with the roots separated | 1,775,702,853,216 |
| Both trees satisfy the degree-excess bound | 416,348,383,104 |
| Both trees also satisfy the ordinary-leaf bound | 89,385,508,800 |
| Every heavy arc can have its required separator | **0** |

Each base passing the two-tree test has \(2^{32-9}=8,388,608\) signings up to sheet relabelling: 32 ordinary arcs carry signs, and switching on the connected ordinary graph has rank nine. Thus **14,895,675,160,110,563,328 normalized signings** pass the two-tree test. Their signs were handled collectively, not sampled.

The decisive obstruction was a **single leaf arc** in each of the last 22 forest shapes, up to relabelling and reversal. Minimality requires a two-vertex separator making that arc the sole crossing between its shores. In 18 shapes the tree excess bounds the leaf shore by six vertices; in the other four it bounds it by four. For every shape, the single-cut test was UNSAT even with all light arcs, their signs, and the matching placement free subject to the prescribed degrees. No connectivity assumption was needed in that test.

For the balanced pair of five-edge paths, an independent enumeration found **91,504** leaf-head shore/separator pairs of shore size at most six compatible with the fixed heavy arcs. Only **2,164** admitted the \(A\)-side light arcs, **24** admitted both light sides, and **none** admitted the matching. A separate positive control passed all **232** vertex-deletion checks but had only **56 of 76** arcs critical: all 20 heavy arcs were removable.
