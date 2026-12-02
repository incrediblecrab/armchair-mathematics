REPORT:

No counterexample exists in the tested shelling class. Starting from a 4- or 5-cycle, **every finite legal shelling with frontier size at most six** admits the required 4-coloring, for every choice of bare or centered triangles. This rules out the hypothesis for arbitrarily many expansions and ear clips, not just up to a tested depth.

| Maximum frontier | Basis tables at frontier sizes 3, 4, 5, 6 | Seeds and legal transitions covered | Accepting finishes |
|---|---:|---:|---:|
| 5 | 2, 18, 52, 0 | 686 / 686 | 4 / 4 |
| 6 | 2, 20, 196, 819 | 12,038 / 12,038 | 4 / 4 |

The fixed-basis check used joint frontier colors and open-neighborhood seen sets, enforcing each vertex’s actual demand when forgotten. At matching frontier adjacency and capped degrees, a successor covers a basis table only if every basis row has a successor row with the same frontier colors and at least the same seen sets, up to relabeling. Both seeds and every legal successor covered a basis table, so this guarantee persists by induction. At each width, both triangular-frontier basis tables accepted both the bare and centered finish. The unrestricted conjecture remains unresolved.
