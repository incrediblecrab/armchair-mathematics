REPORT:

**The exact maximum is 4 of 12 critical heavy arcs.** No counterexample exists in the specified order-15 family with at least one both-low witness.

The search covered all **11** shore-preserving forest types and **42** inequivalent placements of the degree-six row. Only the three-path forest survived the initial 12-edge screen, and it failed when the witnesses had to use the same mixed blocks. The stronger five-edge test returned **UNSAT for all 42 placements**. It allowed each edge its own witness type: if five or more heavy edges were critical and one had a both-low witness, five could be selected including that one.

The maximum is attained by two subdivided claws and a star. Here is the contracted digraph, given by its out-neighbors on vertices `0` through `14`:

```text
 0: 1 3 6 14       5: 2 4 7 12      10: 0 11 13
 1: 0 3 6 14       6: 8 9 11 13     11: 10 13 14
 2: 3 4 5 10 14    7: 2 8 9         12: 10 11 13
 3: 0 1 6 12       8: 4 7 9         13: 8 10 11
 4: 1 2 5 12       9: 5 7 8         14: 7 9 12
```

All **121** vertex-deletion sets of size at most two leave this digraph strongly connected. Its `(outdegree, indegree)` pairs are six `(4,3)`, one `(5,3)`, and eight `(3,4)`. Exactly four heavy arcs are critical: `2→10`, `3→12`, `5→12`, and `6→9`. For `5→12`, take \(L=\{5,7,8,9\}\), \(S=\{2,4\}\), and \(R=V\setminus(L\cup S)\). The only arc from \(L\) to \(R\) is `5→12`; \(L\) contains low-outdegree vertices and \(R\) contains low-indegree vertices.

The other eight heavy arcs are dispensable, so the attaining digraph is **not** minimally strongly 3-connected. This rules out the tested hypothesis, not a counterexample elsewhere, and leaves the quoted \(k=2\) theorem untouched.
