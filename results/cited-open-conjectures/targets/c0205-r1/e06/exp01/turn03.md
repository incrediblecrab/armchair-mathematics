REPORT:

**The proposed \(k=4,\ n=14\) family is excluded.** There are 64 admissible heavy-forest types, including those with an isolated vertex. They give **388,128 orbits** of forest/matching pairs under side-preserving relabeling. Every forest has a heavy arc for which no four-edge interface matching and no pair of internal adjacency matrices can supply the required deletion witness.

Two exact computations give the exclusion. Turn 1 generated the 64 forests and orbited all \(\binom74^2 4!=29{,}400\) matchings per forest under its color-preserving automorphisms. For each proposed sole-crossing cut it tested the exact internal row and column sums by the integral bipartite flow criterion. It even allowed a different matching for each heavy arc. **No forest passed that relaxation.**

Turn 2 independently regenerated the forests from the graph atlas and enumerated all **744,744** ordered partitions \((L,S,R)\) with \(|S|=3\) and nonempty sides. In **62 of 64** forests, some heavy arc had no sole-crossing cut compatible even with individual row and column capacities and the matching constraint. The remaining two both had component orders \((4,5,5)\). All 11 arcs individually had possible cuts at that stage, but only **6 of 11** did after applying the branch bound.

The branch bound is replayable: each heavy arc charges \(|R|-1\) to its tail and \(|L|-1\) to its head, totaling 9. By fragment disjointness, incident charges count distinct nonneighbors, so each vertex has capacity 8. A leaf has capacity 7: equality at a tail leaf would force \(L=\{u,w\}\), where \(w\) can send only to \(u\) and \(S\). Thus \(w\in X\), and \(u\) needs \(u\to w\) to attain outdegree 5, contradicting that \(u\) has only one heavy arc. Reverse for a head leaf. Removing the tested edge splits its tree into tail and head branches \(A,B\). Subtracting the 9 units per internal edge gives
\[
1+|B|+f_B\ \le |R|\ \le 10-|A|-f_A,
\]
where \(f_A,f_B\) count original leaves. This is the bound that eliminates the last two forests. The Turn 2 audit manifest SHA-256 is `2d2a5922f00e5c3db232fd5be02197b14abedf6de3f6d97206a640044ada6d4a`.

No candidate reached connectivity testing. This rules out the specified profile, not a counterexample for \(k\ge3\) in general; it does not challenge the \(k=2\) theorem.
