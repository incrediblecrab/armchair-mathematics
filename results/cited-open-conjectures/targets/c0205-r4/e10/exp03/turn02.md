REPORT:
**No counterexample in this family.** All \(28^2=784\) matrices admitted a mixed perfect matching, and all 784 had minimum expansion \(\min_{1\le |U|\le15}(|N(U)|-|U|)=5\). Not one lost expansion after deleting a representative of **even one** of the three high–high edge orbits.

For each of the \(784\times3=2{,}352\) representative deletions \(rc\), the residual \(13\times13\) graph obtained by removing the neighbors of \(c\) and of \(r\) had a perfect matching. This certifies noncriticality: an expansion failure would require a rectangle with \(rc\) as its sole entry and 16 row and column vertices in total. Removing \(r,c\) would leave 14 independent vertices in the residual graph, but an independent set can take at most one endpoint from each of its 13 matching edges.

Thus, for **every** mixed diagonal choice, the contracted digraph is strongly 5-connected and has no \((5,5)\) vertex, but exactly **15 of its 110 arcs are dispensable**: the five translates of each high–high representative. The other 95 arcs are critical because deleting one lowers an outdegree or indegree to 4. This rules out the proposed family, not the general \(k\ge3\) analogue.
