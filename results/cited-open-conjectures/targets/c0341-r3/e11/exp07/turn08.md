REPORT:

**No counterexample exists in the specified family.** At \(k=3\), every odd-girth-eligible labeling of the pentagonal-prism line graph with the fixed \((4,4,1)\) triangle satisfies \(\chi_f\le 7/3\). The exact maximum of the proposed gap \(L-7B\) is **0**, not positive. This rules out the hypothesis on this core, not Conjecture 1 on other planar graphs.

**Exhaustive calculation.** An ordered triangle label \(t\in\{1,2,3,4\}^3\) is eligible exactly when \(2\max(t)\le\sum t\le9\). There are 42 such triples, leaving \(42^9=406{,}671{,}383{,}849{,}472\) profiles before testing cycles across triangles.

A density reduction handled most profiles. In each triangle, delete a shorter private path if the other two short paths give a walk of no greater length and the same parity. For a \((1,1,1)\) triangle, replace its three length-two paths by a three-edge star. The original graph maps homomorphically to the result \(H\): a deleted path follows its detour, adding backtracks if needed. The stars preserve planarity because the incident-edge triangles are facial, and each cycle through a star lifts through an original length-two path. Thus \(H\) retains odd girth at least 9.

For a subgraph of \(H\), charge each selected terminal \(-9\) toward \(7m-9n\). A complete private path of length \(d\) contributes \(9-2d\); partial paths contribute at most zero. The maximum local contributions with \(0,1,2,3\) terminals selected were respectively \(0,0,7,14\). Enumerating all **32,766 nonempty proper terminal masks**, the resulting upper bound on \(7m-9n\) had maximum **0**. For the full mask, only **4,999,482** profiles had total local contribution exceeding the terminal charge of \(135\). All others have \(\operatorname{mad}(H)\le18/7\) and, when eligible, satisfy the target by Corollary 1.

Of those remaining profiles, exactly **97,566** passed the odd-girth test: respectively \(1{,}292,\ 15{,}334,\ 66{,}133,\ 14{,}446,\ 361\) with 16 through 20 labels equal to 4. **Every one admitted an unscaled \((7:3)\)-coloring.** Each returned terminal assignment was checked against both path-overlap bounds on every edge.

**Rebuildable equality case.** Number the forward top rim edges \(i\), bottom rim edges \(5+i\), and spokes \(10+i\), for \(i=0,\ldots,4\). Visit top vertices then bottom vertices in cyclic order; within each triangle list `(back–spoke, spoke–forward, back–forward)`. One residual profile and its terminal color triples, encoded as seven-bit masks, are:

```text
labels: 441 111 111 144 144 | 144 144 441 414 414
masks:  56 25 56 7 56 | 56 7 7 56 7 | 7 56 56 56 7
```

Replacing each core edge by private paths of lengths \(2p_e\) and \(9-2p_e\) gives a planar graph with **225 vertices, 270 edges, and exact odd girth 9**. Set all \(b_i=0\), set \(c_{4,10}=-1\), and set every other \(c_e=0\). Over all 32,768 masks, \(B=0\); the edge has \(p_e=4\), so its target overlap is zero and \(L=0\). This attains equality. No coefficients can do better: on every eligible profile, summing the mask bound against a target fractional coloring gives \(L\le7B\).
