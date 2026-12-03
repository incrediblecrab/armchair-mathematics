REPORT:

**The clique-bag hypothesis holds, and it implies \(\operatorname{diam}(\Delta)\le n-d\).** The exact computation found no counterexample. The key to the general proof is that a vertex dropped during an anchor phase is excluded from the *next* phase by retention and from *every later* phase by distance.

**Exact results.** Enumerating all graphs up to isomorphism through seven vertices gave 1,263 pure normal subflag complexes of rank \(d\ge2\), of which 1,083 were nonflag. Normality was checked by testing connectivity of every face star, including the empty-face star. All 154,300 ordered facet pairs passed the bag-interval, overlap, and facet-extraction checks. Of these paths, 88,289 used an oversized bag; only 11 extracted paths were longer than the exact BFS distance, and none exceeded \(n-d\).

A tight nonflag example has the following BFS layers from \(014\), listing all its facets:
\[
\{014\}\mid\{012,015\}\mid\{025,125\}\mid\{256\}\mid\{236\}.
\]
Thus \(014\) and \(236\) are at distance \(4=7-3\). The computed bag sequence was \(014,012,0125,256,236\), extracting the facet path \(014,012,125,256,236\).

**Why the induction works.** Let \(H\) be the ambient graph whose cliques through size \(r\) form the current pure normal complex. From any clique bag \(C\) of size at least \(r\), we claim one can first reach a nonempty target set \(S\) at a vertex \(y\), with consecutive bags overlapping in at least \(r-1\) vertices, each vertex appearing in one interval, and every previously seen neighbor of \(y\) in the final bag.

If \(C\) meets \(S\), stop. At rank one, otherwise append \(\{y\}\cup(C\cap N_H(y))\) for any \(y\in S\). This is why the recursion must keep the **ambient** edges even when the truncation has rank one.

For \(r\ge2\), \(H\) is connected by purity and dual connectivity. Choose \(x\) in the current bag minimizing distance to \(S\), say \(k>0\). In the induced graph \(H[N_H(x)]\), apply the rank-\((r-1)\) claim from the bag minus \(x\), targeting all neighbors of \(x\) at distance \(k-1\) from \(S\) in \(H\). This target is nonempty, and the truncation is exactly the pure normal link of \(x\). Restore \(x\) to every returned bag, giving the required overlap. The reached vertex \(y\) is the next anchor, at distance \(k-1\).

Any vertex dropped during this phase has distance at least \(k\): a vertex at distance \(k-1\) could occur only in the terminal bag, by first contact. The dropped vertex cannot occur in the next phase, since that phase stays in \(N_H[y]\) and the link induction retained every seen neighbor of \(y\) at the splice. Nor can it occur two or more phases later: those anchors have distance at most \(k-2\), so their bags contain only vertices at distance at most \(k-1\). This proves the interval property. It also proves retention at the final target: any earlier neighbor of the final \(y\in S\) has distance at most one, so it could not have been dropped in a phase with \(k\ge2\); the last phase retains it by induction.

**From bags to facets.** Take \(S=B\), the destination facet. After first reaching \(y\in B\), finish recursively in its link toward \(B\setminus\{y\}\), restoring \(y\) throughout. At rank one simply shrink the final bag to \(B\). No vertex can be revisited at this splice: every vertex of the suffix other than \(y\) is its neighbor, so any such vertex seen earlier was retained.

Finally, at a bag transition \(C\to D\), keep the current \(d\)-facet’s vertices in \(D\). While at least two vertices must depart, replace one with an unused vertex of \(C\cap D\); one exists because the overlap has size at least \(d-1\). Replace the last departure from \(D\). Every intermediate \(d\)-set is a clique in \(C\) or \(D\), hence a facet by subflagness. Every removed vertex is absent from \(D\) and all later bags, so no exchange can reintroduce it. Starting with \(d\) vertices, this gives at most \(n-d\) exchanges, as claimed.
