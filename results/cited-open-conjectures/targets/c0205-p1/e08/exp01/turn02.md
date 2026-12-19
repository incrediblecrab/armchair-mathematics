REPORT:
**The \(k=3\), \((|A|,|B|,|C|)=(5,5,1)\), \(q=2\) profile is excluded.** No heavy tree can have all 11 edges witnessed. Even allowing a different completion for each edge, at most **8 of 11** pass the necessary sole-crossing test. Thus every strongly 3-connected completion of such a tree has at least three removable heavy arcs.

The enumeration found 316 class-preserving tree orbits, 4,835 after marking the two copies of \(z\) and forbidding the loop, and 664,924 after placing the two disjoint forward arcs modulo symmetry. A heavy-tree degree above four rejected 35,568 placed orbits: the six heavy tails have total outdegree \(11+(15-2)=24\), so each has outdegree exactly four, and dually for the six heavy heads.

The remaining **629,356 placed orbits** were all rejected before matrix pairing. For each marked tree, I took the union of the edges appearing as the unique heavy crossing of any of the 1,000 admissible partitions \((X,S,Y)\), with \(|S|=2\). The test enforced the available degree capacity on each side but did not require the partitions to share a forward matching or a matrix completion. This relaxation can overcount witnessable edges, not undercount them. Of the 4,329 degree-valid marked trees, 2,469 passed the test for no edge, and only one passed for eight. None passed for nine or more.

No completion therefore reached the 67-deletion connectivity check. This rules out the specified profile, not a counterexample elsewhere; the general \(k\ge3\) question remains unresolved.
