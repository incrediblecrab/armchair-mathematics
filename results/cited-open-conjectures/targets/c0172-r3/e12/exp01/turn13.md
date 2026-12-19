REPORT: The exact transfer gives \(D^*(G)=0\) for every bare chordless irreducible disk with exactly two nonadjacent hidden hubs, with no order bound. This rules out the proposed class as a source of counterexamples; it does not settle Conjecture 1.4 for other near-triangulations.

The transfer kept 400 states \((u,r,A,B)\): the colors of the active core and rim vertices and their accumulated open-neighborhood color supplies, saturated at three. On advancing the core to color \(w\), it checked the retiring vertex using \(A\cup\{w\}\), initialized the new supply to \(\{u,r\}\), and added \(w\) to \(B\). Rim steps were symmetric. At a cut vertex it saved the vertex’s color and supply until return. The common excursion relations for rim progress \(1,2,\ge3\) had **15,000, 15,000, 22,044** entries, respectively. All 1,075 one-step inclusions and 871 excursion-generator checks passed. These relations are guarantees for every represented excursion, not unions of supplies from incompatible assignments.

| Closure tested | Cases | Failures | Minimum compatible choices |
|---|---:|---:|---:|
| Both hub links in one block | 131,144 | 0 | 50 state-pair orbits |
| Excursion containing the second hub, attached at a cut vertex | 129,646 | 0 | 18 state-pair orbits |
| Root closure after propagating that excursion | 32,730 | 0 | 8 state pairs |

For links in **one block**, a chord on the weak-dual path separates the two faces. Each link has length at least four, so three neighbors per hub can be selected in two disjoint perimeter intervals, even when the faces share that chord. Each triple was made rainbow; the two relations were joined only on matching endpoint states. Fixing both triples to the same ordered \(012\) and both hubs to \(3\) had produced 8,772 failed checks. Allowing independent palette choices while matching the shared states eliminated every failure.

For links in **different blocks**, three neighbors of the second hub can be chosen away from its block’s entry cut vertex. The decorated excursion still supplied the ordinary excursion relation, so it could be propagated through every intervening block without losing that hub’s rainbow witness. Root closure then satisfied the first hub in the **same assignment**. Every live core or rim supply is reset or retired on the circuit, so a guessed starting supply cannot certify itself.

As an independent check against the paper’s definitions, direct SAT on the original neighborhoods found and verified zero-deficit maps in **472 same-block cases** of orders 13–60 and **313 different-block cases** of orders 17–95. Every one of those cases admitted both equal and distinct hub colors.
