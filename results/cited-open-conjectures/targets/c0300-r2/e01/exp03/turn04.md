REPORT:

**No counterexample among the 168 four-port joins.** Every join admits a distribution on independent sets with every vertex marginal at least \(7/18\), exceeding \(3/8\) by \(1/72\). All eight dodecahedron–dodecahedron matchings attain exactly \(7/18\); every other join admits at least \(2/5\). Thus the dodecahedral ports do obstruct coupling at \(2/5\), but not at the conjectured demand.

The six edge-orbit patches give 21 unordered patch pairs and eight rotations or reflections per pair. All joins were verified planar, cubic, and triangle-free. The exact optima were:

| Optimal minimum vertex marginal | \(7/18\) | \(2/5\) | \(3/7\) | \(4/9\) | \(1/2\) |
|---|---:|---:|---:|---:|---:|
| Number of matchings | 8 | 108 | 20 | 4 | 28 |

Each optimum was checked in both directions: integer masses on local independent sets and compatible port-mask pairs certified the lower bound; nonnegative integer vertex weights, maximized over all compatible mask pairs, certified the matching upper bound.

**Rebuildable certificate for all eight worst cases.** Label the dodecahedron \(a_i=i,\ b_i=10+i\) for \(i\in\mathbb Z_{10}\), with edges \(a_i a_{i+1},a_i b_i,b_i b_{i+2}\). Delete \(a_0,b_0\). Apply each of the four automorphisms preserving the deleted edge setwise to each independent set below, retaining multiplicities:

| Independent set | Tickets per image |
|---|---:|
| \(\{3,6,8,11,14,15\}\) | 2 |
| \(\{2,4,7,9,11,15,16\}\) | 4 |
| \(\{2,5,7,9,11,14,18\}\) | 1 |
| \(\{1,4,6,9,12,13,17,18\}\) | 2 |

Of the 36 tickets, exactly 14 contain each vertex. The empty and full port masks have eight tickets each, each singleton has four, and the complementary doubletons \(\{9,18\}\) and \(\{1,12\}\) have two each. To couple two patches, pair empty with full in both directions. Pair the two copies of each doubleton with one of each permissible singleton on the other side. This uses exactly one of each singleton on each side; pair the remaining three of each by a cyclic shift away from its matched port. A uniform ticket now gives every vertex marginal \(14/36=7/18\).

For the reverse bound, local enumeration gives maximum independent-set sizes 6 for the empty port mask, 8 for the full mask, and at most 7 for every other mask. Full forces empty across the join, so the joined independence number is exactly 14. No distribution on its 36 vertices can have minimum marginal above \(14/36\). Hence the worst fractional chromatic number in this search is exactly \(18/7<8/3\). This rules out the proposed patch family as a source of counterexamples; it does not settle the general conjecture or test its historical attribution.
