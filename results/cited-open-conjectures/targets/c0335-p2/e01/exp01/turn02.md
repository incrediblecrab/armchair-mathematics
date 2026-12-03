REPORT:

**No counterexample occurs in this frontier family.** For every \(k=0,\ldots,24\), expanding the first \(k\) frontier vertices minimized the distance spectral radius. All **1,746** other rooted configurations had strictly larger radii than the complete tree of the same order. None of the comparisons was unresolved.

At \(n=70\), the closest competitor **kept** the complete tree’s \((8,4,0)\) branch counts but changed which four vertices were expanded. Even the best \((4,4,4)\) configuration was farther from the minimum:

| Configuration at \(n=70\) | Exact rational enclosure for \(\rho\) |
|---|---:|
| Complete \((8,4,0)\) | \([457.61788477,\ 457.61788478]\) |
| Best noncomplete configuration | \([458.74498726,\ 458.74498727]\) |
| Best with different branch counts: \((7,5,0)\) | \([459.44260768,\ 459.44260769]\) |
| Best of all 35 configurations with \((4,4,4)\) | \([461.54989215,\ 461.54989216]\) |

**Certificate.** Pairing frontier types recursively up to sibling swaps gave 21 main-branch types and 1,771 unordered root triples, including 25 complete comparators. For each triple I used the **all-vertex** distance matrix \(D\) and \(x=D^{32}\mathbf1\). The minimum and maximum of \((Dx)_i/x_i\) bound \(\rho(D)\); every noncomplete tree’s lower bound exceeded its comparator’s upper bound in exact rational arithmetic.

The smallest gap over the entire search lay in \([0.22329141,\ 0.22329142]\), at \(k=22\), \(n=90\). To rebuild that near miss, expand all eight frontier vertices in each of the first two branches. Number the third branch’s frontier vertices \(0,\ldots,7\) from left to right. The complete tree expands \(\{0,1,2,3,4,5\}\); the competitor expands \(\{0,1,2,3,4,6\}\), giving each selected vertex two children. Even this change increases the radius. The proposed redistribution is therefore ruled out for the radius-4 cubic ball; the general conjecture remains open from this computation.
