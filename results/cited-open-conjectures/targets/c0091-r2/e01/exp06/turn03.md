REPORT:

Every Petersen dot-product chain in the specified family admits a proper 2-homogeneous colouring with at most four colours, **for every word length**. The hypothesis is dead for this family; the general question remains unresolved.

I used the joint equality partition of all eight endpoints as the cut state. For each of the 232 ordered, oriented cuts (29 disjoint edge pairs × 8 orders and orientations), I enumerated local partitions, requiring distinct colours across every edge and exactly two colours in every completed open neighbourhood.

| Palette | Initial-cap states \(S\) | Final-cap states \(F\) | \(\lvert S\cap F\rvert\) | State/cut pairs in \(F\) tested | Pairs with no successor in \(F\) |
|---|---:|---:|---:|---:|---:|
| 4 | 435 | 330 | 139 | 76,560 | 0 |
| 16 | 775 | 515 | 231 | 119,480 | 0 |

The four-colour row gives the all-length certificate. Start at \((0,0,1,1\mid1,1,0,2)\in S\cap F\), with the four left endpoints listed first. From **every** state in \(F\), **every** allowed next cut has at least one successor still in \(F\). Thus any prescribed word can be followed without leaving \(F\), and the final cap accepts the resulting state. Matching joint partitions glue by a permutation of the four colours, preserving all checked neighbourhoods.
