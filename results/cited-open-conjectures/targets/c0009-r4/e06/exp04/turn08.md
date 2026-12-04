REPORT:

No counterexample was found. The saturation search gives the unrestricted upper bound \(R_{\mathrm{ref}}(P_{11}^{\mathrm{alt}},C_3^{\mathrm{mon}})\le 25\). Together with the lower bound in Table 8, this establishes **equality at 25**, as conjectured. The \((10,3)\) case remains open.

| \((a,n)\) | Pentagon exceptions | New saturated graph classes | Order families exhausted |
|---|---:|---:|---:|
| \((11,25)\) | 0 | 1 | 1/1 |
| \((11,25)\) | 1 | 12 | 12/12 |
| \((11,25)\) | 2–5 on an optimal pentagon | 0 | None remain |
| \((10,22)\) | 0 | 1 | 1/1 |
| \((10,22)\) | 1 | 151 | 102/151 |

**Why the result at 25 is unrestricted:** Adding blue edges until the graph is maximal triangle-free cannot create a red path. In a hypothetical avoiding completion, choose a pentagon of maximum degree sum. The deficit bound gives \(n_1+2n_0\le5\), so there are at most five exceptional vertices. An ordinary vertex can replace its pentagon representative on the cycle, so its degree cannot exceed that representative’s degree. Using this constraint, the search exhausted respectively **32, 62, 150, and 136** candidate pentagon configurations with two, three, four, and five exceptions. None admitted a qualifying saturated graph. For all 13 remaining graph classes, the order search allowed arbitrary interleavings of the vertex types and forced a red alternating path in at least one orientation.

**At 22**, the proposed 93-blue-edge seed, with classes consecutive, marks first within each class, and \(z\) last, has exact subset counts \((I,R,C)=(2822,3084,0)\). Every other ordering of that seed was also ruled out. The one-exception search still has **49 unresolved order families**; these are timeouts, not witnesses. Higher exception budgets at 22 were not exhausted.
