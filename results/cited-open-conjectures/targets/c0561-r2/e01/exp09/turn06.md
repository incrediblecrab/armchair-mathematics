REPORT:

**No counterexample was found.** Shattering, not size, was the decisive obstruction: many oriented-pair families exceeded \(\binom nd\), but every size-eligible family in the completed parameter sweeps shattered a \((d+1)\)-set.

I counted each profile \((h_{00},h_{10},h_{01},h_{11},t)\) with weight \(\frac{m!}{\prod h_{ij}!}\binom{s}{t}\), where \(m\) is the number of ordered pairs and \(s\) the tail size. A trace was counted as present exactly when its prescribed pair states and tail bits extended to a retained profile.

| Search | Exact result |
|---|---|
| Three-rank switches, \(5\le m\le12\), both outer ranks nonempty, all additive pair-score directions | 48,236 distinct switches passed the size test for some \(d\ge4\). At the largest such \(d\), 48,010 shattered the first balanced transversal tested; all 226 others shattered another probe. |
| Three-rank switches allowing either outer rank to be empty and arbitrary whole-profile deletions, \(5\le m\le18,\ d=m-1\) | For each of the 47,546 size-eligible templates, one probe remained shattered under **every** deletion that kept the size above the bound. |
| Maximal tilted cuts, \(4\le m\le14,\ s\in\{0,1,3,6\}\), pair scores \(0<u<v<w\le9\), positive tail weights at most 4 | Of 887,546 integer cutoff settings tested, 510,335 passed the size test for some \(d\ge4\); none passed the trace test at the largest such \(d\). |
| Arbitrary unions of pair-histogram and tail-rank profiles, \(10\le n\le18\) | The exact maximum was \(\binom nd\) in 112 of 125 parameter triples tested; 13 timed out. In particular, at \((n,d)=(10,4)\) the maximum was 210 for **every** \(m=1,\ldots,5\), with \(s=10-2m\). |
| Arbitrary tables selecting cells \((h_{01},|A|)\), including nonmonotone promotions and cutoffs | The exact maximum was \(\binom nd\) in all 104 cases: \(m\in\{5,\ldots,18,20,22,24,26\}\), \(s\in\{0,1,4\}\), and \(d\in\{\lfloor n/2\rfloor-1,\lfloor n/2\rfloor-3\}\) with \(d\ge4\). |

**A reproducible failed candidate:** Take 12 ordered pairs on 24 points and score \(A\) by \(10h_{11}-h_{01}\). Select rank-11 sets of score at most 0, rank-13 sets of score at least 60, and every rank-12 set incomparable with those selections. This Sperner family has **2,544,192** members, exceeding \(\binom{24}{11}=2,496,144\) by **48,048**. Yet the probe testing both coordinates of pairs 1–2, the left coordinates of pairs 3–6, and the right coordinates of pairs 7–10 realizes **all 4,096 traces**. The minimum whole-profile deletion cost to destroy even one of those traces is **207,900**, attained for the all-ones trace by deleting the orbit \((2,4,4,2)\).

The tested rules therefore look unpromising as a route to a counterexample. The exact maxima support the conjecture within these symmetry classes; they do not establish it for unrestricted Sperner families.
