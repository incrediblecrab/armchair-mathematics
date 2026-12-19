REPORT:

**No counterexample found.** On 25 vertices with maximum red degree 17, **212 red edges are impossible**. At 211 red edges only three root templates remain unresolved; at 210 the search is also incomplete. Degree 18 was not tested.

The four singleton profiles yielded respectively \(28,84,24,60\) root-labelled multisets, or \(5,5,2,6\) orbits under root permutations: **18 templates in total**. Number them 0–17 in the profile order given in the hypothesis, sorting each profile’s representatives lexicographically after taking the least sorted mask sequence over all root permutations. No class was assumed consecutive.

| Red edges | Exact result for maximum red degree 17 |
|---:|---|
| 212 | All cases excluded. Rooting so the unique degree-16 vertex meets at least two roots in blue gave 46 template/exceptional-mask cases. In 45 an 11-vertex side had no admissible local graph; the last was UNSAT. |
| 211 | Only templates **7, 11, 15** remain. Six other templates had two disjoint 11-vertex common-red neighbourhoods. Across **138,016** side-pair and degree-budget cases, none admitted compatible blue attachments to the three remaining vertices. |
| 210 | The least template index among a colouring’s degree-17 red \(K_4\)s must be one of **3, 4, 7, 8, 9, 11, 14, 15**. Template 17 was excluded **as the minimum**, not as a possible additional root. |

The strongest exclusion shared by all three edge counts came from 12-vertex common-red neighbourhoods. Testing red triangles and the five required blue edges \(af,bf,be,ce,cd\) on sorted six-sets gave **301** avoiding ordered masks: 271 with 28 red edges and 30 with 29, in five unordered isomorphism classes. No two disjoint such neighbourhoods passed the attachment and degree bounds. For the four templates with a single 12-vertex side, all **112** rooted-core cases were excluded.

For reproduction, the three unresolved 211-edge templates are `111122223444458889ace`, `11112222344445889aacc`, and `111122223444568889acc`; each hex digit is one outsider’s four-bit blue-root mask. These are **not colourings**. The degree deficits from 17 must be \(2+1\) or \(1+1+1\); the 11-side projection test retained 102 and 257 decorations of those types, respectively.

Rooting is therefore promising for pruning this branch, but it has not eliminated degree 17. With the supplied bounds, \(R_{\mathrm{ord}}(K_5,\mathrm{AP}_6)\) remains **25 or 26**; only 25 would refute the conjecture.
