REPORT:

**No counterexample exists for three agents with utility magnitudes in \(\{0,2,3\}\), at any length.** Both searches closed, and every coverage transition passed an independent exact-integer replay.

| Common-sign alphabet | Nonempty reference frontiers by depth | Verified transitions |
|---|---:|---:|
| 11 columns: the seven-item word’s columns and their agent permutations | 1, 8, 15, 36, 8 | \(68\times11=748\) |
| 53 columns: all \(c\in\{0,2,3\}^3\) and their negatives | 1, 28, 91, 75, 6 | \(201\times53=10{,}653\) |

**Why this excludes all lengths:** For each reference frontier \(F\) and next column \(c\), the replay tried all three recipients, retaining successors satisfying \(D_i\le 3R_i\) for every agent. It verified that **every** state of the recorded target frontier has a retained successor with no larger deficit and no smaller repair in every row. That dominance persists under the same future assignments. Starting from the zero state, induction therefore shows that the fair histories of every word cover a nonempty reference frontier. Depth four is the maximum depth at which a reference was introduced, not a limit on word length.

The exclusion also covers **all 125 signed columns** in \(\{-3,-2,0,2,3\}^3\). In each column containing a positive entry, temporarily replace negatives by zero. In a fair map for the resulting common-sign word, reassign any such item held by an originally negative recipient to a positive recipient. At every affected prefix the donor loses zero, and the recipient gains at least as much utility as she can lose in outside-item repair. Restoring the negatives then only lowers the affected agents’ proportional targets, since those items are now outside their bundles.

This magnitude family is therefore ruled out as a source of counterexamples. The computation does not settle unrestricted magnitudes, \(n\ge4\), or polynomial-time computability in general.
