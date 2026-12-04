REPORT:
No counterexample occurs in this construction. **None of the 358,344,900 ordered decorated joins forced `0123` at four colours.** Every join of nonempty shore relations admitted a four-colour closure with the `(63,127)` gadget.

I tested all 1,893 nonempty oriented three-port relation pairs, including the order-19 shore, with a direct edge or one of nine oriented gadget relations on each seam. Matching identical labelled colours across the seams gave this exact distribution:

| Resulting four-colour mask | Ordered joins |
|---:|---:|
| 107 | 8 |
| 115 | 8 |
| 123 | 10 |
| 124 | 24 |
| 127 | 358,344,850 |

All nine gadget closures accepted every resulting mask. A direct closing edge requires `0110` and failed in exactly 26 cases, all with both other seams direct. Joining by unrestricted equality partitions gave the same masks in those cases: 107, 115 and 123, still without `0110`. Thus none of the 26 graphs admits a proper 2-homogeneous colouring at any palette. The omitted empty catalogue relation is likewise empty unrestrictedly.

This rules out the hypothesis for the catalogued shores and decorations. It supports, but does not prove, an affirmative answer to Question 4.1.
