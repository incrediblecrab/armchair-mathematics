REPORT:

No counterexample appeared in the 128 seeded thinnings. **The minimum was 28 removable arcs, not zero**, attained at seeds 23, 27, 59, 67, 85 and 119. All 128 graphs had no \((4,4)\) vertex and passed all 1,160 vertex-deletion checks for strong 4-connectivity. Trying terminal contacts first gave scores of 28–32; trying ancestor returns first gave 51–56.

Seed 23 had 94 arcs: **66 critical and 28 removable**. The planted cuts worked: all 15 downward arcs were critical. The main obstruction was redundant ancestor returns, not terminal contacts. The exact removable set was:

- **24 ancestor returns:** \(\{3,4\}\to\{0,1,2\}\), \(\{7,8,9\}\to\{0,5,6\}\), \(\{12,13,14,15\}\to\{10,11\}\), and \(12\to0\), where set arrows denote all ordered pairs.
- **4 terminal contacts:** \(16\to6,\ 17\to2,\ 18\to1,\ 18\to2\).

For a directly checkable certificate of nonminimality, delete \(3\to0\). Four replacement paths have disjoint interiors: \(3\to1\to0\), \(3\to2\to0\), \(3\to4\to0\), and \(3\to17\to9\to0\). Any deletion of at most three vertices that leaves both endpoints preserves at least one replacement; deleting an endpoint makes the arc irrelevant.

To rebuild seed 23, use vertices \(0,\ldots,18\), with bit \(v\) of row \(u\) denoting \(u\to v\). The outgoing row masks are:

`[263202, 196613, 65547, 131095, 262159, 327745, 262305, 131425, 737, 481, 198657, 267265, 76801, 23553, 48128, 31744, 41808, 49948, 49822]`

The audit at `/tmp/three-arm-k4-0x0rma66.json.gz` contains all 128 outcomes and, for seed 23, the degree table, forward and reverse reachability trees for every deletion set, and a failed cut for each critical arc. The two tested thinning orders look unpromising; this is not an exclusion of the host or a resolution of the \(k\ge3\) question.
