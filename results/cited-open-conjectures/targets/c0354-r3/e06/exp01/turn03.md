REPORT:

The maximum gain \(w(T)-w(N_A(T))\) is **exactly zero**. Among families made of full orbits in the six-product union, none exceeds **4,305,482,709** sets. The fixed product \(A\) attains this bound: it has \(93\) choices on the left and \(46,295,513\) on the right. The best single-orbit insertion added 346,104 sets and forced 28,146,120 deletions.

The exhaustive search began with 2,736 orbits. To reduce it without losing an optimum, I polarized the four labeled pair counts: for each transposition, if only one orientation was selected, I moved the larger count earlier; if both were selected, I kept both. This preserves weight and compatibility. Aligning larger counts cannot decrease either minimum common ones or minimum common zeros, by convexity of the positive part; when both orientations are present, transposition symmetry supplies the original comparison. After imposing compatibility with every forced swap, 2,457 orbits survived the self-test.

Merging identical conflict neighborhoods gave 141 classes for intersection and 251 for union. Exactly **30,280** maximal intersection-compatible supports had weight above the benchmark before enforcing the union condition. For each, I reweighted the union classes using only its surviving orbits and exhaustively checked union compatibility. **None** retained weight above the benchmark. This counts each deleted orbit only once, even when several insertions conflict with it.

The proposed full-orbit construction is therefore ruled out. This does not exclude families using partial orbits or sets outside the six-product union, and does not settle the general conjecture.
