REPORT:
No counterexample was found. All **590,295,810,367,295,676,944** legal edge-decoration masks in the 32 core searches admit a 2-quasi-bisection. Exactly **15** miss an exact bisection; every one attains both \(D=-2\) and \(D=2\) by color reversal. Counts distinguish edge masks, not isomorphism classes of expanded graphs.

| Cores tested | Only \(D=0\) | Only \(\lvert D\rvert=2\) | Both | Neither |
|---|---:|---:|---:|---:|
| All 29 connected loopless cubic cores through order 8, including parallel edges | 190 | 11 | 57,671 | 0 |
| Petersen | 0 | 1 | 32,767 | 0 |
| Hub with three \(L\) arms, order 22 | 0 | 2 | \(2^{33}-2\) | 0 |
| Hub with three \(R\) arms, order 46 | 0 | 1 | \(2^{69}-1\) | 0 |

The slot test is exact: enumerating all 128 colorings of a fresh \(L\) cap for each midpoint color gave exactly two valid extensions, both with the port opposite the midpoint and cap weight canceling the midpoint. For each core coloring, unsubdivided monochromatic edges must therefore occupy disjoint endpoint slots, and subdivided bichromatic edges must match to distinct remaining slots. The target imbalance is exactly the core imbalance.

The three larger cores mostly **gained** exact bisections under decoration. For Petersen and the 46-vertex core, only the empty mask missed zero. For the 22-vertex core, the exceptions were the empty mask and decorating exactly the three hub edges. With a black hub their full imbalance supports were respectively \(\{-2\}\) and \(\{2,4\}\).

The computation also rules out **arbitrary-depth binary joins of decorated \(L\) arms**. At a black parent, call a branch type \(L\) if it attains \(-1\) without using the parent slot, and type \(R\) if it attains \(+1\) without the slot and \(-1\) with the slot available. All 2,048 decorations of an \(L\) arm including its parent edge contain at least one type. Joining two typed branches preserves at least one type for either a raw or a decorated parent edge. At the final black hub, choosing \(0,1,2,3\) branches as type \(R\) guarantees respectively \(D=-2,-2,0,2\). Thus this recursive family cannot yield a counterexample at any depth. The evidence favors the conjecture, but does not settle it for other cores.
