REPORT:

The 37-vertex seed has \([e_{(3,2^{17})}]X_T=+23\), but it is **not CPET**: it realizes exactly 21,603 of the 21,637 integer partitions of 37. The prescribed sweep found **no counterexample** to Problem 4.9 among the 108 nonnegative-coefficient cases with \(n\le45\).

**An explicit missing type is \((7^5,2)\).** Give \(v\) two leaves and neighbors \(u,w\); attach paths of lengths 20 and 3 at \(u\), and 2 and 7 at \(w\). The branches at \(u,w\), including those vertices, have sizes 24 and 10. Both leaves must stay with \(v\), so its block has size 7 and takes exactly four vertices from those two branches. The unique size-2 block lies wholly in one branch.

- If the 2-block lies on the \(u\)-side, the \(v\)-block takes \(24-2\equiv1\pmod7\) vertices from that side. With only four places available, it takes exactly one: \(u\). This leaves the detached 3-vertex path, which cannot be partitioned into blocks of size 2 or 7.
- If the 2-block lies on the \(w\)-side, the \(v\)-block takes \(24\equiv3\pmod7\) vertices from the \(u\)-side, hence exactly three. But it must take \(u\) and the entire 3-vertex arm: any nonempty remainder of that arm is cut off by \(u\) and too small for a 7-block. That requires at least four vertices.

**Coefficient certificate.** I summed Theorem 4.1 over edge cuts, rooting at \(u\) and tracking the size of its still-open component. Closing an even component contributes \(-2\); closing an odd component of size \(h\ge3\) contributes \(hz\); a singleton contributes zero, with \(z^2=0\). The linear-in-\(z\) subtotals were \(5\) for an odd final \(u\)-component and \(-28\) for an even one. The theorem’s global sign gives \((-1)^{17}(5-28)=23\).

Across the sweep, **all 108 failures** had a missing type with no ones and at most two distinct part sizes. Thus the positive sign is genuine; connected-partition coverage is what fails. This rules out the tested family parameters, not the separate 23-vertex counterexample in the notes. The construction satisfies Problem 4.6’s proposed conclusion by design.
