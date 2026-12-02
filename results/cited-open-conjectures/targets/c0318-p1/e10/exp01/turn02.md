REPORT:
**The 15-gon partition hypothesis is false.** Orbit 9,598 is not tight as a singleton and has **no tight partner** among the other 49,535 orbits. This rules out every proposed singleton-and-pair partition, not just the greedy matching. It is not a counterexample to Kalai’s conjecture.

To rebuild the obstruction, start with the fan at \(v_0\). Replace \((0,4)\) and \((0,8)\) by \((3,5)\) and \((7,9)\), respectively, and take all 15 rotations. Call this orbit \(A\). Its fixed-ear contribution is \(q_A=4\), but its clique number is 7: rotations \(0,2,4,6,8,10,12\) pairwise share a chord, and consecutive rotations are disjoint, so no eight can be chosen.

For every other orbit \(B\), I computed the exact excess \(\omega(A\cup B)-(4+q_B)\) in the nonzero-AND graph:

| Excess | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Partner orbits | 2,853 | 12,257 | 17,196 | 11,170 | 4,925 | 1,112 | 22 |

**Certificate replay:** Number chords lexicographically from bit 0 and sort orbits by least integer mask; \(A\)'s least mask is `0x200000000800000fbb`. For each \(B\ne A\) in that order, concatenate \(A\) then \(B\), each starting at its least mask and rotating by \(+1\). Take the lexicographically first increasing tuple of \(5+q_B\) positions whose masks have pairwise nonzero AND. I found and directly checked such a tuple for **every** \(B\). Encoding each tuple as a little-endian 32-bit position mask gives concatenated SHA-256 `3d0f3aec4d908685357ac443548c6bdecf87877c98ab9abcc18bd6e257232b1f`.

The fan had 561 tight partners; this modified fan had none. The unrestricted 15-gon maximum remains unresolved by this test.
