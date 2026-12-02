REPORT:

**Excluded:** No strongly 3-connected digraph with \((|X|,|Y|,z,h,t)=(7,8,0,11,3)\) has all eleven heavy arcs critical. The same holds for the reversed profile. This rules out the proposed counterexample family, not all digraphs of order 15 or the general \(k\ge3\) analogue.

| Exact search stage | Color-preserving forest orbits |
|---|---:|
| All 11-edge forests on \(8+7\) vertices, including isolates | 2,760 |
| Pass the heavy-degree bounds | 2,466 |
| Every heavy arc has a witness when tested separately | 56 |
| All eleven have witnesses compatible with one realization | **0** |

The orbit weights sum to **73,006,381,056** labelled forests, independently confirmed by a labelled-tree recurrence. The exclusion did not require the component-charge bound: all 56 individual-witness survivors were tested, not just the 17 passing that bound.

The decisive obstruction was **compatibility**. Each critical heavy arc needs a cut with a pure \(Y\) tail side or a pure \(X\) head side. For each such subset, the search enumerated its allowed boundary choices. It then intersected the resulting interior-arc restrictions, using integral flow to enforce the degree sums on the *same* interior matrices. This allowed every choice of matched endpoints and exceptional \(X\) vertex. The joint search visited **157 states**; every terminal state had an uncovered arc with no feasible witness. No interior pair survived to require interface pairing or the 121 connectivity checks.

SHA-256 manifests: forest enumeration `23e282c6e5718954a5dc5a46208ac666383aa240ad3b1ab57327f0062861d52a`; joint refutations `f22265fc88ce751d86646eecbf2ae1ab6b1c3222e27c647a1730e025bef75b72`.
