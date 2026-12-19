REPORT:

**No counterexample.** Every tested disk admits the required 4-coloring for **every** independent choice of tile orientation, positive path length, and triangle marks. The outer face was left unfilled.

| Disk | Ordered inclusion-minimal tile choices | SAT witnesses used to seed joins | Choices left uncovered |
|---|---:|---:|---:|
| 2×2 grid | 10,000 | 13 | 0 |
| Cube with one face outer | 537,824 | 28 | 0 |
| 2×3 grid | 1,960,000 | 89 | 0 |

The arbitrary-length result comes from an exact closure, not a length cutoff. In one orientation, paths of length at least two produced **71 distinct tables**; all 284 extensions by one of the four mark choices stayed in that set. After both orientations were included, only 14 inclusion-minimal tables were needed for a square without a degree-two skeleton corner, and 10 for each position of such a corner. **Every minimal table had a representative of length at most two.**

Each join matched named corner colors and used all four neighbor-color masks from **one** internal assignment per tile. At shared vertices the masks were unioned; at each degree-two skeleton corner the test used its actual degree after filling. SAT witnesses were checked directly on the assembled open neighborhoods without requiring properness or prescribing corner colors. Disk symmetries and successful joins then covered every ordered minimal choice.

This counterexample hypothesis is exhausted on these three skeletons. The computation does not settle Conjecture 1.4 for other near-triangulations.
