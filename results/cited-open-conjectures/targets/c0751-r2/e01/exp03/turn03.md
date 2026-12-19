REPORT:

**None of the 533,871 eligible orbit masks gives a planar all-even set.** Every mask already has an odd projection in the plane, and the same horizontal normal gives an odd plane direction for every spatial lift, regardless of height.

| \((p,g)\) | Eligible masks | Masks with \(\min_s(|I|-c_s)\ge8\) | All-even masks | Fewest odd sum classes among masks meeting the bound |
|---|---:|---:|---:|---:|
| \((37,10)\) | 2,003 | 1,976 | 0 | 4 |
| \((43,6)\) | 8,113 | 8,078 | 0 | 6 |
| \((61,13)\) | 523,755 | 523,690 | 0 | 6 |

Two exact enumerations agreed: cyclic integer convolution and direct unordered-pair counting. For the horizontal normal \(u_s=(\cos(\pi s/p),\sin(\pi s/p),0)\), two distinct vertices have equal dot products exactly when \(i+j\equiv s\pmod p\). These pairs are disjoint, so the paper’s projection count is exactly \(m_S(u_s)=|I|-c_s\).

For an explicit closest case at \(p=61\), take the union of the multiplication-by-13 orbits of \(1,3,7,8,9,11,18,22\). It has 24 vertices. At \(s=1\), the only colliding pairs are \(\{9,53\},\{11,51\},\{19,43\}\), giving **\(m_S(u_1)=24-3=21\)** for every lift.

The hypothesis is exhausted for these three families: no mask reached the rigidity or height-pencil stage. This rules out counterexamples from the specified search, not from Question 1.1 in general.
