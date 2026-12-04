REPORT:

**No counterexample was found.** Exhaustive search rules out every single-stellation marking on every disk obtained by deleting one vertex from a 4-connected sphere triangulation of order 16, 17, or 18. A counterexample from this construction would need a parent of order at least 19. This favors Conjecture 1.4 but does not prove it.

| Parent order | Parent graphs | Deletion orbits | Cores skipped by a proper witness | Eligible \(U\)-orbits on remaining cores | \(U\)-orbits requiring a nonproper coloring |
|---:|---:|---:|---:|---:|---:|
| 16 | 30,926 | 479,023 | 428,674 | 134,571,066 | 7,952,861 |
| 17 | 158,428 | 2,653,971 | 2,429,089 | 1,117,829,403 | 67,955,292 |
| 18 | 836,749 | 14,944,468 | 13,909,470 | 9,460,701,348 | 609,871,463 |

All **685,779,616** orbits for which proper core colorings failed admitted a nonproper witness. The search enumerated complements of \(U\) as unions of bounded triangles and applied the specified two-neighbors-in-\(U\) filter. It required rainbow colors only on faces disjoint from \(U\) and tested the original open neighborhoods at vertices of \(U\). Giving each center its face’s missing fourth color also certifies every sparser marking with the same untouched set: each touched corner still sees three colors on one retained stellated face.

**Rebuildable positive certificate.** Take graph6 parent `Q|eKKE@_M?gBTD[?b_OKC?kcB_G`, delete vertex 7 (zero-based), and stellate the 21 bounded faces disjoint from \(U=\{6,8,17\}\). No proper core coloring extends validly, but exactly **67,968** labeled core colorings do. One is `01213220230300010` in increasing surviving vertex order. Giving each center the missing color yields a 38-vertex graph in which **36 vertices see three colors and two see four**.
