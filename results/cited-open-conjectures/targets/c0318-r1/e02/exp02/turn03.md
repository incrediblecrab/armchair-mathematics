REPORT:
**No counterexample exists for any of the three tested rotations.** The exact maxima over rotation-invariant intersecting families are **28, 98, and 240**, all strictly below the corresponding fixed-ear stars.

| \(n\) | Rotation step | Internally intersecting orbits / all orbits | Exact maximum | Ear star |
|---:|---:|---:|---:|---:|
| 8 | 4 | 64 / 76 | 28 | 42 |
| 9 | 3 | 108 / 147 | 98 | 132 |
| 10 | 2 | 130 / 286 | 240 | 429 |

I enumerated full chord masks, discarded every orbit containing a disjoint pair, and joined two surviving orbits exactly when every cross-orbit pair shared a chord. A clique’s weight is the sum of its orbit sizes, so it counts distinct triangulations, not representatives.

**Upper certificates.** Number the internal chords lexicographically, starting at bit 0. Order surviving orbits by decreasing compatibility degree, breaking ties by increasing minimum chord mask. Form an independent class by scanning that order and taking each orbit adjacent to none already taken; remove the class and repeat. A clique takes at most one orbit per class. Summing the heaviest orbit in each class gave **34, 98, 240**, already ruling out all three counterexamples. For the octagon, exhaustive enumeration sharpened 34 to **28**: exactly 4 of the 490 maximal cliques had weight 28, and none had greater weight.

**Attainment.** In the nonagon and decagon, the proposed majority families attain 98 and 240: require two of the ears with tips \(0,3,6\), or three of the five even-tip ears, respectively. Thus allowing intersections on *any* chord gives no improvement over those constructions under the tested rotations. For an octagon maximizer, write \(ij\) for chord \(v_iv_j\). Take every triangulation containing one of
\[
\{06,24\},\quad \{02,04,24\},\quad \{02,06,26\},\quad \{02,06,46\},
\]
or its half-turn image. Expansion gave exactly 28 distinct triangulations, and every pair had nonzero bitwise intersection.

The short-orbit hypothesis is ruled out for these three parameters only; the unrestricted conjecture remains open.
