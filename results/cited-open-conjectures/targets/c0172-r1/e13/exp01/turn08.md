REPORT:

No counterexample was found. **All 5,886 quadrilateral-port theta instances failed the simultaneous-flip test, yet every one had an unrestricted four-color map.** Their exact labeled counts ranged from **88,107,744 to 745,533,931,080**. Flip failure alone looks unpromising as a way to select counterexamples.

| Disk–mask family | Records tested | Flip-certified | Failed flip test, exact count positive |
|---|---:|---:|---:|
| Small theta cores, with zero or one interior leaf | 4,225 | 3,786 | 439 |
| Stratified exterior-strip sample, varying rim contact and leaves | 504 | 501 | 3 |
| Paired triangular fans, varying both rim lengths and twig depths | 528 | 0 | 528 |
| Paired quadrilateral ports, varying leaf placement, fillings and masks | 5,886 | 0 | 5,886 |

The sharpest distinction was a 13-vertex graph with **zero proper solutions but exactly 679,776 unrestricted solutions**. To rebuild it, take outer rim `(0,3,4,1)` and these bounded faces in order:
```
(0,1,5) (0,7,5) (1,2,6) (1,5,6) (2,0,7) (2,6,7) (5,6,7) (0,2,8)
(0,10,8) (2,1,9) (2,8,9) (1,4,10) (1,9,10) (4,3,10) (3,0,10) (8,9,10)
```
Center faces **6 and 15** (zero-based), adding vertices 11 and 12 respectively. `2301101221000` is a witness in vertex order 0–12. Independent exhaustive enumeration fixed `(5,6,7)` to colors `(0,1,2)` and found **28,324** valid assignments, none proper. The normalization is exact: vertex 11 forces those three corners to differ, giving \(24\cdot28{,}324=679{,}776\) labeled maps.

The paired triangular fans also explain why increasing rim length did not help. In each sector, color the two terminals flanking the twig 0 and 1, and the terminal bordering the rim path 2. Give both hubs, the common middle vertex, every twig vertex and both face centers color 3. On each rim path use colors \(\{0,1,3\}\), requiring positions at distance two to differ. The two parity classes are paths; if both hubs lie on one parity path, its length is at least two, so it admits a walk from 3 back to 3 in \(K_3\). Each internal rim vertex then sees color 2 and two distinct path-neighbor colors. This works for **arbitrary twig depths and independently chosen rim paths with at least two internal vertices each**, not just the 528 tested pairs.

The evidence favors Conjecture 1.4 on these families; it does not settle the general case.
