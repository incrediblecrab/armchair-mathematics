REPORT:
No counterexample exists among the tested anchors. At both \(n=83\) and \(n=97\), every weight-3 or weight-4 necklace has a true predecessor and successor in \(D_n\) whose **first-occurrence word** differs from its own in exactly one bit. This verifies the stronger claim on all 120,974 tested sides.

| \(n\) | Necklaces retained at weights 2, 3, 4, 5 | Anchor sides tested | Distinct consecutive pairs certified | Mismatches |
|---:|---|---:|---:|---:|
| 83 | 41, 1,107, 22,140, 349,812 | 46,494 | 44,361 | 0 |
| 97 | 48, 1,520, 35,720, 664,392 | 74,480 | 71,535 | 0 |

Every projected pair tested was also consecutive in the **full** order. Rank differences of one needed no gap check; for differences from 2 through 64, every interior rank was tested for rotation minimality. For the remaining 26 gaps, an exact cyclic prefix-avoidance automaton found no interior canonical rank. The largest certified gap was at \(n=97\), from rank \(36893488143124135934\) to \(36893488151714070529\): none of the \(8{,}589{,}934{,}594\) interior ranks was canonical, yet the endpoint Gray words XOR to \(2^{65}\).

Every weight-3 successor and every weight-4 predecessor was just one rank away. Even the much larger gaps on the other sides produced no failure. The proposed sparse-anchor hypothesis is ruled out at these two lengths; the unrestricted conjecture remains open.
