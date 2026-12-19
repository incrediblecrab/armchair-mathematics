REPORT:
**The cyclic-lift hypothesis is excluded for \(d=3,4\).** Across all 28 choices of light fiber pair and shift, 986,508 labeled realizations were strongly 3-connected. In every one, deleting **any single heavy arc** preserved strong 3-connectivity. Thus every wiring attained zero protected heavy orbits, and none attained one, two, or three.

Each entry below is **strongly 3-connected / degree-feasible**, per shift. The counts were identical for every shift at fixed \(d,i,j\).

| Light matching | \(d=3\) | \(d=4\) |
|---|---:|---:|
| \(X_1\to Y_1\) | 1,512 / 1,512 | 60,480 / 70,380 |
| \(X_1\to Y_2\) | 1,764 / 1,764 | 63,504 / 76,176 |
| \(X_2\to Y_1\) | 1,296 / 1,296 | 57,600 / 65,025 |
| \(X_2\to Y_2\) | 1,512 / 1,512 | 60,480 / 70,380 |
| **Total over all shifts** | **18,252 / 18,252** | **968,256 / 1,127,844** |

The enumeration tested every degree-feasible internal orbit selection against unrestricted ordered cuts after two vertex deletions. A cut with no forward arc rejects strong 3-connectivity; in a strongly 3-connected realization, a cut with a heavy arc as its sole forward arc certifies that arc is critical. Testing exactly two deletions also detects failures after fewer: retain an unreachable ordered pair and delete extra vertices away from its endpoints.

This gives no counterexample. It rules out this family at orders 12 and 16, not the general \(k=3\) analogue; it does not test the quoted \(k=2\) theorem.
