REPORT:

**No counterexample from the single-switch hypothesis.** At \(t=3,9,15\), neither an outer center nor an inner center admits a valid coloring at weight \(6t+2\) (respectively \(20,56,92\)). Rotations cover every center of each type, including those on the other bipartition side.

All six triangle graphs were non-3-colorable. The following certificates verify that result without trusting the SAT solver. Each mask selects empty vertices by index (bit \(i\) selects index \(i\)). The symmetric difference of the open neighborhoods of the selected vertices is exactly the singleton in the last column.

| \(t\) | Center \(y\) | Selected \(u\)-mask (hex) | Selected \(v\)-mask (hex) | Singleton |
|---:|:---|---:|---:|:---|
| 3 | \(u_0\) | `8828` | `15454` | \(u_4\) |
| 3 | \(v_0\) | `15454` | `20282` | \(v_4\) |
| 9 | \(u_0\) | `228a20028a28` | `545150045544` | \(u_{10}\) |
| 9 | \(v_0\) | `14004514400514` | `2200a8a2a008aa` | \(u_3\) |
| 15 | \(u_0\) | `8a28a28800028a28a28` | `15145145400045155144` | \(u_{16}\) |
| 15 | \(v_0\) | `14500004514514400014514` | `2288000a8a28a2a000228aa` | \(u_3\) |

Encode the three colors as `01`, `10`, `11`. Every empty vertex must see all three, so its neighborhood colors XOR to `00`. XOR those equations over the selected empty vertices: all terms cancel except the listed singleton. That vertex is in the forced colored support, yet its color must be `00`, a contradiction.

For **each** center type, the number of colored vertices forced to `00` was \(2,14,26\) at \(t=3,9,15\), respectively. This rules out the mechanism on all three tested graphs. It is consistent with the conjectured lower bound but does not exclude other supports or settle other \(t\).
