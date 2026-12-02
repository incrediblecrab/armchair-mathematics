REPORT:
**No counterexample.** Across all spiral lengths 4–36, 627 of 660 cuts gave reduced upper covers, representing 429 distinct tops. The proposed mechanism failed at its necessary step: **every vertex \(r\in I_{w_0}\) gained at least one reflection neighbor**. Thus \(q_{w_1}(r)=q_{w_0}(r)+A(r)-1\ge q_{w_0}(r)\). No old positive witness was neutralized.

The 3,702 lifted zero sources gave 96,314 source–cut trials, counting repeated tops by cut. In 85,874 trials the source became positive. In 3,016 it stayed zero and retained an old eligible positive neighbor. In the remaining 7,424, **every vertex in \([x,w_1]\) had zero defect**. Degrees were computed by deleting each letter of a reduced word for every vertex, retaining nonreduced deletion products so that no reflection jump was omitted. Positivity was propagated down the full interval independently of eligibility.

**Exact near miss.** Take \(w_0=c(abc)^3d\), \(w_1=cd(abc)^3d\), and \(x=acd\). Here \(\ell(w_1)=d_{w_1}(x)=12\). The excluded neighbor \(z=acbd\) has degree 13 and only right descent \(d\). Positions \(1,2,4\) of \(z\) spell \(x\), and positions \(6,8,10,12\) of \(w_1\) spell \(z\). The complete eligible upward list, independently checked by left reflections, is:

| Endpoint | Length jump | Full degree |
|---|---:|---:|
| `abcd` | 1 | 12 |
| `bacd` | 1 | 12 |
| `cacd` | 1 | 12 |
| `dacd` | 1 | 12 |
| `cbcacd` | 3 | 13 |
| `abcabcbd` | 5 | 12 |

Every eligible cover misses the positivity, but the reflection \(cbc\) sends \(x\) to the eligible degree-13 witness. The insertion hypothesis is ruled out for the tested family and range; the general assertion is not proved.
