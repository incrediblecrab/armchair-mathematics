REPORT:

No counterexample. In ordinary affine \(\widetilde C_2\) through \(\ell(w)=30\), **not one old detector disappeared** at any of the 726 zero-defect starts with an old detector, even before requiring \(B(x)=1\). The proposed erasure mechanism is ruled out for the tested tops and coranks.

| Final corank | Starts \(x\le v\) | \(q_v(x)=0\) with old detector | Also \(B(x)=1\) | All old detectors erased | Positive above \(x\) after \(B(x)=1\) | Gained an additional detector |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 17,369 | 96 | 36 | 0 | 36 | 0 |
| 6 | 19,769 | 212 | 54 | 0 | 54 | 18 |
| 7 | 20,769 | 220 | 38 | 0 | 38 | 18 |
| 8 | 20,713 | 198 | 30 | 0 | 30 | 10 |

All 158 starts with \(B(x)=1\) had a positive **non-neighbor** above them, but every old detector remained visible. Across all 416 old-detector incidences at these starts, the exact pair was \((q_v(u),B(u))=(1,1)\), never the required \((1,0)\). No start reached the replacement stage. Instead, 46 gained additional detectors while retaining the old ones; every additional detector was a previously regular neighbor in \(I_v\), not a newly admitted vertex.

For example, take \(v=\texttt{babcbabcbabc}\), \(s=\texttt{b}\), \(w=vs\), and \(x=\texttt{bacbacb}\). Here \(d_v(x)=12\) and \(d_w(x)=13=\ell(w)\). The complete final upward star shows both ways a detector can remain visible or appear:

| Neighbor \(u\) | \(d_v(u)\) | \(d_w(u)\) |
|---|---:|---:|
| `abacbacb` | 12 | 14 |
| `babcbacb` | 13 | 14 |
| `bacbabcb` | 13 | 14 |
| `bacbacba` | 12 | 13 |
| `bacbacbc` | 12 | 14 |
| `cbacbacb` | outside \(I_v\) | 13 |

The enumeration used all 680 one-right-descent tops: 175 ending uniquely in \(a\), 330 in \(b\), and 175 in \(c\). Bruhat ideals were computed by subwords. Single-letter deletions, retaining nonreduced products, gave exactly the same reflection edges as direct affine-mirror multiplication throughout the 1,241-element length ball. The result supports lookup in this bounded test; it does not settle the unbounded statement.
