REPORT:

**No counterexample.** Across all 171,226 eligible graphs obtained by splitting one, two, or three distinct weight-one terminals with connector lengths in \(\{1,3,5\}\), the exact maximum was \(\chi_f=30/13\). This equals the unsplit reference value and falls \(1/39\) short of \(7/3\). The split hypothesis is ruled out for this family, even with arbitrary vertex weights; the general conjecture remains unresolved.

All **1,125** prescribed two-split graphs with both connectors of length 5 had odd girth exactly 9. With \(W=40\), exhaustive maximization over the \(2^{14}\) terminal masks gave \(A=18\) in 40 cases and \(A=19\) in 1,085; a win required \(A\le17\). Exact fractional pricing also showed that the 40 fixed-weight near misses were *not* the strongest graphs: their maximum was \(23/10\), while 28 graphs with \(A=19\) attained \(30/13\).

| Splits | Profiles tested | Odd girth \(\ge9\) | Minimal eligible profiles exactly priced | Maximum \(\chi_f\) | Best fixed-weight \(3W-7A\) |
|---:|---:|---:|---:|---:|---:|
| 1 | 150 | 98 | 50 | \(30/13\) | \(-5\) |
| 2 | 10,125 | 4,932 | 1,125 | \(30/13\) | \(-2\) |
| 3 | 405,000 | 166,196 | 15,228 | \(30/13\) | \(-6\) |

For a fixed split topology, lengthening a connector by two preserves any \((a:b)\)-coloring by inserting a two-step backtrack. Thus the coordinatewise minimal eligible profiles suffice for the upper bounds. Each reported optimum on a minimal profile was verified with matching rational primal and dual terminal-mask certificates, not a floating-point tolerance.

**Rebuildable maximizer.** In the specified \(k=3\) reference, move the paths from terminal 1 toward \(\{0,5\}\) to new terminal 12, and those from terminal 2 toward \(\{3,9\}\) to new terminal 13. Join \(1\) to \(12\) and \(2\) to \(13\) by private length-5 paths. The resulting planar graph has 88 vertices, 106 edges, and odd girth 9.

For the lower certificate, give weight one to the original terminals except 0 and 3, and to the interiors of original paths numbered \(5,17,24,25,29\); give everything else weight zero. Exact terminal-mask maximization gives \(W=30,\ A=13\), attained at mask 146. For the matching upper certificate, the following hexadecimal masks assign 13 of 30 colors to each terminal, in order \(0,\ldots,13\):

```text
3ff000e  3c600fe  3c700de  3c0700cf  3c006df  3c006ef  3c38f900
3c01ef1  3c00ff01 3ff000e  3c001ff0  3c3fe000 3f007f   1fff
```

For endpoint overlap \(r\), every even path of length \(2q\) satisfied \(13-r\le4q\), and every odd path of length \(2q+1\) satisfied \(r\le4q\). These terminal sets were extended along every private path and checked disjoint on every edge, giving an actual \((30:13)\)-coloring.
