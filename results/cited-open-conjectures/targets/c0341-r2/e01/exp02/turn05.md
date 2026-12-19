REPORT:

**No counterexample for \(t=2,3,4\).** The largest fractional chromatic number among the tested repairs was \(27/11=5/2-1/22\). Nonuniform weights improved on the uniform bound in 2,428 of 2,697 repairs, but never beat the best minimum-size repair at the same \(t\).

There was one seed up to isomorphism at each \(t\). The table counts inclusion-minimal edge sets hitting **every** 5-cycle, including nonfacial ones. The last five columns give the number of repairs with each exact \(\chi_f\); counts are before symmetry reduction.

| \(t\) | Minimal repairs | Skipped: girth \(\ge7\) | \(12/5\) | \(29/12\) | \(17/7\) | \(22/9\) | \(27/11\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 109 | 40 | 48 | 0 | 21 | 0 | 0 |
| 3 | 519 | 104 | 268 | 0 | 104 | 43 | 0 |
| 4 | 2,469 | 256 | 1,228 | 36 | 648 | 216 | 85 |

For all 207 retained representatives, an integer-weight maximum independent-set computation matched an exact rational coloring certificate. The oracle allowed **both** endpoints of a lengthened edge to be selected. Every size-\(t+1\) repair attained its optimum with uniform weights: \(17/7,\ 22/9,\ 27/11\), respectively.

**Closest example.** Start with \(C_5=(0,1,2,3,4,0)\). Replace vertices \(0,2,5,8\) in order, retaining the replaced vertex’s label for \(a\) and assigning the next three labels to \(b,c,d\). Lengthen the oriented edges \((0,13),(2,16),(3,4),(5,6),(8,9)\) in that order, assigning consecutive new labels along each path. The result has girth 4 and odd girth 7. Unit weights give \(W=27\) and exact maximum \(M=11\), so \(2W=54\), one short of \(5M=55\). For the matching upper certificate, give each vertex 11 consecutive colors modulo 27, starting at these residues in vertex order:
```
0 11 22 8 14 15 9 25 7 13 24 26 10 21 23 12 1 16 5 6 17 19 3 4 20 18 2
```

This rules out **all** selective lengthenings of these three seeds, not just minimal ones: the 400 skipped repairs satisfy Theorem 2, and any further lengthening maps homomorphically back to the minimal repair by folding each added three-edge path onto its edge. The weighted-obstruction hypothesis is therefore exhausted for the requested parameters; the general conjecture remains undecided.
