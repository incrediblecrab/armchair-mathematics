REPORT:
No counterexample was found. All 9,384 minors in the prescribed scan had strictly positive coefficients, including all 9,326 with gapped columns. Gaps are ruled out as a source of counterexamples in this range; the result supports Conjecture 8.1 but does not prove it.

| Rank | Minors | Gapped | Coefficients checked through \(\lfloor S/2\rfloor\) | Smallest mixed coefficient |
|---:|---:|---:|---:|---:|
| 2 | 136 | 120 | 1,260 | 3 |
| 3 | 680 | 665 | 9,692 | 42 |
| 4 | 2,380 | 2,366 | 47,012 | 3,360 |
| 5 | 6,188 | 6,175 | 159,348 | 3,490,560 |

The scan used exact integer last-row expansion from (8.4) and verified coefficient symmetry for every minor, so the 217,312 checked coefficients cover both halves. For example, \(I=(0,1)\), \(J=(0,2)\) gives \(c_0c_3-c_1c_2=4a^3+19a^2b+19ab^2+4b^3\).

By the Littlewood–Richardson reduction, the scan also excludes **arbitrary** rank-\(r\) minors with \(\max I+\max J\le 16+(r-1)\): every consecutive-row minor in their nonnegative expansion has largest column at most \(16\).
