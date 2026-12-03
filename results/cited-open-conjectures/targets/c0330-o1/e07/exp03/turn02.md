REPORT:

**No large exchange was wrongly discarded.** For \((k,m,d)=(7,17,11)\), the exact maxima of the relaxed paired-record bound are **114** at \(p=9\) and **119** at \(p=10\). A counterexample needs \(D\ge \binom{17}{2}-\operatorname{sat}(17,P_7)+1=121\), so both exchanges are excluded.

For each \(p\), I tested all \(2^{15}\) chord subsets against all \(2^7\) placements of path positions in \(X\): 4,194,304 records. Numbering the path positions \(1,\ldots,7\), these records attain the stated bounds when paired with themselves:

| \(p\) | Path positions in \(X\) | Selected chords | \((a,b,g)\) | Bound |
|---:|---|---|---|---:|
| 9 | \(1,2,3\) | All except \((1,3)\) | \((14,3,76)\) | 114 |
| 10 | \(1,2\) | All | \((15,6,93)\) | 119 |

Across **all 133 positive exchange sizes** in the 15 table rows and the separate \((6,14,10)\) regression row, no unlisted \(p\) reached its screening threshold. The regression retained exactly \(p=1,2,3,7,8\).

The omission hypothesis is dead **for this bound**. For equal \(b\), a pair’s score is at most the average of its two individual scores \(2a-b+g\), and pairing a record with itself attains its individual score. Adding an allowed chord increases \(2a\) by two: a chord inside \(T\) costs one in \(b\); any other chord costs at most one in \(g\) per endpoint in \(X\). Thus omitting a chord can tie the full template, as at \(p=9\), but cannot improve the maximum. No candidate counterexample emerged; this does not prove the conjecture.
