REPORT:
**No counterexample. Each of the 15 rank-five truncations has exactly one labelled rank-six erection: the original binary matroid.** Thus H1 is exhausted for these seeds. Changing the hyperplanes while preserving the lower flats is impossible, rather than merely insufficient to break real-rootedness.

The obstruction is visible from circuits of size at most five. Across the 15 seeds, closing each of the 12,254 independent five-sets under these circuits recovered its entire binary hyperplane. Closing each of the 7,250 independent six-sets recovered the ground set. In every case at most two simultaneous closure rounds sufficed. Consequently, a proper spanning 4-closed block cannot have binary rank six; if it has binary rank five, it must equal the hyperplane spanned by any basis it contains. The resulting 542 hyperplanes, counted across seeds, were all forced in their respective exact covers.

The table gives the exact \((A,B,C)\) for each pair of added edges, where \(G(t)=A+Bt+Ct^2\) and \(H^*(x)=(1+x)^5G(x/(1+x)^2)\). Flag counts and minimum-label chain counts independently gave the same 14 distinct triples.

| First edge \ second edge | 14 | 25 | 35 | 46 | 56 |
|---|---|---|---|---|---|
| 03 | (52,1294,2157) | (80,1911,3103) | (80,1903,3079) | (66,1591,2603) | (106,2502,3961) |
| 14 | — | (72,1780,2954) | (72,1761,2910) | (54,1357,2278) | (90,2185,3561) |
| 25 | — | — | (84,2012,3275) | (92,2214,3623) | (102,2411,3869) |
| 35 | — | — | — | (92,2181,3532) | (116,2692,4271) |
| 46 | — | — | — | — | (92,2181,3532) |

**Exact root certificate:** The largest rational-LP optimum of \(81G(-1/9)=81A-9B+C\) was \(-5277\), attained at `03/14`. Since \(A,C>0\), every \(G\) has one root below \(-1/9\) and one strictly between \(-1/9\) and zero. Each lifts to two distinct negative reciprocal roots of \(H^*\); the fifth root is \(-1\). The discriminants range from \(1{,}225{,}780\) at `03/14` to \(5{,}265{,}120\) at `35/56`. These seeds support Conjecture 7.3 but do not settle it.
