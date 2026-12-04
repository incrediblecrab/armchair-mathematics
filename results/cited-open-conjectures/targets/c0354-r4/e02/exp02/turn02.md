REPORT:

**No counterexample.** At \((43,2,6)\), exactly one of the 972 tested rule pairs attained the product benchmark \(M=625{,}555{,}670{,}952\): require at least 5 ones in the first 8 coordinates and at least 20 zeros in the last 34. Coordinate 9 is free, giving \(2B(8,3)B(34,14)=M\).

| Witnesses allowed to vary, with no universal tested length on that side | Best cardinality | Deficit from \(M\) |
|---|---:|---:|
| Prefix only | 602,818,503,622 | 22,737,167,330 |
| Suffix only | 606,513,768,552 | 19,041,902,400 |
| Both | 583,776,601,222 | 41,779,069,730 |

**Certificate for the best family with both witnesses varying.** On the prefix list \((6,8,10,16)\), require at least two of \(6,8,10\) to pass. On the suffix list \((26,32,34,36,42)\), require either that \(34\) and at least one of \(26,32,36\) pass, or that all three of \(26,32,36\) pass. Any two accepted members share a passing length on each side. At a shared length \(\ell\), two counts of at least \((\ell+t)/2\) force at least \(t\) common positions: two common ones on the prefix and six common zeros on the suffix.

The exact rank-conditioned path histogram had 185 nonempty mask pairs of total weight \(2^{43}\). Summing it against all \(12\times81\) maximal intersecting rule pairs gave the maxima above. For the both-varying winner, every tested prefix was failed by at least 19,082,949,990 retained members, and every tested suffix by at least 4,730,897,600. Thus the witnesses genuinely vary, but doing so on both sides loses more sets than varying either side alone. This rules out the proposed mask construction, not a counterexample outside it.
