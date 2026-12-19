REPORT:
No counterexample in the specified band. For every \(48\le s\le56\) and odd \(s\le t\le 3s/2\), the full coefficient difference \(D=[x^t](P_{s-1}P_{s+1}-P_s^2)\) was strictly positive: **120 positive, 0 zero, 0 negative**. At each fixed \(s\), the shifted-to-unshifted ratio \(A/B\) decreased strictly with \(t\).

The unique minimum by exact rational comparison occurred at \((m,n,t)=(56,56,83)\), with \(A/B\approx1.0076685787\):
```text
A   = 1356533937245159000408054277187669020851580147148535800450209948804603673252
B   = 1346210416720177745260133967264829724985164041706589862984840897056024159546
A-B = 10323520524981255147920309922839295866416105441945937465369051748579513706
```

The RSK rows through size 57 were computed by single-box branching, summing squared tableau counts by first-row width. Every row summed to \(r!\), and every mirrored-pair sum agreed with direct ordered convolution. At the minimum, summing all 16 splits \((a,83-a)\) for \(26\le a\le41\) included the shifted-only split \((26,57)\). Exactly two splits had negative combined contributions: \((40,43)\) and \((41,42)\). Negative pairs occurred in 111 of the 120 cases, but never outweighed the gains. This rules out the proposed band as a source of counterexamples and supports, without proving, Conjecture 1.3.
