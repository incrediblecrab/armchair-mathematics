REPORT:
**No counterexample in the prescribed family.** I computed all 150 full transition polynomials for \(\mu=(m,m-1,\ldots,2,1^s)\), \(m\in\{5,6\}\), \(s\in\{4,8\}\), \(k\in\{2,5,9\}\), and \(\lambda=(n-b,b)\) with \(0\le b\le n/2\), \(n=|\mu|\). Across **120,908 nonzero coefficients**, none was negative. Every polynomial had gapless support and leading coefficient \(1\).

The computation used horizontal-strip branching on \(x+y+q(x+y)/(1-q)\), followed by triangular extraction in the monic two-variable Macdonald basis. All normalization divisions had zero remainder. Before the search, the computation matched the direct control \(C_{(3,1),(2,2)}=t^2+2t^3+2t^4+2t^5+2t^6+2t^7+t^8\) at \(k=2\), and all five one- or two-row source polynomials for the column target \((1^8)\) at \(k=2\).

For each fixed pair, the lowest occupied degree divided by \(k\) and its coefficient were unchanged across the three tested \(k\). For example, \(\lambda=(14,14)\), \(\mu=(6,5,4,3,2,1^8)\) had lowest term \(2t^{43k}\). At \(k=9\) its support was \([387,1736]\), its first three coefficients were \(2,47,571\), its last three were \(377,27,1\), and its interior coefficient at \(t^{1061}\) was exactly \(24830812229750746268213217914003685\).

This rules out the tested grid as a source of counterexamples and favors Conjecture 1.5 there; it does not prove general positivity or test the separate dual statement.
