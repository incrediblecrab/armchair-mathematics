REPORT:

No counterexample exists in the proposed two-half family. Every colouring of \([28]\) with no red increasing four-vertex path in either consecutive half contains a red \(\mathrm{MC}_6\) or a blue \(\mathrm{AP}_6\), using path order \(1,6,2,5,3,4\).

The exact search covered all **\(158^2=24{,}964\) ordered rank-word pairs**, leaving internal rank-increasing edges free. Fixing the noncritical cut edges red loses no avoider: a red \(\mathrm{MC}_6\) must use a rank-\(1,2,3\) triple in each half, so its cut edges have types \((3,1)\) and \((1,3)\).

The initial lazy search was inconclusive. The decisive constraint was that red reachability in each half has width at most five: six incomparable vertices would form a blue clique. A cover of 14 vertices by five chains of length at most three therefore contains at least four disjoint red triples. With this constraint, all nine rank-multiplicity cases were UNSAT. An independent checker verified **27,025 reverse-unit-propagation additions**, reaching the empty clause in every case. Certificate manifest SHA-256: `8a2352b7176786381ea60c30ee385e0dfe8de495ec0114fb7632184be482b42e`.

This rules out the hypothesis, not an unrestricted 28-vertex avoider. Any such avoider must contain a red increasing four-vertex path in at least one half.
