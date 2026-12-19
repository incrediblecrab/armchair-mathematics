REPORT:

No counterexample was found. For every \(273\le t\le613\), with \(n=30t+4\), the search excluded **every** admissible even period \(\sqrt n\le m\le n/2\) and every choice of three even and three odd offsets. That covers **1,113,870** \((n,m)\) pairs and **206,677,465,710,560,155,757,350** offset choices. None matched both integer coordinates.

For \(273\le t\le320\), the stronger result is that **the \(C_h\) triple sums alone never matched**, at any admissible period. Thus every profile in this part of the family has degree exactly \(n\): its zeroth alternating binomial moment is \(2(-1)^h\) times the nonzero difference of those sums.

The exclusion used exact integer triple-sum comparisons and necessary moment congruences. In particular, for a prime \(p>n/2\) with \(s=n-p\ge0\), Lucas’s theorem and reflection \(F(k)=F(n-k)\) reduce each centered moment of order \(d=0,2\) modulo \(p\) to
\[
2\sum_{k=0}^{s}(-1)^k\binom{s}{k}(2k-s)^dF(k).
\]
A nonzero residue rules out deficit four; a zero residue was never counted as an integer match. The odd centered moments vanish automatically by reflection.

The six-pair construction is therefore ruled out throughout the tested range \(8194\le n=30t+4\le18394\). It looks unpromising beyond that range, but this finite exclusion does not prove Conjecture 1.1.
