**I don’t know an explicit counterexample I can certify from memory.** The strongest simplification is for hypothesis 2: compatibility of two movable layers has an exact one-line test. For hypothesis 1, a classical min-cut construction accounts for shared deletions exactly.

**Product benchmark — Katona’s nonuniform intersection theorem (1964).** On \(m\ge t\) points, let \(s\) be the largest integer at most \(m\) with \(s\equiv t\pmod 2\). An extremal \(t\)-intersecting family takes at least \((s+t)/2\) points from a fixed \(s\)-set, leaving the remaining coordinate free if there is one. Its size is \(M(m,t)=2^{m-s}\sum_{j=0}^{(s-t)/2}\binom{s}{j}\). Complementation gives the union factor, so maximizing \(M(m,p)M(n-m,q)\) over feasible splits certifies the **best** product, not just the product used as a search seed.

1. **Shared deletions — maximum closure.** For outsider pool \(U\), put an arc of capacity \(w(u)\) from the source to each outsider \(u\), an infinite-capacity arc from \(u\) to each member of \(N(u)\), and an arc of capacity \(w(c)\) from each incumbent \(c\) to the sink. Then \(w(U)-\mathrm{mincut}=\max_{S\subseteq U}[w(S)-w(N(S))]\): a shared deletion is charged just once. This is the classical maximum-closure reduction (Picard, 1976). The result is an **upper bound** until outsider compatibility is checked. If the maximizing selection contains a conflicting pair, branch by excluding one endpoint or the other. A bound below 3 or 5, respectively, prunes the entire branch; a compatible selection reaching the target supplies the two replay lists \(S,N(S)\).

2. **Rank splices — Frankl’s threshold families.** The candidates \(\lvert A\cap[t+2i]\rvert\ge t+i\) from the Ahlswede–Khachatrian complete intersection theorem are useful single-rank seeds; that theorem does not optimize the splice. More directly, for two nonempty proposed layers \((k,m,b)\) and \((\ell,m',b')\), their exact minimum intersection is
   \[
   I=\max\{0,\ k+\ell-n,\ b+b'-\max(m,m')\}.
   \]
   To see attainability, take \(A\) as far right as its quota allows. Then \(\lvert A\cap[m']\rvert=\max\{0,k+m'-n,b-(m-m')_+\}\). Choosing \(B\) outside \(A\) wherever possible incurs only the larger of its global shortage and its prefix shortage. Since \(p,q>0\), the two layers are therefore compatible **if and only if**
   \[
   b+b'\ \ge\ \max(m,m')+\max\{p,k+\ell-n+q\}.
   \]
   This handles self-pairs too. Reserve the block-occupancy test for fixed layers not described by a single quota.

3. **Four triples — iterated thresholds and a clique bound.** The \((0,2,2,2)\) traces are the minimal members of “at least three triples each contain at least two points.” Their common intersection minimum is exactly 2: use different empty triples and different two-subsets in each shared triple. At rank six on twelve points, common omission equals intersection. Thus the whole trace cylinder is valid, but has only \(4\cdot3^3\cdot2^{12}=442{,}368\) members, below \(2{,}515{,}396\). For a rigorous exclusion test, force one such orbit at a specified \(Y\)-rank \(b\), then color its residual compatibility graph. A clique takes at most one orbit per color, so the sum of the **largest orbit weight per color**, plus the forced weight, is a checkable upper bound. Excluding the proposed construction requires a bound for every \(b=0,\ldots,12\), not just for the heaviest forced orbit.
