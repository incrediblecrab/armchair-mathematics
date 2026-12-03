I know of no pre-paper counterexample. There is a concrete negative result for the third hypothesis: **no trade adding at most three orbits can beat 650 if one addition is the proposed 24-set orbit.** This does not rule out trades that omit it.

**Matched triples \((13,2,3)\).** Use orbit–stabilizer and the classical bipartite assignment problem: matching the four rows of one representative to the four rows of another minimizes their common ones or, separately, their common zeros. For the proposed representative \((000,110,101,011;0)\), there is a direct deletion certificate. Consider the three product representatives
\[
(11a,101,000,100;b),\qquad (a,b)\in\{(0,0),(0,1),(1,0)\}.
\]
Each has three first-column ones and \(2+a+b\le3\) other ones. In the displayed alignment, each shares **exactly one** coordinate with the proposed representative. Their orbits are distinct, and each has weight \(4!=24\) because its four rows are distinct. By symmetry, adding the proposed orbit therefore forces at least 72 product sets out. Three added orbits can contribute at most 72 sets in total.

**Rank-dependent prefixes \((26,2,2)\).** Ahlswede and Khachatrian’s Complete Intersection Theorem (1997) supplies the relevant single-rank families, \(\{S:|S|=k,\ |S\cap[t+2i]|\ge t+i\}\), but it does not certify compatibility across ranks. For that test there is a shortcut: for two nonempty layers of ranks \(k,\ell\) with prefix quotas \((m,r),(m',s)\), the exact minimum common intersection is
\[
\max\{0,\ k+\ell-26,\ r+s-\max(m,m')\}.
\]
Indeed, if \(m\le m'\), the first set can occupy exactly \(\max(r,k+m'-26)\) positions in \([m']\). Choose the second set to meet its quota while avoiding the first wherever possible, then fill its remaining positions. Thus a single integer comparison per layer pair suffices, including self-pairs.

**Shared weighted votes \((35,2,16)\).** Classical threshold logic (e.g. Muroga, 1971) and subset-sum dynamic programming are the tools I would use. To check that a shared label of weight \(w\) actually matters to a vote of quota \(Q\), test whether the *other* weights attain a score in \([Q-w,Q-1]\); do this for both votes on the **same** label. An independent exact count is the sum of coefficients with \(u\)-degree at least \(Q_a\) and \(v\)-degree at least \(Q_b\) in
\[
\prod_{i=1}^{35}(u^{a_i}+v^{b_i}).
\]
Each factor records the choice to include or omit that coordinate, so this counts the joint family rather than its two marginals.

For all three comparisons, **Katona’s nonuniform intersection theorem** gives the all-split benchmark independently. On \(s\ge t\) coordinates, put \(d=s\) if \(s-t\) is even and \(d=s-1\) otherwise. The maximum \(t\)-intersecting count is \(K(s,t)=2^{s-d}\sum_{j=0}^{(d-t)/2}\binom dj\); complementation gives the same count for \(t\)-union. Maximizing \(K(s,p)K(n-s,q)\) gives the quoted benchmarks. It does not bound nonproduct families, so neither that theorem nor the orbit obstruction settles the conjecture.
