I don’t know a pre-paper counterexample to Conjecture 3.15. The strongest lead is **an exact reduction to 39 utility types per agent for \(m=5\), including ties**. This settles the size of the search, not its outcome.

1. **Five items: use the mid-hyperplane arrangement.** Kamiya, Orlik, Takemura and Terao’s *Arrangements and ranking patterns* studies the relevant hyperplanes \(x_i+x_j=x_k+x_l\). Here there is a small explicit specialization. Write \(p,q,r,s>0\) for the four successive utility gaps in descending rank order. The five undetermined pair-sum comparisons have signs given by
   \[
   p-r,\qquad p-(r+s),\qquad p-s,\qquad (p+q)-s,\qquad q-s.
   \]
   Fix \(s=4\) by scaling. Within each of \(p<s,\ p=s,\ p>s\), the order of the comparison thresholds on each positive axis is fixed, so one may take \(p=2,4,6\), respectively. The table gives the thresholds at which to split each axis; count both the open intervals **and the threshold points**.

   | \(p\) | Thresholds for \(q\) | Thresholds for \(r\) | Sign patterns |
   |---:|---|---|---:|
   | 2 | 2, 4 | 2 | \(5\cdot3=15\) |
   | 4 | 4 | 4 | \(3\cdot3=9\) |
   | 6 | 4 | 2, 6 | \(3\cdot5=15\) |

   Every cell has an integer representative with \(1\le q,r\le7\). Set the bottom utility to zero and reconstruct the rest from the gaps. This gives all \(39\) types without an LP. Since agent 1 compares complements of pairs and agent 2 compares pairs, the types determine every payoff comparison at every report. After fixing agent 1’s truthful order, the exact search has \(120\cdot39^2=182{,}520\) starting cases.

2. **Lifting the four-item construction: target both shortest projected paths.** Bouveret and Lang’s *Manipulating picking sequences* is relevant prior work on strategic reports, but an unrestricted manipulation is not an adjacent-best-response certificate. The useful combinatorial tool is the reduced-word description of permutations by adjacent transpositions, as in Björner and Brenti’s *Combinatorics of Coxeter Groups*. There are exactly two shortest projected routes: \(bcd\to cbd\to cdb\to dcb\) and \(bcd\to bdc\to dbc\to dcb\). Interleaved items can affect payoffs even on steps that leave this projection unchanged. Use the two routes to **prioritize**, not prune: a legal lift can take a detour, and a repeated projection is not a repeated bid vector.

3. **Staggered families: check exactly where a distance increase can pay.** Levine and Stange’s *How to make the most of a shared meal: plan the last bite first* gives a related source of two-ranking families via alternating deletion of least-liked remaining items. Its strategic picking game is different; its equilibrium result does not transfer. For the proposed family, a direct RR filter is sharper: suppose the mover changes \(xy\) to \(yx\) while the opponent ranks \(x\) above \(y\), increasing Kendall distance. At the first pick where the traces differ, the mover takes \(x\) originally and \(y\) after the swap. **The opponent must take \(x\) on the very next pick in the swapped trace for the move to be profitable.** Otherwise the opponent takes some \(z\) preferred to \(x\), hence also to \(y\), and takes that same \(z\) in the original trace. The mover then takes the other member of \(\{x,y\}\), leaving identical bundles so far and identical remaining items. This filter can discard edges, not certify them: for each surviving candidate, the chosen payoff must still exceed staying and equal the maximum over all adjacent swaps. A DFS back edge in that verified graph, reached from truth, is the certificate; a distance increase alone is not.
