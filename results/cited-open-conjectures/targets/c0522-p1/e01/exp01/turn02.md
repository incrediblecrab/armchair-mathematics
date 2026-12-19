REPORT:

**The \(k=4,\ n=16\) hypothesis is ruled out.** Exactly 1,716 of the 1,886 deletion graphs tested up to relabeling and side exchange gave a 4-extendable graph. None was minimal: deleting a fixed edge \(xy\) between the two triangles preserved 4-extendability in every one.

The enumeration was exhaustive for this pattern. The triangle vertices already have degree 10, so deletions are confined to the ten vertices of the two five-sets, with at most two deletions per vertex. Enumerating their two-colored paths, cycles, and isolates gave 3,540 representatives with sides distinguished, or 1,886 allowing side exchange.

The exact certificate is the count of perfect matchings avoiding \(xy\). For each 8-set \(S\) containing \(x,y\), subset DP computed this as \(p(S)-p(S\setminus\{x,y\})\). Across all representatives, **5,639,281** pairs \((G,S)\) admitted a perfect matching of \(G[S]\) using \(xy\). Every such pair admitted **at least two** perfect matchings avoiding \(xy\), and the minimum was exactly two. Thus deleting \(xy\) destroyed no 8-set’s matchability. A perfect matching of the full graph also survived in every representative.

This excludes the proposed obstruction pattern, not counterexamples to the conjecture in general.
