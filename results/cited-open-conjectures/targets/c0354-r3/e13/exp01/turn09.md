REPORT:
No counterexample exists at slack \(H=n-p-q=13\). For every \(p,q\ge2\) tested by the exhaustive reduction, the unrestricted maximum cardinality equals the best product cardinality
\[
P=2\max_{0\le i\le6} S(p+2i,i)\,S(q+12-2i,6-i).
\]
The case \(\min(p,q)=1\) is already covered by the paper. This supports the conjecture but does not settle it at other slacks.

**Pinned families.** After the large-parameter cutoff and interior-weight filter, 559,395 oriented single-pin cases remained. Interior weight plus pin weight ruled out a strict gain in 372,580; the proposed rankwise shell bound ruled it out in all remaining 186,815. The 14 possible pins formed a path under compatibility. Each adjacent pair either forced a free-bit product or had an overlap bound that could not beat both adjacent products.

**No-pin families.** The raw interior weight exceeded \(P\) for 7,622 parameter pairs. Integer-weighted conflict-clique covers reduced these to 101, then direct covers to five. Branching closed all five. Their no-pin bounds were sharp: deleting the boundary profiles from an optimal split attained each bound, with minimum intersection \(p\) and minimum common omissions \(q\) verified over every profile pair, including diagonals.

| \((p,q)\) | Exact no-pin maximum | Best product \(P\) |
|---|---:|---:|
| \((2,2)\) | 17,298 | 17,298 |
| \((2,3)\) | 24,728 | 24,728 |
| \((2,4)\) | 34,934 | 34,936 |
| \((3,3)\) | 33,798 | 33,800 |
| \((2,10)\) | 219,692 | 220,112 |

The closest cases are genuine ties. At \((n,p,q)=(17,2,2)\), take at least five of the first eight coordinates and at most three of the last eight, leaving coordinate 9 free. This gives exactly \(2\cdot93^2=17,298\) members without a pin. The shell hypothesis succeeded as an upper bound; neither pinned nor pin-free families can give a strict gain at this slack.
