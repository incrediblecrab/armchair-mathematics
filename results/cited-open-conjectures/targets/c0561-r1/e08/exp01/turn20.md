REPORT:

**No counterexample was found.** The charging hypothesis remains promising but unresolved. The exact universal bounds obtained were \(D(H)\ge18b(H)\) and \(D(H)\ge14t(H)\). The first certifies the required inequality for \(a\le18\); the second certifies it for \(a\ge28\). That ten-unit gap is a gap between proofs, not a conflict between antichains.

The certificates used all 16,353 six-point antichains up to relabeling, lifted exact fibers one coordinate at a time, and enforced consistency of shared five-point faces. After integer verification, the lower bounds were \(D-18b\ge-111/10^7\) and \(D-14t\ge-312511/1250000\). Both left sides are integers, so both are nonnegative.

Across all 429,891 profiles screened for the seven three-block partitions of nine, the exact minima were \(D/b=252/5\) and \(D/t=168/5\), with zero denominators excluded. Thus **every \(a\in[42/5,42]\) passed that screen**. The two minima have explicit witnesses:

| Nine-point antichain \(H\) | \(\lvert H\rvert\) | \((h_0,h_1,h_2,h_3,h_4)\) | \(D\) | \(b\) | \(t\) |
|---|---:|---|---:|---:|---:|
| \(\binom{[8]}5\ \cup\ \{\{9\}\cup T:T\in\binom{[8]}3\}\) | 112 | \((1,9,36,84,126)\) | 3528 | 70 | 0 |
| \(\binom{[9]}4\setminus\{\{1,2,3,4\}\}\) | 125 | \((1,9,36,84,125)\) | 168 | 0 | 5 |

The second witness rules out every \(a<42/5\): its five marks are exactly the four-sets disjoint from the deleted set. A separate exact search allowing off-layer members verified \(D\ge(168/5)t\) whenever every component of missing four-sets has size at most 18, with two holes adjacent when they share three points.

**Consequence for the conjecture:** the eleven-point transfer now pays \(2(18)+2(14)=64\) of the required 84 per common shattered four-set. This leaves rank-six weight \(42-\binom94(64/252)=10\), improving the \(d=6\) upper bound to \(\binom n6+10\). At \((n,d)=(15,6)\), a counterexample would therefore have to have **5,006–5,015 members**; none was constructed.
