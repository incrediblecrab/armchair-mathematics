REPORT:

**No counterexample occurs for the four rootings of \(P_7\), at any bridge length \(d\ge2\).** More generally, the same sieve excluded all **377,283,177** nontrivial switch comparisons with equal half-orders \(h\le17\). This rules out that family, not a counterexample to Conjecture 2.11 elsewhere.

Label the four rootings of \(P_7\) by their root’s distance \(0,1,2,3\) from the nearer endpoint. Write \(I=01|23\), \(II=02|13\), and \(III=03|12\) for the three ways to pair them at the hubs. For each comparison I computed \(N=D_{15}G\), where \(D_h=\prod_{j=1}^h(1-q^j)\), by edge inclusion–exclusion over all \(2^{14}\) edge subsets of each half-tree. These are the **complete cyclotomic factors** of the resulting integer polynomials:

| Difference | \(\deg N\) | Lowest term | Cyclotomic part of \(N\) |
|---|---:|---:|---|
| \(I-II\) | 102 | \(-q^6\) | \(\Phi_1^5\Phi_2^2\Phi_3^2\Phi_7\Phi_{13}\Phi_{14}\Phi_{15}\) |
| \(I-III\) | 102 | \(-4q^{11}\) | \(\Phi_1^5\Phi_2^3\Phi_7\Phi_{13}\Phi_{14}\Phi_{15}\) |
| \(II-III\) | 101 | \(q^6\) | \(\Phi_1^6\Phi_2^2\Phi_5\Phi_7\Phi_{12}\Phi_{13}\Phi_{14}\Phi_{15}\) |

**Why this excludes infinitely many lengths:** Set \(r=h+d-1\). The full tree has \(r+h<2r\) vertices, so at a primitive \(r\)-th root \(\zeta\), only an edge subset with a component of size exactly \(r\) can contribute to \((1-q^r)S_T\). Such a component containing both hubs cancels in the switch difference: it contains the whole bridge, and its contribution depends only on the pooled limbs. A component containing just one hub must take that entire half and every internal bridge vertex, leaving the opposite half as its complement. Thus the scaled difference is exactly \((-1)^{r-1}G(\zeta)\). Since \(D_h(\zeta)\ne0\), equality requires \(\Phi_r\mid N\). No row has a factor with \(r>15\). Allowing repeated \(P_7\) rootings gave 21 comparisons in total, again with no surviving length.

For the broader check, I used all rooted limb types with \(|A|=|D|=k\), \(|B|=|C|=\ell\), and \(h=k+\ell+1\le17\). Since \(\deg(D_hG)\le\binom h2\le136\), only indices with \(\varphi(r)\le136\) need testing; these satisfy \(r\le595\). Across 22,142,879 equal-limb-size and 355,140,298 mixed-limb-size comparisons, 927 switch/index tests vanished at the first finite-field primitive root. **Every one was nonzero at a primitive root of the same order in a second field.** Those nonzero residues certify nondivisibility exactly. No bridge length survived to require a full-tree numerator comparison.
