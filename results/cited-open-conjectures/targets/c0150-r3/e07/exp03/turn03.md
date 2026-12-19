REPORT:

**No counterexample occurs in the proposed family for \(L=2,3,4,5\).** Nine seven-vertex cores satisfy the degree bound. Their 810 length assignments give 351 nonisomorphic trees per order: the degree-four vertices recover the core and its edge lengths. Each ordinary modular point, on its own, distinguished all **245,700 same-order pairs**, including pairs from different cores.

Write \(S_T=\operatorname{ps}(X_T)\) and \(\Delta(q)=\prod_{T<T'}(S_T(q)-S_{T'}(q))^2\), with the product over all 351 representatives at one order. The exact certificates are:

| \(L\) | Order | \(\Delta(3)\bmod 998244353\) | \(\Delta(7)\bmod 167772161\) |
|---:|---:|---:|---:|
| 2 | 51 | 305371448 | 51943725 |
| 3 | 73 | 127893286 | 28123083 |
| 4 | 95 | 328305646 | 143036823 |
| 5 | 117 | 798224689 | 16045978 |

These values used the rooted proper-coloring recurrence \(F_v=z\prod_w(\mathcal L(F_w)-F_w)\), with \(\mathcal L(z^k)=(1-q^k)^{-1}\) and \(S_T=\mathcal L(F_{\rm root})\). Every denominator was invertible, so each nonzero product certifies inequality of the stable specializations, not just of finite-color truncations.

**The predicted pole agreement is real.** Writing \(r=n-s\), all pairs matched through \(s=3L\). At \(s=3L+1\) the residues split exactly by core leaf count, leaving 22,149 tied pairs at each order. Two near misses attained the longest agreements below. For each, equality at every earlier \(s\) was certified by counting omitted-forest types with multiplicity, not inferred from modular ties.

- **Longest overall:** Use a path core. In path order, add offsets \((2,0,0,1,2,1)\) or \((1,2,0,1,0,2)\) to the six base lengths \(L\). The first separating pole was \(r=12L+4\) for each tested \(L\). At \(s=10L+3\), the second tree has one extra omitted forest: a three-vertex chain with links stretched to lengths \(L,L+2\) and respectively \(3,2,3\) pendant paths of length \(L\). At \(L=5\), the normalized difference \((1-q^{64})(S_1-S_2)\) at \(q=83325321\) was \(58031932\bmod 100000193\).
- **Longest across different cores:** Take ordered core edge lists \((01,05,12,13,14,56)\) and \((01,04,06,12,13,45)\), where \(ab=\{a,b\}\). Use offsets \((0,1,0,1,2,2)\) on both. The first separating pole was \(r=13L+3\) for each tested \(L\). At \(L=5\), the normalized difference at the primitive order-68 point \(q=26996861\) was \(28690756\bmod 100000393\).

Thus long pendant paths delay the first separating pole substantially, but they do not produce equality at any tested parameter. Conjecture 2.11 remains open.
