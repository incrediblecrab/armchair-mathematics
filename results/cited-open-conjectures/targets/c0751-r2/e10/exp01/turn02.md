REPORT:
No counterexample exists in the tested range. For every \(12\le n\le16\), every integral phase up to cyclic relabeling, and every 12-site subset, **every real affine chart containing the subset has an odd plane direction**. This excludes 7,934 labeled subset–phase instances, not arbitrary 12-point sets.

| \(n\) | Subset–phase instances | Candidate subset–chart pairs, by increasing \(c\) | Minimum singly determined directions among candidates, by \(c\) |
|---:|---:|---:|---:|
| 12 | 4 | 16, 17, 33, 29 | 41, 44, 6, 42 |
| 13 | 13 | 269 | 6 |
| 14 | 182 | 2,538, 2,612 | 6, 42 |
| 15 | 455 | 12,061 | 6 |
| 16 | 7,280 | 65,335, 56,740, 172,190, 78,894 | 6, 42, 6, 42 |

**Why the chart search is exhaustive.** No three sites are collinear, so a secant direction containing \(k\) pairs has \(12-k\) occupied parallel lines. All-evenness requires every \(k\) to be even. For any plane normal, let \(r\) range over the occupancies of its parallel planes. Then \(\sum\binom r2\) is even by secant parity, and \(\sum(r-1)=12-m_S\) must also be even. Since \(r\le4\), the two summands differ in parity exactly at \(r=3,4\). Thus every spanned plane needs a distinct parallel spanned mate. I fixed two spanned planes sharing two sites and enumerated their mates. The two intersection lines with their respective mates must lie at infinity; they cannot coincide because their common line would contain the shared sites. When coplanar, they determine the unique candidate chart.

**Exactness and rejection.** In coordinates \(V(t)=[1,t,t^2,t^3+\zeta_n^c/t]\), I tested incidences at every primitive \(n\)-th root modulo the splitting prime \(p=1{,}000{,}119{,}121\). After clearing denominators nonzero at every such root, the tested numerators had all conjugates bounded in magnitude by \(98{,}304<p\). Vanishing at every root implies divisibility by \(p\) in \(\mathbb Z[\zeta_n]\); the norm bound then forces exact vanishing.

Across **390,734** candidate subset–chart pairs, counted with symmetry weights and transported anchor choices, every one had at least six singly determined secant directions. For any such direction \(d\), a generic \(u\perp d\) ties exactly one pair, giving **\(m_S(u)=11\)** directly from the definition. No chart survived to the cross-product-normal test. The hypothesis is therefore ruled out for \(12\le n\le16\); larger \(n\) and Question 1.1 remain open.
