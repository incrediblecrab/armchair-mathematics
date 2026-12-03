REPORT:

**No counterexample was found. The nearest-neighbor construction is ruled out for every \(r=7+9h\), \(h\ge0\), for arbitrary site words and every appended \(w\).** At these ranks \(D(C_3^r)=2r+1=3k\), so a counterexample at the conjectured threshold would need \(N_{2r+1}=0\) at length \(4r+1\).

At rank seven, exact enumeration gave:

| Core family | Motifs tested | Cores with \(N_{15}=0\) |
|---|---:|---:|
| Nearest-neighbor \(ABCABCE\) | 1,679,616 | 73 |
| Range-two \(A^6E\), arbitrary \(A,E\) | 4,100,625 | 57 |
| Range-two \(ABCABCE\), positives of \(A,B,C\) twisting toward \(i+1\), negatives toward \(i+2\), arbitrary \(E\) | 94,478,400 | 9 |

Every zero-core entry was **pure**: its four terms at each site were \(v_i,v_i,-v_i,-v_i\). If the \(v_i\) are independent, two terms per site can realize every coefficient of \(v_i\) in \(\mathbf F_3\), hence can sum to \(-w\). If they are dependent, take a nonzero relation: realize one nonzero coefficient with three terms and every other coefficient with two. Thus a pure core never yields a counterexample after appending \(w\). For the 73 nearest-neighbor zero cores, the exact indexed repair counts across all \(w\) ranged from **12,489 to 73,392**.

The **all-ranks nearest-neighbor certificate** uses only the core when any site is nonpure. Rotate that site to the end. After \(i\) sites, retain the five Boolean carry relations for lengths \(2i+d\), \(-2\le d\le2\), discarding paths that leave this interval. Each transition enumerates all 16 indexed local subsets. The reachable state sets at prefix lengths 6 and 9 were identical, with 575 states, so the layers repeat every three sites thereafter. For **all \(575\times33=18{,}975\)** state/nonpure-final-letter pairs, the final \(d=1\) relation had a diagonal entry. This certifies a closed carry path of length \(2r+1\).

**Range two remains open beyond the tested rank-seven families.** The first rank-16 miss of the restricted insertion test was not a counterexample: its only twist adds \(e_{i+2}\) to one negative term at site \(i\). Take that term and one positive there, one positive and both negatives at \(i+2\), and an opposite-sign pair at every other site. This gives exactly \(2\cdot2\cdot4^{14}=1{,}073{,}741{,}824\) indexed 33-term zero sums of that form alone. Opposite triangular twists were not tested. The evidence rules out the nearest-neighbor hypothesis, not the conjecture.
