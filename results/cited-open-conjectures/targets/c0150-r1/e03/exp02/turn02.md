REPORT:

**No counterexample survived.** Among 45,756 unordered bin triples, there were 48,454 pairs of distinct triples with the same pooled limb inventory. Every pair had identical multisets of one-source contributions, yet the **full stable principal specializations differed for every pair** at \(q=3\) modulo \(998244353\).

| Bin mass \(m\) | Tree order | Bin triples | Inventories with multiple triples | Within-inventory pairs | Pairs tied at \(q=3\) | Product of squared differences mod \(998244353\) |
|---:|---:|---:|---:|---:|---:|---:|
| 7 | 25 | 1,330 | 150 | 190 | 0 | 730,684,699 |
| 8 | 28 | 8,436 | 2,441 | 4,270 | 0 | 2,469,628 |
| 9 | 31 | 35,990 | 10,506 | 43,994 | 0 | 888,824,445 |

The full evaluation used \(B_T(z)=z\prod_U(S_U-B_U(z))\) over child branches and \(S_T=\sum_{j\ge1}[z^j]B_T(z)/(1-q^j)\). Every denominator through \(j=31\) was invertible, so each nonzero difference proves inequality of the stable specializations. The one-source comparison was exact before modular evaluation: for every possible source, I computed its multiset of rooted subtree sizes, then compared the multisets of these signatures across each regrouping.

For a concrete order-25 pair, let \(A\) be a rooted edge, \(B\) and \(C\) the three-vertex path rooted at its middle and end respectively, and \(D\) the four-vertex star rooted at its center. Attach three bin parents to a hub and give them limbs \(AAB\mid AAB\mid CD\) versus \(AAB\mid AAC\mid BD\). The hub is the unique centroid, so the different bin triples are nonisomorphic. Their full residues are **361,708,853** and **536,621,905**, respectively, despite matching one-source contributions.

Thus colorings with multiple sources distinguish every proposed regrouping for \(m=7,8,9\). This rules out the tested construction at those parameters, not Conjecture 2.11 in general.
