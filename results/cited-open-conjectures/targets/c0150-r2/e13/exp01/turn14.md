REPORT:

**No two nonisomorphic 31-vertex trees have the same stable principal specialization.** The exhaustive search covered all **40,330,829,030** isomorphism classes across 5,096 limb-size profiles. Each tree occurred once: its unique centroid determines an unordered collection of rooted limbs, each of order at most 15, totaling 30 vertices.

Modulo \(998244353\), the common denominator satisfied \((D_{31}(3),D_{31}(9))=(16468105,704855173)\), so a difference at either evaluation certifies inequality. Across all profiles, **814,719,897,438** unordered pairs tied at \(q=3\); only **794** also tied at \(q=9\). Exact proper-coloring counts separated all 794:

| First differing weight | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Pairs | 8 | 26 | 102 | 219 | 279 | 132 | 26 | 2 |

One of the two pairs requiring weight 16 had centroid-limb encodings `(1070625160, 16773120, 12, 2)` and `(1061851616, 63768, 3864, 2)`. Read each integer in binary from left to right: `1` opens a vertex, `0` closes it; attach each limb root to a common centroid. The limb orders are respectively \((15,12,2,1)\) and \((15,8,6,1)\), so the trees are nonisomorphic. Their residue vectors both equal \((473258356,197457069)\). Both series vanish through weight 14 and have coefficient 4 at weight 15, but at weight 16 the exact counts are **115 versus 120**.

This rules out the order-31 counterexample hypothesis. Together with the reported searches through order 30, it raises the minimum possible counterexample order to **32**; it does not prove Conjecture 2.11 in general.
