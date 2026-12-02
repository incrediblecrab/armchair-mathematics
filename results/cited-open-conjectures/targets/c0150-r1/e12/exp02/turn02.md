REPORT:
**No counterexample exists in the specified two-copy join search.** Across all 32,072 nonisomorphic hosts \(H\) of orders 12–16, every one of the 53,584,986 comparisons using four distinct vertex orbits separated at \(q=3\) modulo \(998244353\). No tie required retesting at \(q=9\).

| Host order | Hosts | Four-orbit comparisons | Ties at \(q=3\) |
|---:|---:|---:|---:|
| 12 | 551 | 252,252 | 0 |
| 13 | 1,301 | 921,216 | 0 |
| 14 | 3,159 | 3,221,829 | 0 |
| 15 | 7,741 | 11,185,815 | 0 |
| 16 | 19,320 | 38,003,874 | 0 |

I grouped attachment sites by canonical rooted-tree code and computed \(G_{ij}=L(B_iB_j)\) from the root-color recurrence. The join at \(i,j\) has stable specialization \(S_H^2-G_{ij}\), since \(G_{ij}\) counts exactly the forbidden equal-color assignments at the joining edge. All denominators \(1-3^a\) for \(1\le a\le32\) are nonzero modulo the prime, so **unequal residues prove unequal stable specializations**, without a truncation assumption. For example, on the path labeled \(0,\ldots,11\) consecutively, \(G_{01}=625923870\) and \(G_{23}=403789998\) modulo the prime.

This rules out the proposed construction for every specified host, giving joined trees of orders 24, 26, 28, 30 and 32. It does not settle larger hosts or Conjecture 2.11 in general.
