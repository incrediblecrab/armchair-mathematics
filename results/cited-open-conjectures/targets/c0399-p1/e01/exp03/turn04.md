REPORT:

**No counterexample exists in the specified rank-5–8 search.** The enumeration found respectively **4, 1, 0, 1** connected non-Cartesian pairs with at least three symmetrizer levels, up to simultaneous vertex relabeling with edge colors fixed. In every surviving pair, **each vertex alternates red and blue for every generic labeling**. Thus \(R_i=h_\Gamma\) individually: the deviation sum is zero at every symmetrizer level, not just after weighting.

The finite-Dynkin, commutation, common-symmetrizer, and strict subadditivity checks were made before replay. I used the full \(h_\Gamma+h_\Delta\) rounds, not the first return of an individual labeling. There were **416,635 tie-free integer replays** across the six pairs. An exact linear-map check then covered all **36 generic chambers** and verified full-period state return on each.

Here are all six pairs and a replay certificate for each. An edge `ijab` means \(M_{ij}=a,\ M_{ji}=b\), with zero-based vertices and all unlisted entries zero. The bipartition side containing vertex 0 mutates first. Use \(\lambda=(-1,-1,0,\ldots,0)\) except at rank 8, where \(\lambda=(0,-1,-1,0,0,0,0,0)\). In every row \(h=h_\Gamma=h_\Delta\), the signed gaps in round \(j\) are \((-1)^{j-1}g_1\), and the state after round \(2h\) is exactly \(\lambda\).

| \(n,h\) | \(\Gamma\) edges | \(\Delta\) edges | First-round gaps \(g_1\), in vertex order | Total reds |
|---|---|---|---|---:|
| 5, 6 | `0111 1221 3431` | `0411 1313 2412` | \((-1,1,-2,1,-1)\) | 30 |
| 5, 6 | `0111 1221 3431` | `0311 1431 2312` | \((-1,1,-2,-1,3)\) | 30 |
| 5, 6 | `0111 1212 3431` | `0411 1313 2421` | \((-1,1,-1,1,-1)\) | 30 |
| 5, 6 | `0111 1212 3431` | `0311 1431 2321` | \((-1,1,-1,-1,3)\) | 30 |
| 6, 6 | `0111 1221 3411 4512` | `0411 1311 1512 2412` | \((-1,1,-2,1,-1,1)\) | 36 |
| 8, 8 | `0111 1211 2321 4511 5611 6712` | `0511 1411 1611 2511 2712 3612` | \((-1,1,-1,2,1,-1,1,-1)\) | 64 |

**Why the bounded search is conclusive here:** Set \(H=(\Gamma-\Delta)^T\) and \(m(x)=\max(\Gamma^Tx,\Delta^Tx)\) componentwise. For each listed pair I verified \(Hm(x)=0\) identically: group the unordered pairs of column forms that agree up to positive scaling; each group’s vector of scales, zero off the group, lies in \(\ker H\). By (2.2), mutating one bipartition side therefore negates \(Hx\) on the opposite side and leaves it unchanged on the mutated side. Between successive mutations of any vertex its comparison gap negates exactly once. This rules out the proposed transfer among root-length classes for these ranks; it does not settle the conjecture outside the enumerated family.
