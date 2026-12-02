REPORT:
**The \(5,6,7\) cyclic-block construction cannot yield a counterexample.** Among all strongly 3-connected digraphs in this family with no \((3,3)\) vertex, the exact minimum is **12 noncritical internal arcs**. All nine interface arcs are critical. The 18,000 thinning runs reached 13; exact optimization established and attained 12.

The table gives the minimum number of noncritical internal arcs per block, by overlap between its three incoming and three outgoing ports. I used exhaustive enumeration for size 5 and exact SAT bounds with directly checked witnesses for sizes 6 and 7.

| Block size | Overlap 0 | Overlap 1 | Overlap 2 | Overlap 3 |
|---:|---:|---:|---:|---:|
| 5 | impossible | 5 | 5 | 5 |
| 6 | 3 | 4 | 4 | 5 |
| 7 | 4 | 4 | 5 | 5 |

**Why the minima add:** Write \(P_B^+\) for the outgoing ports of block \(B\) and \(P_B^-\) for its incoming ports. The exact connectivity test is that every nonempty \(U\subseteq B\), in every block and both directions, satisfies
\[
|N^\pm_{D[B]}(U)|+|U\cap P_B^\pm|\ge3.
\]
If this fails, deleting the indicated neighbors, including the matched external endpoints, separates \(U\). Conversely, after deleting \(S\) with \(|S|\le2\), any surviving vertex in \(B\) can reach internally at least \(3-|S\cap B|\) outgoing ports. Any target in the next block \(C\) is internally reachable from at least \(3-|S\cap C|\) incoming ports. At least one matching arc joins these sets, so every survivor reaches every survivor in the next block and hence around the cycle. Deleting an internal arc therefore requires retesting only its own block, for connectivity **alone**. The global minimum is \(5+3+4=12\), independent of the matching permutations.

An attaining graph has vertices \(0,\ldots,17\) in consecutive blocks. Its outgoing adjacency masks, with bit \(v\) denoting an arc to \(v\), are:
`[262, 521, 1051, 22, 15, 17600, 33440, 65888, 1568, 1408, 832, 143361, 141320, 202768, 167936, 83968, 57344, 114688]`.

Direct reachability checks passed all **172** vertex-deletion sets of size at most two. The graph has no \((3,3)\) vertex, but only **52 of its 64 arcs** are critical. This rules out the tested family, not counterexamples to the higher-\(k\) analogue in general.
