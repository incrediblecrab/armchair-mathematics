REPORT:
Every length-68 sequence on eleven distinct points of \(C_9^4\) has a 36-term zero sum. Thus a counterexample at \((q,r,k)=(9,4,4)\) would need **at least twelve distinct points and no nine-term zero sum**. This supports Conjecture 1.1 without settling it.

The census found 670 affine orbits of eleven-point caps. After the prior profile exclusions, the exact results were:

| Active residues, doubled residues | Placements or extensions tested | Twelve-token misses | Carrier deficit placements tested on misses | Smallest certified lower bound on \(N_{36}\) among misses |
|---|---:|---:|---:|---:|
| (8,8) | 33 | 1 | 36 | 288 |
| (9,7) | 3,276 | 16 | 720 | 864 |
| (10,6) | 56,070 | 94 | 5,170 | 3,960 |
| (11,5) | 309,540 | 60 | 3,960 | 12,096 |
| (11,6) | 3,345 singleton extensions of the 94 parent misses | 0 | — | — |

**All 171 twelve-token misses were certified for every lift.** Each had \(W=16\), leaving 20 ungrouped copies, just two short of two per support point. Choosing one carrier per active residue therefore loses at most two copies from its two-per-carrier capacities. Testing exactly two losses suffices by monotonicity. Every one of the 9,886 deficit placements admitted six remaining indices of residue sum zero, and every miss attained all 81 residues as ten-token sums. Thus if the six lifted terms sum to \(3u\), ten disjoint whole tokens of residue sum \(-u\) complete a 36-term zero sum.

As an unrestricted indexed-DP control, take the points `0000, 1000, 0100, 1100, 0010, 1010, 0110, 0001, 1001, 2102, 2012` in coordinate order, with multiplicities `8, 5, 8, 5, 8, 5, 6, 5, 8, 5, 5`. This is a twelve-token miss, but its exact count is **\(N_{36}=148{,}605{,}506{,}014{,}305\)**.
