REPORT:

**No counterexample in the specified family.** All 13 face-valid unions for \(p=5\) have effective **full** numerators. For \(p=7\), none of the 988 unions within three orbit edits of the seed passes the face condition.

| Search | Tested | Face-valid | Negative sign multiplicity in \(\varphi_2\) | Both |
|---|---:|---:|---:|---:|
| \(p=5\), all unions | 256 | 13 | 32 | 0 |
| \(p=7\), 0 or 1 edit | 19 | 0 | 0 | 0 |
| \(p=7\), 2 edits | 153 | 0 | 5 | 0 |
| \(p=7\), 3 edits | 816 | 0 | 10 | 0 |

Every negative multiplicity in the table was exactly \(-1\). Encoding a binary vertex \(x\) by \(\sum_i 2^i x_i\), the decisive fixed-count rows are below. Triples are ordered as identity, nonidentity rotation, reflection.

| \(p\) | Orbit representatives in \(S\) | \(N_1\) | \(N_2\) | \(\varphi_2\) traces | Sign multiplicity |
|---|---|---|---|---|---:|
| 5 | \(0,1,5\) (seed) | \((13,3,5)\) | \((81,6,19)\) | \((11,1,5)\) | \(-1\) |
| 5 | \(0,1,3,5,31\) | \((19,4,7)\) | \((149,9,29)\) | \((37,2,9)\) | \(0\) |
| 7 | \(0,1,5,9,21\) (seed) | \((31,3,7)\) | \((349,6,37)\) | \((106,1,16)\) | \(0\) |

For the \(p=5\) seed, the weight \(w=(0,-1,1,1,-1)\), with zero weight on the last coordinate, exposes exactly the square with vertex codes \(4,5,8,9\). Its maximum is \(1\), versus \(0\) at both apices. The reflection \(i\mapsto-i\) exchanges coordinates 2 and 3, while the entire square satisfies \(x_2+x_3=1\); hence it has no reflection-fixed lattice point. **The unique nearest full-dimensional repair** adds the adjacent-pair orbit \(3\) and the all-ones orbit \(31\). It passes every face, but the sign multiplicity becomes \((37+4\cdot2-5\cdot9)/10=0\) and stays zero in every degree.

The face screen used stabilizer-averaged exposing weights: constant weights for rotation-stable faces, and all faces of the reflection projection for reflection-stable faces. Counts used exact convex-hull membership, not integer decomposition: with \(H=\operatorname{conv}(S\cup\{\mathbf1/2\})\), the integer level \(z\) of \(mP\) is \((m-|z|)H+\max(0,z)\mathbf1\). For all 13 survivors, fixed counts through a determining set for each Ehrhart quasipolynomial gave the full numerator by exact polynomial division. Thus the orbit-edit hypothesis is exhausted in the requested ranges; the general corollary remains unresolved.
