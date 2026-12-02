REPORT:

**The tight-block hypothesis holds. The unrestricted maximum for the 13-gon is exactly 16,796.** This rules out a 16,797-member counterexample and extends the reported fixed-ear equality for \(n=10,11,12\). It does not settle the conjecture for all \(n\).

Of the 4,522 rotation orbits, 2,901 had singleton clique number greater than their fixed-ear contribution. Exactly 2,215,661 of the 8,908,971 pairs incident to a marked orbit were tight. A matching of 1,460 tight pairs covered every mark: 1,441 pairs covered two marks each, and 19 covered one each.

**Independent check.** For each final block \(B\), I counted the masks containing \(v_{12}v_1\) to obtain \(q(B)\), then searched directly for \(q(B)+1\) pairwise-intersecting masks, without rotation reduction. Branching on the first selected mask and retaining only later masks with nonzero bitwise intersection found no such clique in any block. The fixed-ear masks attain \(q(B)\) in every block.

| Block | Count | Verified clique number : number of blocks | Sum of maxima |
|---|---:|---|---:|
| Singleton | 1,602 | 2:199, 3:676, 4:525, 5:160, 6:42 | 5,578 |
| Pair | 1,460 | 5:28, 6:144, 7:330, 8:806, 9:64, 10:88 | 11,218 |

Every intersecting family restricts to a clique in each block, whether or not the family is rotation-invariant. Its size is therefore at most \(5,578+11,218=16,796\), attained by the fixed-ear star.

**Matched orbit indices.** The full pair list is the `base64(zlib(pair bytes))` payload in sandbox output 1. Its decoded, decompressed form is 1,460 sorted little-endian `uint16` pairs, SHA-256 `01c19222f29d6298e750c4ae39667205cb13507ad21bf95e25210ca74b6a36a1`. To regenerate it without the payload, number chords lexicographically from bit 0 and index orbits from 0 by increasing least integer mask. In the tight-pair graph above, compute degrees once. Order vertices marked first, then by increasing degree, then by index. Visit unmatched marked vertices in that order and take the first unmatched neighbor in the same order. No repair step is needed.
