REPORT:

**No counterexample exists at \(n=31\).** For every \(B\subseteq\mathbb Z/31\mathbb Z\), the maximum family size is exactly \(2^{31-|B|}\), attained by all sets containing \(B\). No triple pin survived the initial filters, so neither omitted-point branching nor the second-minimum-signature split was needed. No case with minimum signature size \(r\ge4\) remained either.

The enumeration covered **1,155,735 affine representatives** with \(|B|\le15\); complements cover the remaining sizes. At each size \(k\), the orbit sizes summed to \(\binom{31}{k}\).

| Certificate | Representatives |
|---|---:|
| Trivial case or exact mean bound | 1,149,923 |
| Cyclic binary basis | 1,439 |
| Unrestricted binary basis | 4,373 |
| Unresolved | 0 |

For each of the 5,812 basis certificates, rank was verified on **all 31 translates**. Thus two distinct sets in the same row-space coset differ somewhere on every translate of \(B\); their intersection cannot contain one. At most one member per coset gives the star bound. The orthogonal code certifies the complement. In particular, all 187 five-point representatives closed by basis certificates alone.

For the mean filter, the exact quantity was \(H=\sum_{t\ne0}2^{-| (B+t)\setminus B|}\), which is unchanged by complementing \(B\). In a fixed star, the fraction of sets with at least \(r\) witnesses is at most \(H/(r-1)\). A minimum signature of size \(r\) covers the family by \(r\) stars, so \(3H\le2\) closes every \(r\ge3\). A singleton signature forces a star; a two-witness signature is covered by the two-star bound.

This settles the stated hypothesis at modulus 31, not the conjecture for arbitrary moduli.
