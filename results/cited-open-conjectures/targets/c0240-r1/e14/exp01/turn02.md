REPORT:

**No counterexample.** Every ten-point host \(D\subset\mathbb Z/29\) with maximum nonzero-shift overlap at least six has a binary rank certificate. Its exact optimum is **1,024**, so no compatibility-clique search was needed. Together with the established overlap-at-most-five bound, this settles every \(B\subset\mathbb Z/29\) with \(|B|=19\): the maximum density is \(1{,}024/2^{29}=2^{-19}\).

Scaling a qualifying shift to \(1\) leaves at most four cyclic runs. Enumerating those runs gave **7,894 affine classes**, representing **6,365,674 labeled hosts**. The class counts for maximum overlaps \(6,7,8,9\) were respectively \(6,977,873,43,1\). Solving the last-row equations succeeded within 12 trials for every representative. All **228,926** translated restrictions were independently checked to have rank ten.

For example, for \(D=\{0,1,3,5,6,7,8,9,10,16\}\), the ten row masks, with bit \(i\) denoting residue \(i\), were `362352234, 341439486, 512517128, 479190771, 298541415, 34048848, 128862277, 114091936, 459751794, 401316864`.

The rank check gives the upper bound directly: two distinct compatible omissions lie in a common translate of \(D\), so their nonempty symmetric difference has nonzero column XOR. Their ten-bit labels are therefore distinct. All \(2^{10}\) subsets of one host attain the bound. This confirms the tested hypothesis, not the conjecture in general.
