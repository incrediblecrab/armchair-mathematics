REPORT:

Both extra patterns are **UNSAT**. Every sequence in the tested family has \(N_{15}>0\). The group is \(G=(\mathbb F_3^8/W)\oplus C_3\cong C_3^7\), so \(D(G)=15\), \(k_0=5\), and the tested length \(29=15+D(G)-1\) is exactly the required threshold.

| Five extras | Unordered profiles surviving \(w=0\) | Ordered orbit representatives | Sign/shear encodings tested | Surviving \(w(x,y)=y\) |
|---|---:|---:|---:|---:|
| \(0^5\) | 8 | 298 | 686,592 | 0 |
| \(0^4 1\) | 1 | 1 | 2,304 | 0 |

The initial pruning is exact: two disjoint zero-sum triples force a 15-term zero-sum. Lifting the remaining 23 terms to \(G\oplus C_9\) with length coordinate \(1\) gives a zero-sum of length 9 or 18, since \(D(G\oplus C_9)=23\). In the 18-term case, lifting any 17 of those terms to \(G\oplus C_3\) splits the 18 into two nonempty zero-sums of lengths divisible by 3. The larger has length 9, 12, or 15; the reserved triples fill the gap.

After pruning, the zero-word computation left only the coordinate-size patterns \((3,3,3,3,3,3,3,3)\) and \((2,3,3,3,3,3,3,4)\). For every remaining ordered representative, the search restored all \(2^8\) sign choices and all nine relevant tag shifts: local shifts \(h_i\) change a selection for \(w(x,y)=ax+by\) by \(\sum_i h_iw_i=aA+bB\). **The first nonzero word already eliminated every remaining encoding** by supplying a private-zero selection whose length and tag could be completed by the extras.

There is no candidate counterexample. This rules out the specified family, not the conjecture for unrestricted sequences.
