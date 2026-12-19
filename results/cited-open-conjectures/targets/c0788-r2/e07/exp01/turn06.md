REPORT:

No counterexample exists at \(n=14\). The exact sieve excluded every 29-point set in \(C_{14}^2\). Two full rows at heights 0 and 1 give a 28-point set with no 14-point zero sum: a mixed selection has nonzero height sum, and either full row has horizontal sum 7. Thus the computation gives **\(g(C_{14}\oplus C_{14})=29\)**. It does not settle the conjecture for every \(n\).

The height search covered 38,779 affine modulo-7 profiles. The opposite-parity-pair bound retained 228,972,404 of 301,987,414 parity splits before quotienting by the remaining symmetries. Exact scoring left **1,295,789 negative and two zero** affine height profiles. Keeping equality matters: the 24 direction scores sum to \(336N\), so \(N=0\) requires a *nonpositive* score, not necessarily a negative one.

All 1,295,791 profiles were excluded before individual horizontal lifts were needed. For each row size and selection size, enumerating all \(2^{14}\) possible horizontal row masks gave exact minimum restricted-sumset sizes modulo 7 and 14. For height-cancelling selections, these bounds and Kneser’s theorem forced the horizontal sumset, if it avoided zero, to be the entire odd coset. Every partially selected row would then have to contain only one horizontal parity, since exchanging two points of opposite parity changes the sum parity. In **1,195,006** profiles this forced a row of at least eight points into seven positions. In the remaining **100,785**, the forced odd-sum equations were inconsistent over \(\mathbb F_2\).

The minimum direction score was \(-181{,}078{,}856\), attained by the two full rows plus \((0,2)\). Its exact cardinality-and-coordinate DP count was **\(N=91\)**, not zero: choosing the two omitted points in row 1 uniquely determines the required point in row 0.
