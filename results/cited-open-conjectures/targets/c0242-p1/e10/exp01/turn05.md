REPORT:

**No counterexample exists at \(n=8199\).** The unrestricted search was exhausted: the two constant profiles are the only ones with degree at most \(8195\). Thus \(\Delta(8199)\le 3\). This settles the tested size, not the universal conjecture.

After normalizing \(F(0)=0\), the stride tests for orders \(8196,8197,8198,8199\) admitted respectively \(46,16,2,32\) Boolean masks per shift. I retained these constraints at every legal shift and joined the two ternary prefixes \(F(k)-F(n-k)\) and \(F(k)+F(n-k)-1\) on complementary nonzero positions. This permits all four Boolean pairs; it imposes neither reflection nor a jump bound. The sieve exhausted all 463 primes from \(8191\) down to \(4111\). The joined frontier peaked at 111 prefixes at \(p=4831\). At \(p=4111\), only the all-zero prefix remained: \(F(k)=F(8199-k)=0\) for \(0\le k\le4088\).

The stride tests then forced weights \(4098\) through \(4101\) to zero. The remaining supports were exactly the \(2^{18}=262144\) subsets of \([4089,4097]\cup[4102,4110]\). For each support \(A\), I computed all four integer differences
\[
S_h=\sum_{k\in A}(-1)^{k-h}\binom{8196}{k-h},\qquad h=0,1,2,3.
\]
The empty support gave \((0,0,0,0)\). **Every one of the 262143 nonempty supports had all four differences nonzero.** Undoing normalization adds only the all-one profile to the solutions.
