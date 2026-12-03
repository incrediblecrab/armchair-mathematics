REPORT:
**No counterexample at \(n=8196\).** All four stride branches were exhausted. The only Boolean profiles with all four order-8193 differences zero are the two constants, so \(\Delta(8196)\le 3\). This rules out the proposed counterexample at this size, not at every \(n\).

Of the 729 stride tuples, exactly `000000`, `011211`, `102220`, and `122001` passed modulo 683; their unreduced sums were \(0,-683,683,-683\), respectively. After normalizing the five center bits to zero, the sieve joined the even moment rows for \(H_k-1\) with the odd rows for \(F(k)-F(8196-k)\), requiring their nonzero supports to be complementary. It also enforced the quarter-block XOR and interior equalities. At prime 7507 only the `000000` branch remained. Its frontier reached 19,471 oriented prefixes at prime 5591, fell to one by 5569, and at 4111 consisted solely of the zero profile through reflected depth 4085.

**Exact final certificate.** Only the ten pairs indexed by \(4086\le k\le4095\) remained free. For the zeroth moment, the signed binomial coefficients give
\[
-M_0\equiv\sum_{k=4086}^{4095}(4098-k)H_k\pmod{4099}.
\]
The weights are \(12,11,\ldots,3\). The sum lies between 0 and 150, so it vanishes modulo 4099 only if every remaining \(H_k=0\).

Independently, exact integer window sums over all \(2^{20}=1{,}048{,}576\) oriented completions left **128, 1, 1, 1** survivors after imposing the first one, two, three, and four windows, respectively. The sole normalized support was empty, with windows \((0,0,0,0)\); complementation restores only the all-one profile.
