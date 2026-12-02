REPORT:

**No counterexample at genus 23 for either prime.** The exhaustive computation gives \(\nu_5(D_{23})=11\) and \(\nu_7(D_{23})=7\), exactly as conjectured.

Top degree requires \(\sum_i(a_i-1)=66\). Since \(a_i\ge2\), the 2,323,520 partitions of 66 enumerate every relevant tuple up to permutation. For each tuple, exact memoized DVV computed \(N=24^{23}23!\,I\prod_i(2a_i+1)!!\). Subtracting \(\nu_p(N)\) from the valuation of the scaling factor and truncating at zero gives the reduced-denominator exponent, with all DVV terms summed before taking valuations.

| Prime | Counts by denominator exponent, starting at 0 |
|---|---|
| 5 | 31396, 13574, 22032, 39946, 82692, 178381, 314220, 486491, 539388, 431952, 172977, 10471 |
| 7 | 197916, 152973, 259018, 372171, 483754, 462576, 305102, 90010 |

Both rows sum to 2,323,520. Independently evaluating the two maximizing tuples by rational reduction gives
\[
\langle\tau_2^{11}\tau_{56}\rangle_{23}
=\frac{4062109011017232022428527}{518125089874065453814301376852787200000000000},
\qquad
\langle\tau_3^{7}\tau_{53}\rangle_{23}
=\frac{6250823780728702945280770531}{6291922318149906226012685580988046313793781760000000}.
\]
Multiplying the first by \(5^{11}\) gives residue \(2\bmod 5\); multiplying the second by \(7^7\) gives residue \(2\bmod 7\). These witnesses rule out deficits, and the exhaustive histograms rule out excesses. The tested hypothesis is therefore false; the general conjecture is not settled by this scan.
