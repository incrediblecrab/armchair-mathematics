REPORT:
**At \(n=8199\), the two even centered moments vanish simultaneously only for \(d=0\).** Thus any profile with deficit at least four must satisfy \(F(k)=F(8199-k)\) for every \(k\). Combined with the reflection-symmetric exclusion in the research log, this gives **\(\Delta(8199)\le 3\)**. No counterexample exists at this size; the universal conjecture remains open.

The four endpoint windows admitted exactly 34 Boolean endpoint assignments, giving the six predicted trit prefixes up to sign. The even-row result did not need that restriction: starting from *all* trit prefixes and normalizing the first nonzero trit to \(+1\), the first prime cut \(r=8\) admitted 42 prefixes. By \(r=38\), only the all-zero and all-one prefixes remained.

For each of the 463 prime cuts \(r=8199-p\), the sieve retained every prefix satisfying both congruences \(\sum_{k=0}^{r}(-1)^k\binom rk(r-2k)^j d_k\equiv0\pmod p\), \(j=0,2\). The count peaked at 148,193,136 at \(r=2608\), fell to 51 at \(r=2626\), and returned to two at \(r=2630\). At the final cut \(r=4088\), the only prefixes were \(0^{4089}\) and \(1^{4089}\).

All 11-trit tails through \(k=4099\) were then tested using the **integer** moments with weights \((-1)^k\binom{8199}{k}(8199-2k)^j\). Of 265,721 sign-normalized completions, \(d=0\) gave \((E_0,E_2)=(0,0)\); each of the other 265,720 had **both** \(E_0\ne0\) and \(E_2\ne0\). No nonzero \(d\) required a Boolean completion test.
