REPORT:

No counterexample exists with exactly five selected weights at \(n=4t^2\) for \(46\le t\le63\), **anywhere on the grid**. In the proposed window \(|k-n/2|\le160\), the exclusion extends to **every positive integer \(t\)**.

In the initial window search, six of the 18 sizes were excluded because \(n+1\) is prime. At the other 12 sizes, the quadratic-root sieve tested 16,230,720 triples, handling all 210 cases with \(D\equiv0\pmod{65537}\) in exact arithmetic. Only two modular root pairs interlaced their triples, both at \(n=10404\). Neither pair solved the integer quadratic. Thus there were **zero exact structural hits**, even before checking the five masses.

For the whole-grid search, reflect the support so its left endpoint \(a\) has maximum distance \(r\) from the center. The Vandermonde product identity requires the reduced numerator of \(\binom nb/\binom na\) to be at most \((2r)^3\) for every other selected weight \(b\): after cancelling \(|a-b|\), the numerator divides a product of three distances from \(a\). After this sieve, 257,896 same-parity triples remained across the 12 sizes. **No interlacing opposite-parity pair matched both \(M_0\) and \(M_1\) modulo 65537**, so none could match all four integer moments.

For the all-\(t\) window result, exact enumeration through \(t=177\) left 19,040 triples after the necessary sieves; none admitted an interlacing pair with \(M_0=0\). At \(t=178\), writing \(m=2t^2\), the exact inequality \(3\binom{2m}{m-160}>2\binom{2m}{m}\) first holds, and the endpoint-to-center ratio increases with \(m\). Thus the three masses of one parity outweigh the two of the other for every larger \(t\). This rules out the proposed window, not the unrestricted conjecture.
