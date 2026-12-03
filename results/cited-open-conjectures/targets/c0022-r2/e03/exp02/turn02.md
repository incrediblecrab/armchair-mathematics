REPORT:

**No counterexample exists in this family.** For primes \(n\equiv7\pmod8\), the even quadratic-residue code quotient is distance-regular only at \(n=7\) and \(n=23\). The unique maximizing distances are respectively \(d\) and \(d-1\). This excludes the proposed continuation of the Golay example, not counterexamples in other families.

| \(n\) | Generator of \(C\) (bit \(j\) is the coefficient of \(x^j\)) | \(d\) | \(\theta_1\) | Scores \(i^2(1-u_1)/(1-u_i)\), in order for \(i>d/2\) | Maximizer |
|---:|---:|---:|---:|---|---:|
| 7 | `0x1d` | 3 | 1 | \(3,\ 27/7\) | 3 |
| 23 | `0x1f25` | 7 | 9 | \(77/8,\ 1925/141,\ 63/4,\ 343/23\) | 6 |

The computation used polynomial remainders modulo the displayed generator as vertices, with edges adding \(x^j\) for \(0\le j<n\). Exhaustive neighbor counts verified distance-regularity by translation; recurrence (7) then gave the scores. At the next prime, \(n=31\), there is an explicit **failure of distance-regularity**: modulo `0x1b149`, vertices `0xf` and `0x1b` both lie in layer 4 about zero, but have respectively 4 and 12 neighbors in layer 3.

**Why larger primes cannot work.** Write \(Q=C^\perp=C\cup(\mathbf1+C)\). If the extended code has minimum weight \(\delta\), coordinate transitivity lets puncturing remove a 1 from a minimum word. Thus \(Q\) has minimum weight \(w=\delta-1\), and every word of weight \(w\) is odd. The all-ones coset is therefore at distance \(w\) from zero. The \(\theta_1=n-2w\) characters are exactly those indexed by weight-\(w\) words, so every one takes value \(-1\) on this coset. In a distance-regular quotient this gives \(u_w(\theta_1)=-1\). Strict decrease of the cosines forces \(d=w\), and injectivity of the standard embedding makes this coset the unique vertex at distance \(w\).

Every geodesic from zero extends to layer \(w\), since \(b_i>0\) for \(i<w\). Hence a vertex in layer \(i\) is at distance \(w-i\) from the all-ones coset. Every binary word is consequently within \(t=(w-1)/2\) of \(Q\); minimum distance \(w\) makes these radius-\(t\) balls disjoint. Thus \(Q\) must be perfect:
\[
\sum_{j=0}^{t}\binom nj=2^{(n-1)/2}.
\]
The binary perfect-code parameter theorem leaves only Hamming or Golay parameters here: \(Q\) is neither full nor a repetition code. In the Hamming case \(t=1\), and \(n+1=2^{(n-1)/2}\) gives only \(n=7\); the binary Golay case gives \(n=23\). Independently, an exact sphere-volume scan allowing every radius found only \((n,t)=(7,1),(23,3)\) among all 141 eligible primes through 4095.
