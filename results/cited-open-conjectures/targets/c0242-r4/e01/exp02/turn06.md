REPORT:

**No counterexample exists in either proposed family for any even \(n=2h>8192\).** The search covers all admissible radii, with no upper cutoff on \(n\). In fact, both families have deficit either \(0\) or \(2\) in this range. This rules out the hypothesis, not counterexamples from other profiles.

The exact moment test is decisive. Write \(S_j=u_a^jD_a-u_b^jD_b+u_c^jD_c\). Up to the common sign \((-1)^{h+a}\), the extension’s centered moments of orders \(0,1,2\) are \(S_0,hS_0,S_1-hS_0\); the adjacent profile’s are \(2S_0,0,2(S_1-hS_0)\). Thus the first nonzero moment is at order \(0\) or \(2\) unless \(S_0=S_1=0\), exactly the simultaneous ratio test. Lemma 3.1 identifies that first order with the deficit.

| Radius range | Exact exclusion |
|---|---|
| \(c\le1200\) | Of **72,180,100** odd-gap triples, 14,881 survived modulus 2411 and five also survived modulus 2447. For two of the five the first target was at or above its limiting ratio; for one the crossing was below \(h=4097\); for two it was nonintegral. |
| \(1201\le c\le32768\) | A hit requires \(h>2c\) and a denominator interval of length at least 508 containing no prime. An exact sieve through 2,147,517,441 found a maximum consecutive-prime gap of **292**, covering every possible interval. |
| \(32768\le c<2^{18}\) | All **268** radius blocks contradicted the factorial bound below. The smallest certified positive margin was \(7419/27524\) bits per unit of block test length. |
| \(c\ge2^{18}\) | The same factorial bound gives a contradiction uniformly, without enumerating further radii. |

The reason the search can stop is arithmetic. Put \(t=c-a\). The first ratio’s strict upper limit gives \(t>21c/50\), and \(D_b>D_c\) gives \(h+1<2c^2\). Every prime divisor of \(P=\prod_{i=h+a+2}^{h+c+1}i\) must be at most \(2c+1\): a larger prime cannot divide a numerator term of \(D_c/D_a\), since the two intervals are disjoint and their largest cross-difference is \(2c\), nor can it divide a radius prefactor. Marking one term of maximal valuation for each prime leaves a product dividing \((t-1)!\). Hence, with \(s=\pi(2c+1)\), a hit requires \(h^{t-s}\le(t-1)!\).

The ratios also require \(2\le u_cD_c/D_0\le u_c(2c+1)e^{-u_c/(h+c+1)}\), forcing \(h>2c\) for \(c\ge1201\) and \(h>c^{5/3}\) for \(c\ge32768\). For the infinite tail, the sieve verified \(m-12\pi(m)\ge3608\) on \([2^{19},2^{25}-1]\). The weaker bound \(12\pi(m)\le m\) then propagates by induction: the primes in \((\lceil m/2\rceil,m]\) divide \(\binom m{\lfloor m/2\rfloor}\), and each exceeds \(2^{24}\). Consequently \(s<2t/5\), giving \(h^{t-s}>c^t>(t-1)!\), the required contradiction.

Single-ratio hits did occur: for \(c\le160\) there were exactly **59**, all with \(b-a=1\), including one at \(h=99{,}584{,}855\). None passed the second ratio.
