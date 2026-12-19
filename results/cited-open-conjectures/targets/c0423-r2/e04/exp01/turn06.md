REPORT:

No counterexample. Every least-prime target in the prescribed family for \(7\le Y\le199\) is represented. There are 23 distinct targets, and all have a representation with \(1\le w\le27\). The local sieve removes the predicted fraction of slices closely, but it does not come close to removing them all.

For the first eight targets, I checked every \(0\le w\le W\). A local survivor passed the prescribed primes; a final survivor had positive exact divisor sum for \(2p-25w^2\).

| \(Y\) | Slices \(W+1\) | Local survivors | Final survivors | \(r_f(2p)\) |
|---:|---:|---:|---:|---:|
| 7 | 895 | 337 | 206 | 5,984 |
| 11 | 896 | 281 | 143 | 3,792 |
| 19 | 935 | 262 | 134 | 3,760 |
| 23 | 1,779 | 462 | 241 | 7,312 |
| 31 | 2,033 | 486 | 233 | 5,696 |
| 43 | 39,577 | 9,120 | 4,062 | 112,672 |
| 47 | 209,202 | 46,256 | 19,798 | 711,504 |
| 59 | 1,578,793 | 337,479 | 131,894 | 4,059,920 |

The largest omission score among these eight was \(R=32/427\) at \(Y=11\), from \(h(-4t)=1708\) and \(b(t)=-96\); omission requires \(R=1\). For the larger targets, explicit witnesses suffice without a full count. At \(Y=199\), the least working slice was \(w=18\), giving the exact certificate
\[
P(5810294817383280612712,\ 9868763153250519575579,\ 9868763153250519575561)
=655760060199330741630939328346233929184287907.
\]

There is a structural limit to the sieve: since \(2p\equiv1\pmod q\), a prescribed prime can strike \(w\) only if it divides \((5w-1)(5w+1)\). At \(w=21\) this product is \(2^4\cdot13\cdot53\), so **no prescribed prime can ever strike that slice**, however large \(Y\) gets. More generally, put \(k=15j+2\) and \(w_j=450j^2+192j+21\) for \(j\ge0\). Then
\[
5w_j-1=(3k+4)^2+k^2,\qquad 5w_j+1=(3k+3)^2+(k+3)^2.
\]
Neither pair of summands’ bases has an odd common prime, so neither sum has a prime divisor \(3\bmod4\). At \(Y=71\), this gives 1,011 guaranteed local survivors in range; exact factorization showed that 515 were final survivors.

The construction succeeds at increasing local obstructions, but looks unpromising as a route to an omission. The evidence favors Sun’s conjecture without proving it.
