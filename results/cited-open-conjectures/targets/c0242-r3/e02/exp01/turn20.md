REPORT:

**No counterexample was found. The computation proves \(\Delta(n)\le 3\) in 27 of the 36 selected dimensions.** The other nine remain unresolved, although every nonconstant reflection-invariant profile was excluded in all 36.

| Result | Dimensions \(n\) (ranges inclusive) |
|---|---|
| Proved \(\Delta(n)\le 3\) | 8195, 8197–8205, 8212–8217, 8224–8225, 8240–8241, 8248–8251, 8254–8255, 8267 |
| Unresolved | 8194, 8196, 8206, 8207, 8226–8229, 8246 |

The small-remainder prime constraints forced at least one equality in 4,200 of the 4,929 eligible dimensions. But even the best-ranked cases retained 8,166 Boolean classes after fixing \(F(0)=0\). **The useful step was combining primes:** for \(D(k)=F(k)-F(n-k)\), the two centered moments with \(n+j\) odd depend only on \(D\). Modulo a prime \(p>n/2\), their coefficients on the folded grid vanish beyond \(k=n-p\). Successive primes therefore let the search extend a ternary prefix while retaining every assignment compatible with both congruences.

At \(n=8267\), for example, propagation excluded the first 122 possible positions of the first nonzero \(D(k)\). The prime joins excluded another 3,908, and four final exhaustive joins excluded the remaining 104. That forces \(D=0\); the separate binary moment search excluded every nonconstant profile in that branch.

Three exclusions—8214, 8216 and 8250—also follow from overlapping restrictions. A deficit-four profile would have degree at most \(n-4\), so both restrictions to \(n-1\) variables have vanishing moments through order two. Their proved zero prefixes and the odd-dimensional ternary exclusions force both restrictions to be palindromes. The overlapping reflections force period two, and the first two profile values are both zero.

The multi-prime method is promising as an **exclusion** method. These results support the conjecture in the tested range; no timeout was counted as infeasibility, and the universal conjecture remains open.
