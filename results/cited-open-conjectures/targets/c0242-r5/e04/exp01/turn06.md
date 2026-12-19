REPORT:

**No counterexample. At \(n=8199\), the zeroth and second centered moments force \(F(k)=F(8199-k)\) for every \(k\).** An exhaustive search excluded all 4,100 possible first nonzero indices of the reflected difference \(a_k=F(k)-F(8199-k)\). An independent replay needed at most four modular tests per index.

Let \(B_k=(-1)^k\binom{8199}{k}\). Pairing reflected terms turns the two exact moment equations into
\[
\sum_{k=0}^{4099} B_k a_k=0,\qquad
\sum_{k=0}^{4099} B_k(8199-2k)^2a_k=0.
\]
Modulo 911, the first equation leaves only indices \(0,911,1822,2733,3644\); exactly one of their \(3^5\) ternary assignments survives: all zero. Modulo 4099 it then gives \(a_1+2a_{4099}=0\), forcing both entries to vanish.

**Reproducible exclusion.** The independent replay used only \(a_0=a_1=0\) from these seeds. For each \(2\le t\le4099\), set \(a_k=0\) for \(k<t\) and normalize \(a_t=1\) by reflection. Take primes \(4099<p\le8199-t\) in decreasing order. At each prime, extend every surviving prefix through \(e=8199-p\) by all ternary assignments and retain precisely those satisfying both displayed sums modulo \(p\). Lucas’s theorem makes all coefficients beyond \(e\) zero modulo \(p\), so an empty join excludes every completion. The final available test uses the full half-row modulo 8209.

| First empty join | First indices excluded |
|---|---:|
| Seed | 2 |
| 1 | 3,728 |
| 2 | 264 |
| 3 | 92 |
| 4 | 14 |

For \(t=2577\), the surviving prefix counts at primes \(5591,5581,5573,5569\) were **19,757,972 → 37,802 → 3 → 0**. The per-\(t\) certificate is one byte per index in ascending order, equal to the first empty join number (zero for a seed); its SHA-256 is `3d7cfe66d3eea75db985f49d1f674175be6fd7204de81e46ec311b596240e288`. No nonzero difference vector remained for the odd-moment test.

**Consequence for the conjecture.** At 8199, a deficit-four candidate would have degree at most 8195. Reflection makes its interpolant even about \(8199/2\), so its degree is at most 8194. Dropping the last weight preserves nonconstancy because \(F(8199)=F(0)\), contradicting the reported bound at 8198. At 8200, a candidate of degree at most 8196 would have both length-8200 restrictions reflected by the new computation. The two reflections imply \(F(k)=F(k+2)\); the only nonconstant possibilities are the parity profiles, whose zeroth moments are \(\pm2^{8199}\), not zero. Thus, taking the earlier reported exclusions as given, **\(\Delta(n)\le3\) is verified through 8200**, not proved for all \(n\).
