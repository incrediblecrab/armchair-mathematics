REPORT:
**No counterexample exists at \(n=8248,8249,8250,8251\): the unrestricted computation gives \(\Delta(n)\le 3\) on all four rows.** The order-8248 seed worked as an exclusion. This supports the conjecture at these sizes, not for every \(n\).

After normalizing \(F(0)=0\), each row had three end assignments surviving modulo 8147. Enumerating all 512 nine-bit words gave exactly six satisfying the order-8248 congruence; applying them at every available shift left only the zero-end assignment. The modulo-4111 join then had 26 free central bits and exactly one match, all zero. Later joins did produce nonzero partial assignments, but none survived to a counterexample.

| \(n\) | Matches at 3889 → 7759 | Final forced central zero interval | Odd test row \(N\) | Largest possible folded weight \(T\) |
|---:|---:|---:|---:|---:|
| 8248 | 1329 → 1 | \([3121,5127]\) | 8247 | 3120 |
| 8249 | 1253 → 1 | \([3121,5128]\) | 8249 | 3120 |
| 8250 | 1375 → 1 | \([3119,5131]\) | 8249 | 3118 |
| 8251 | 1251 → 1 | \([3119,5132]\) | 8251 | 3118 |

The joins tested all four \(W_s\) using \((1-X)^{n-3}\equiv(1-X^p)^a(1-X)^r\bmod p\), where \(n-3=ap+r\), retaining each match with its end assignment. After 4111 the prime order was \(4099,4093,4091,4079,4073,8123\), then eligible primes above 3000 with \(a\in\{1,2\}\) and \(r+3<p\), choosing the fewest unassigned bits first and breaking ties toward the larger prime.

**Why the partial assignments exclude every completion:** on even rows, restrict to the odd prefix \(N=n-1\); the omitted bit \(F(n)\) was forced zero. On every test row, deficit four on the original row would force \(M_0=M_1=0\). For any nonzero completion let \(t\le T\) be its largest selected folded weight, reflect so \(F(t)=1\), and set \(u=N-2t\). In \((-1)^t(uM_0+M_1)/2\), the leading pair contributes \(u\binom Nt\). Only pairs at \(t-j\) with odd \(j\) can cancel it. With \(q=T/(N-T+1)\), their total cancellable fraction is at most
\[
\frac{q}{1-q^2}+\frac{2q(1+q^2)}{(N-2T)(1-q^2)^2}
\;\le\; \frac{43373217418570}{44801328387909}<1,
\]
where the worst case is \(N=8247,T=3120\). Thus the forced central zeros suffice: no nonconstant profile on any of the four rows can have all four integer differences vanish.
