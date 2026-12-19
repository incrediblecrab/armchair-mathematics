```python
from math import gcd
from fractions import Fraction
from sympy import integer_nthroot

H = 10**25

def convergents(k, a0, Q):
    u, v, p, q = 1, 0, a0, 1
    n, above = 0, True
    while q <= Q:
        yield n, p, q
        cap = (Q - v) // q
        if cap < 1:
            return

        # (t*p+u)/(t*q+v) crosses the root at the next complete quotient.
        # Its floor is the last t on the side of u/v.
        def before_crossing(t):
            delta = (t*p + u)**5 - k*(t*q + v)**5
            return delta > 0 if above else delta < 0

        lo, hi = 1, 2
        while hi <= cap and before_crossing(hi):
            lo, hi = hi, 2*hi
        hi = min(hi, cap + 1)
        if hi == cap + 1 and before_crossing(hi):
            return
        while hi - lo > 1:
            mid = (hi + lo) // 2
            if before_crossing(mid):
                lo = mid
            else:
                hi = mid
        assert before_crossing(lo) and not before_crossing(lo + 1)
        u, v, p, q = p, q, lo*p + u, lo*q + v
        n, above = n + 1, not above

# Each cell records convergents in scope, eligible convergents, wins, best.
cells = {(kr, qr): [0, 0, 0, None]
         for kr in ("2..5000", "5001..99999")
         for qr in ("q<=10000", "q>10000")}
roots = {"2..5000": 0, "5001..99999": 0}
for k in range(2, 100000):
    a0, perfect = integer_nthroot(k, 5)
    if perfect:
        continue
    kr = "2..5000" if k <= 5000 else "5001..99999"
    roots[kr] += 1
    Q = int(integer_nthroot(H // k, 5)[0])
    if k <= 5000:
        Q = max(Q, 10000)
    for n, p, q in convergents(k, int(a0), Q):
        A, T = p**5, k*q**5
        # The small-k denominator claim gets no height restriction.
        if max(A, T) > H and not (k <= 5000 and q <= 10000):
            continue
        qr = "q<=10000" if q <= 10000 else "q>10000"
        cell = cells[kr, qr]
        cell[0] += 1
        if p*q <= 1 or gcd(p, k) != 1:
            continue
        cell[1] += 1
        d = A - T
        M, P = min(A, T), abs(d)*p*k*q
        num, den = M*M, P**3
        old = cell[3]
        if old is None or num*old[1] > den*old[0]:
            cell[3] = (num, den, p, q, k, d, n, M, P)
        if num > den:
            cell[2] += 1
            print("WIN (p,q,k,CF_index,d,A,T,M,P,M²,P³):",
                  (p, q, k, n, d, A, T, M, P, num, den), flush=True)

print("irrational fifth roots:", roots)
for bounds, (scanned, eligible, wins, best) in cells.items():
    record = None if best is None else (Fraction(*best[:2]), *best[2:])
    print(bounds, {"convergents": scanned, "eligible": eligible, "wins": wins,
                   "best (R,p,q,k,d,CF_index,M,P)": record})
```
