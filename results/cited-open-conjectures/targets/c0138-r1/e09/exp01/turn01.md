```python
from math import gcd
from fractions import Fraction

Q = 100000
powers = {j**5 for j in range(1, 17)}

def floor_fifth(n):
    x = 1 << ((n.bit_length() + 4) // 5)
    while True:
        y = (4*x + n // (x*x)**2) // 5
        if y >= x:
            return x
        x = y

def convergents_in_band(k):
    bits = 64
    while True:
        den = 1 << bits
        lo = floor_fifth(k << (5*bits))
        x, y, u, v = lo, den, lo + 1, den
        p0, p1, q0, q1 = 0, 1, 1, 0
        out = []
        while y and v:
            a, r = divmod(x, y)
            b, t = divmod(u, v)
            # Both endpoints have the same prefix so far. Even if the
            # next digits differ, the smaller bounds the next denominator.
            if min(a, b)*q1 + q0 > Q:
                return out
            if a != b:
                break
            p0, p1 = p1, a*p1 + p0
            q0, q1 = q1, a*q1 + q0
            if q1 > 10000:
                out.append((p1, q1))
            x, y, u, v = y, r, v, t
        bits *= 2

all_cf = [0]*9
eligible = [0]*9
wins = [0]*9
best_n, best_den, best_data = 0, 1, None
irr = 0

for k in range(5001, 1000001):
    if k in powers:
        continue
    irr += 1
    for p, q in convergents_in_band(k):
        i = (q-10001)//10000
        all_cf[i] += 1
        if gcd(p, k) != 1:
            continue
        eligible[i] += 1
        A, T = p**5, k*q**5
        d = A - T
        M, P = min(A, T), abs(d)*p*k*q
        n, den = M*M, P**3
        if n*best_den > best_n*den:
            best_n, best_den, best_data = n, den, (p, q, k, d, M, P)
        if n > den:
            wins[i] += 1
            print("WITNESS (p,q,k,s,d,M,P,M^2-P^3):",
                  (p, q, k, 5, d, M, P, n-den), flush=True)

print("k=5001..1000000; irrational radicands:", irr)
print("q_lo q_hi convergents eligible wins")
for i in range(9):
    print(10001+10000*i, 20000+10000*i, all_cf[i], eligible[i], wins[i])
print("totals:", sum(all_cf), sum(eligible), sum(wins))
print("band maximum (p,q,k,d,M,P):", best_data, "R:", Fraction(best_n, best_den))
```
