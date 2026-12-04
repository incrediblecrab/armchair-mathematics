```python
from math import gcd
from fractions import Fraction
from shutil import which
from time import monotonic

K, Q0, Q = 1 << 20, 1 << 16, 1 << 17
perfect = {j**5 for j in range(2, 17)}
start = monotonic()
refinements = 0

def certified_cf(k):
    global refinements
    bits = 64
    while True:
        S = 1 << bits
        V = k << (5 * bits)
        # Floating point only seeds Newton; both endpoints are certified below.
        x = int(k**0.2 * S)
        x = (4*x + V//x**4)//5
        while x**5 > V:
            x = (4*x + V//x**4)//5
        assert x**5 < V < (x+1)**5
        u, v, w, z = x, S, x+1, S
        pp, p, qq, q = 0, 1, 1, 0
        out = []
        while v and z:
            a, rem = divmod(u, v)
            b, rem2 = divmod(w, z)
            if min(a, b)*q + qq > Q:
                return out
            if a != b:
                break
            pp, p = p, a*p + pp
            qq, q = q, a*q + qq
            if q >= 2:
                out.append((p, q))
            if q + qq > Q:
                return out
            u, v, w, z = v, rem, z, rem2
        bits *= 2
        refinements += 1

counts = [[0]*5 for _ in range(2)]  # convergents, eligible, d>0, d<0, hits
best = [(0, 1, None), (0, 1, None)]
control = None
hits = []
for k in range(2, K+1):
    if k in perfect:
        continue
    for p, q in certified_cf(k):
        j = int(q > Q0)
        counts[j][0] += 1
        if gcd(p, k) != 1:
            continue
        A, U = p**5, k*q**5
        d = A-U
        P = abs(d)*p*k*q
        n, h = min(A,U)**2, P**3
        counts[j][1] += 1
        counts[j][2 + int(d < 0)] += 1
        if n*best[j][1] > h*best[j][0]:
            best[j] = (n, h, (k,p,q,d,P))
        if (k,p,q) == (109,23,9):
            control = (A,U,d,P,n,h)
        if n > h:
            counts[j][4] += 1
            hits.append((k,p,q,d,P,n,h))
assert control is not None
print("Small-k complete: 2 <= k <=", K, "; omitted perfect fifth powers:", sorted(perfect))
for bounds, row, (n,h,obj) in zip([(2,Q0),(Q0+1,Q)],counts,best):
    print("q range",bounds,"counts [all,eligible,positive,negative,hits]",row,
          "maximum M^2/P^3",Fraction(n,h),"at (k,p,q,d,P)",obj)
print("control (p^5,kq^5,d,P,M^2,P^3):",control)
print("hits:",hits,"interval refinements:",refinements)
print("seconds:",round(monotonic()-start,2),"native compiler for large-k sweep:",which("c++") or which("g++"))
```
