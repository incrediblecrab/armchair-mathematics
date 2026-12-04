```python
from functools import lru_cache
from math import gcd, isqrt

Q, K, B = 1 << 22, 1 << 20, 256
ds = tuple(d for D in range(1, 8) for d in (D, -D))

def iroot(n, e):
    lo, hi = 0, 1 << ((n.bit_length() + e - 1) // e)
    while hi - lo > 1:
        m = (lo + hi) // 2
        if m**e <= n:
            lo = m
        else:
            hi = m
    return lo

# Necessary bounds: q^8 > D^12 K^7 and p^7 < 2 Q^9 / D^3.
qmin = {d: 1 + iroot(abs(d)**12 * K**7, 8) for d in ds}
pmax = {d: iroot((2 * Q**9 - 1) // abs(d)**3, 7) for d in ds}

# This run handles q for which every maximal prime-power factor is <= B.
atoms, roots, moduli = [], {}, {}
for l in range(2, B + 1):
    if any(l % j == 0 for j in range(2, isqrt(l) + 1)):
        continue
    h = l
    while h <= B:
        moduli[h] = h**4
        mask = 0
        for i, d in enumerate(ds):
            rr = [x for x in range(1, l) if (x**4 - d) % l == 0]
            m = l
            while rr and m < h**4:
                if l == 2:
                    rr = [y for x in rr for y in (x, x+m)
                          if (y**4 - d) % (2*m) == 0]
                else:
                    rr = [x + m * (((d - x**4)//m * pow(4*x**3, -1, l)) % l)
                          for x in rr]
                m *= l
            assert all(0 < x < h**4 and gcd(x, h) == 1
                       and (x**4 - d) % h**4 == 0 for x in rr)
            roots[h, d] = tuple(rr)
            if rr:
                mask |= 1 << i
        atoms.append((h, 1 << l, mask))
        h *= l
atoms.sort()

@lru_cache(None)
def bounded_crt(prefix, d):
    m, rr = 1, (0,)
    for h in prefix:
        n = moduli[h]
        inv = pow(m, -1, n)
        rr = tuple(y for x in rr for a in roots[h, d]
                   if (y := x + m * (((a-x)*inv) % n)) <= pmax[d])
        m *= n
    assert m > pmax[d]
    return rr

smooth = bounded_solutions = eligible = 0
survivors = []
factors = []

def visit(q, start, used, mask):
    global smooth, bounded_solutions, eligible
    if q >= 2:
        smooth += 1
    if mask and q >= qmin[1]:
        q4, twice_q9 = q**4, 2*q**9
        for i, d in enumerate(ds):
            if q < qmin[d]:
                break
            if not (mask >> i & 1):
                continue
            prefix, m = [], 1
            for h in reversed(factors):
                prefix.append(h)
                m *= moduli[h]
                if m > pmax[d]:
                    break
            # At this point each possible p is a least CRT representative.
            # Testing q^4 | p^4-d imposes all the remaining local conditions.
            for p in bounded_crt(tuple(prefix), d):
                if p <= 32*q or abs(d)**3 * p**7 >= twice_q9:
                    continue
                k, rem = divmod(p**4 - d, q4)
                if rem:
                    continue
                bounded_solutions += 1
                if k < K or gcd(p, k) != 1 or isqrt(isqrt(k))**4 == k:
                    continue
                assert gcd(p, q) == 1
                eligible += 1
                U, V = k*q4, p**4
                M, P = min(U, V), abs(d)*p*k*q
                survivors.append((k, p, q, d, M, P))
                if M*M > P**3:
                    print("WITNESS (s,k,p,q,d,M,c,P,M^2,P^3):",
                          (4, k, p, q, d, M, max(U,V), P, M*M, P**3))
                    raise SystemExit
    for j in range(start, len(atoms)):
        h, bit, local = atoms[j]
        if q*h > Q:
            break
        if not (used & bit):
            factors.append(h)
            visit(q*h, j+1, used | bit, mask & local)
            factors.pop()

visit(1, 0, 0, (1 << len(ds))-1)
print("Completed large-k branch for all q with maximal prime powers <= 256.")
print("Denominators, bounded congruence solutions, eligible, hits:",
      smooth, bounded_solutions, eligible, 0)
print("Eligible survivors (k,p,q,d,M,P), first 10:", survivors[:10])
print("Least possible q and greatest possible p by D:",
      [(D, qmin[D], pmax[D]) for D in range(1, 8)])
```
