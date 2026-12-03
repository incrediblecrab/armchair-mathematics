```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt, prod

base = (2, 3, 5, 7, 23)
rs = [r for r in range(11, 504)
      if all(r % t for t in range(2, isqrt(r) + 1))]

@lru_cache(None)
def pell(H):
    a0 = isqrt(H)
    assert a0 * a0 < H
    m, D, a = 0, 1, a0
    h0, h, j0, j = 1, a0, 0, 1
    while True:
        m = D * a - m
        D = (H - m * m) // D
        if D == 1:
            norm = h*h - H*j*j
            assert abs(norm) == 1
            if norm == -1:
                h, j = 2*h*h + 1, 2*h*j
            assert h*h - H*j*j == 1
            return h, j
        a = (a0 + m) // D
        h0, h = h, a*h + h0
        j0, j = j, a*j + j0

def factor_on(z, S):
    assert z > 0
    out = []
    for t in S:
        e = 0
        while z % t == 0:
            z //= t
            e += 1
        if e:
            out.append((t, e))
        if z == 1:
            return tuple(out)
    return None

pairs = {}
surviving_H = set()
rey = None
r109_pairs = set()
for r in rs:
    S = tuple(sorted(set(base + (r,))))
    Hs = [1]
    for t in S:
        Hs += [t*h for h in Hs]
    end = max(30, 1 + max(S))
    for H in Hs[1:]:
        unit, y1 = pell(H)
        if factor_on(y1, S) is None:
            continue
        surviving_H.add(H)
        prev, x = 1, unit
        possible = bytearray([1]) * (end + 1)
        for n in range(1, end + 1):
            if possible[n]:
                scale = 2 if x % 2 else 1
                u, v = (x - 1)//scale, (x + 1)//scale
                fu = factor_on(u, S)
                fv = factor_on(v, S) if fu is not None else None
                if fv is None:
                    # An outside prime in uv divides y_n, hence every y_(jn).
                    for j in range(2*n, end + 1, n):
                        possible[j] = 0
                else:
                    assert gcd(u, v) == 1
                    old = pairs.setdefault((u, v), (fu, fv, H, n))
                    assert old == (fu, fv, H, n)
                    if r == 109:
                        r109_pairs.add((u, v))
                        if x == 6436342:
                            rey = (H, n, unit, y1, u, v)
            prev, x = x, 2*unit*x - prev

assert rey is not None
print("supports, distinct H, distinct surviving H:",
      len(rs), pell.cache_info().currsize, len(surviving_H))
print("distinct coprime pairs by gap:", dict(sorted(Counter(v-u for u,v in pairs).items())))
print("r=109 pairs and Reyssat (H,n,x1,y1,u,v):", len(r109_pairs), rey)
print("largest pair:", max(pairs, key=lambda uv: uv[1]))

# Rows: (smaller score, larger score, s, p, q, k, signed d, P,
#        q is maximal, uses nonbase prime, q has multiple prime factors).
rows = []
keys = set()
for (u, v), (fu, fv, H, n) in pairs.items():
    outside = any(t not in base for t,e in fu + fv)
    for A, T, fa, ft in [(u,v,fu,fv), (v,u,fv,fu)]:
        if A == 1:
            continue  # p=1 would require q>=2 but T<=3.
        g = gcd(*(e for t,e in fa))
        for s in range(4, g + 1):
            if g % s or all(e % s == 0 for t,e in ft):
                continue  # T an s-th power iff k an s-th power.
            p = prod(t**(e//s) for t,e in fa)
            assert p**s == A
            qmax = prod(t**(e//s) for t,e in ft)
            qs = [1]
            for t,e in ft:
                qs = [b*t**j for b in qs for j in range(e//s + 1)]
            for q in qs:
                k, rem = divmod(T, q**s)
                d = A - T
                assert rem == 0 and k >= 2 and gcd(p, k*q) == 1 and p*q > 1
                # Difference of powers gives error < |d|/(q*p^(s-1));
                # this exact check certifies a convergent by Legendre.
                assert 2*q*abs(d) <= p**(s-1)
                P = abs(d)*p*k*q
                key = (s,p,q,k)
                assert key not in keys
                keys.add(key)
                rows.append((Fraction(u*u,P**3), Fraction(v*v,P**3),
                             s,p,q,k,d,P,q==qmax,outside,
                             sum(q % t == 0 for t,e in ft) >= 2))

def summary(label, data):
    print(label, "count", len(data))
    if data:
        print("  by gap:", dict(sorted(Counter(abs(z[6]) for z in data).items())),
              "q>=2:", sum(z[4]>=2 for z in data),
              "mixed q:", sum(z[10] for z in data),
              "nonbase:", sum(z[9] for z in data))
        print("  wins (min,max):", sum(z[0]>1 for z in data), sum(z[1]>1 for z in data))
        print("  best min:", max(data, key=lambda z:z[0])[:8])
        print("  best max:", max(data, key=lambda z:z[1])[:8])

maximal = [z for z in rows if z[8]]
summary("distinct maximal-q presentations", maximal)
summary("distinct presentations including divisors of qmax", rows)
print("distinct (gap,lower term,P) including all q:",
      len({(abs(z[6]), min(z[3]**z[2],z[5]*z[4]**z[2]), z[7]) for z in rows}))
print("maximal-q counts by degree:", dict(sorted(Counter(z[2] for z in maximal).items())))
print("top five maximal-q rows (Rmin,Rmax,s,p,q,k,d,P):")
for z in sorted(maximal, key=lambda z:z[0], reverse=True)[:5]:
    print(*z[:8])
summary("maximal-q outside prior s<=10,k<=5000,q<=10^7 box",
        [z for z in maximal if z[2]>10 or z[5]>5000 or z[4]>10**7])
assert (5,23,9,109) in keys
```
