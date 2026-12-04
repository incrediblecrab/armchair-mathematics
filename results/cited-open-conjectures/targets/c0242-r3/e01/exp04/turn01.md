```python
from itertools import combinations
from math import comb
from time import monotonic
import numpy as np
from sympy import prevprime

P = int(prevprime(1 << 26))
T0, T1 = 273, 528
start = monotonic()

def cyclic_product(a, b):
    c = np.convolve(a, b)
    m = len(a)
    out = c[:m].copy()
    out[:len(c)-m] += c[m:]
    return out % P

def power_row(L, m):
    a = np.zeros(m, dtype=np.int64)
    a[0] = 1
    z = a.copy()
    z[1] = 1
    while L:
        if L & 1:
            a = cyclic_product(a, z)
        L >>= 1
        if L:
            z = cyclic_product(z, z)
    return a

def integer_row(d, m):
    a = [0] * m
    w = 1
    for j in range(d + 1):
        a[j % m] += w
        w = w * (d-j) // (j+1)
    return a

def indices(r):
    return np.array(list(combinations(range(len(r)), 3)), dtype=np.intp).T

def keys(b, h, r, ix):
    m = len(b)
    def coord(s):
        v = b[(h+r-s) % m] + b[(h-r-s) % m]
        i, j, k = ix
        return (v[i] + v[j] + v[k]) % P
    return (coord(0) << 26) | coord(1)

def difference(row, d, s, h, m, accepted):
    return sum((-1 if (d-i) % 2 else 1) * w
               for i, w in enumerate(row) if (s+i-h) % m in accepted)

def search():
    params = profiles = modular_pairs = 0
    for m in range(16, 257, 2):
        even = np.arange(2, m//2, 2)
        odd = np.arange(1, m//2, 2)
        ei, oi = indices(even), indices(odd)
        L0 = 30*T0 + 1
        b = power_row(L0, m)
        step = np.zeros(min(31, m), dtype=np.int64)
        for i in range(31):
            step[i % m] += comb(30, i)
        for t in range(T0, T1+1):
            n, h, L = 30*t+4, 15*t+2, 30*t+1
            if (t in (T0, T1)) and (m in (16, 254, 256)):
                assert list(b) == [w % P for w in integer_row(L, m)]
            ek = keys(b, h, even, ei)
            ok = keys(b, h, odd, oi)
            se = np.sort(ek)
            pos = np.minimum(se.searchsorted(ok), len(se)-1)
            hits = np.flatnonzero(se[pos] == ok)
            params += 1
            profiles += len(ek) * len(ok)
            if len(hits):
                exact = integer_row(L, m)
                for j in hits:
                    O = tuple(map(int, odd[oi[:, j]]))
                    for i in np.flatnonzero(ek == ok[j]):
                        modular_pairs += 1
                        E = tuple(map(int, even[ei[:, i]]))
                        A = {a % m for r in E+O for a in (r, -r)}
                        D = [difference(exact, L, s, h, m, A) for s in range(4)]
                        if D == [0]*4:
                            d = n-4
                            while difference(integer_row(d, m), d, 0, h, m, A) == 0:
                                d -= 1
                            print("EXACT", dict(t=t, n=n, M=m, E=E, O=O,
                                                differences=D, degree=d, deficit=n-d),
                                  flush=True)
                            return
            if t < T1:
                b = cyclic_product(b, step)
        if m % 32 == 0:
            print("through M", m, "t inclusive", (T0,T1), "parameter pairs", params,
                  "six-radius choices", profiles, "modular pairs", modular_pairs,
                  "seconds", round(monotonic()-start, 1), flush=True)
        if monotonic()-start > 245:
            break
    print("DONE", dict(prime=P, t_range=(T0,T1), even_M_range=(16,m),
                       parameter_pairs=params, six_radius_choices=profiles,
                       modular_pairs=modular_pairs, integer_matches=0), flush=True)

search()
```
