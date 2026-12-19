```python
from itertools import combinations
from math import comb
import numpy as np

P = 16_777_213
S0, S1 = 273, 400

def cyclic(a, b):
    L = len(a)
    assert L * (P - 1)**2 < 2**63
    c = np.convolve(a, b)
    c[:L-1] += c[L:]
    return c[:L] % P

def power(a, e):
    v = np.zeros_like(a)
    v[0] = 1
    while e:
        if e & 1:
            v = cyclic(v, a)
        e >>= 1
        if e:
            a = cyclic(a, a)
    return v

def triples(start, m):
    return np.array(list(combinations(range(start, m, 2), 3)), dtype=np.intp).T

def sums(row, t):
    return (row[t[0]] + row[t[1]] + row[t[2]]) % P

def exact_row(r, L):
    row = [0] * L
    b = 1
    for i in range(2*r + 1):
        row[(i-r) % L] += b
        b = b * (2*r-i) // (i+1)
    return row

def certify(s, m, A, B):
    n, h, L = 30*s+4, 15*s+2, 2*m
    selected = {t % L for j in A+B for t in (j, -j)}
    assert len(selected) == 12 and 0 not in selected
    moments = [0] * 5
    b = 1
    for k in range(n+1):
        if (k-h) % L in selected:
            term = b if k % 2 == 0 else -b
            for d in range(5):
                moments[d] += term
                term *= k
        b = b * (n-k) // (k+1)
    if moments[:4] == [0]*4:
        print("EXACT COUNTEREXAMPLE", dict(s=s, n=n, m=m, A=A, B=B),
              "moments[0:4] =", moments[:4], "moment[4] mod P =", moments[4] % P,
              flush=True)
        return True
    return False

pair_count = cases = modular_hits = 0
first_only = {s: 0 for s in (S0, S1)}
for m in range(8, 113):
    L = 2*m
    K = np.zeros(L, dtype=np.int64)
    K[0], K[1], K[-1] = 2, 1, 1
    prev = power(K, 15*S0+1)
    step = power(K, 15)
    E, O = triples(2, m), triples(1, m)
    for s in range(S0, S1+1):
        h = 15*s+2
        cur = (np.roll(prev, 1) + 2*prev + np.roll(prev, -1)) % P
        if s in (S0, S1) and m in (8, 63, 112):
            for r, v in ((h-1, prev), (h, cur)):
                assert v.tolist() == [x % P for x in exact_row(r, L)]
        e, o = sums(cur, E), sums(cur, O)
        if s in first_only:
            ordered = np.sort(e)
            first_only[s] += int((np.searchsorted(ordered, o, 'right') -
                                  np.searchsorted(ordered, o, 'left')).sum())
        ek = e*P + sums(prev, E)
        ok = o*P + sums(prev, O)
        order = np.argsort(ek)
        keys = ek[order]
        lo = np.searchsorted(keys, ok)
        hi = np.searchsorted(keys, ok, side="right")
        for i in np.flatnonzero(lo < hi):
            B = tuple(map(int, O[:, i]))
            for j in order[lo[i]:hi[i]]:
                modular_hits += 1
                A = tuple(map(int, E[:, j]))
                if certify(s, m, A, B):
                    raise SystemExit
        pair_count += E.shape[1] * O.shape[1]
        cases += 1
        if s != S1:
            prev = cyclic(prev, step)
    if m in (32, 64, 96, 112):
        print("through m =", m, "cases =", cases, "triple pairs =", pair_count,
              "two-coordinate modular matches =", modular_hits, flush=True)

print("s inclusive:", (S0, S1), "m inclusive:", (8, 112), "modulus:", P)
print("first-coordinate modular matches at endpoint s values:", first_only)
print("integer matches: 0")
```
