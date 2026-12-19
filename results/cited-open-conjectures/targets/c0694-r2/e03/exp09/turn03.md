```python
from itertools import combinations
from collections import Counter

F = range(25)
T = list(combinations(F, 2))

def mul(x, y):
    a, b, c, d = x % 5, x // 5, y % 5, y // 5
    return (a*c + 2*b*d) % 5 + 5*((a*d + b*c) % 5)

def sub(x, y):
    return (x%5 - y%5) % 5 + 5*((x//5 - y//5) % 5)

S = {mul(x, x) for x in range(1, 25)}
P = {mul(x, x) for x in S}
inv = {x: next(y for y in F if mul(x, y) == 1) for x in range(1, 25)}
nonsquares = sorted(set(range(1, 25)) - S)

bits = []
pm = 0
j = 1
for i in range(1, 22):
    q = [0]
    for d in range(1, 23-i):
        q.append(1 << j)
        if d % 2:
            pm |= 1 << j
        j += 1
    bits.append(q)
assert j == 232
masks = [1, pm, 1 << 232, pm << 232]

def swap(p, i, j):
    q = bytearray(p)
    q[i], q[j] = q[j], q[i]
    return q

def even(p):
    p = bytearray(p)
    return swap(p, 0, 1) if sum(p[i] > p[j] for i,j in T) % 2 else p

def add(B, x):
    while x:
        k = x.bit_length() - 1
        if not B[k]:
            B[k] = x
            return
        x ^= B[k]

def features(g, norm):
    for i, j in T:
        g[i], g[j] = g[j], g[i]
        tab, shift, a = norm[g[23], g[24]]
        p = g[:23].translate(tab)
        g[i], g[j] = g[j], g[i]
        k = p.index(min(p))
        p = p[k:] + p[:k]
        seen = 1 << p[22]
        w = 1
        for k in range(21, 0, -1):
            b = 1 << p[k]
            w |= bits[k-1][(seen & (b-1)).bit_count()]
            seen |= b
        yield w << shift, a

for nu in nonsquares:
    norm = {}
    for u in F:
        for v in F:
            if u == v:
                continue
            d = sub(v, u)
            h = 1 if d in S else nu
            s = mul(d, inv[h])
            assert s in S
            tab = bytes(mul(sub(y, u), inv[s]) for y in F) + bytes(231)
            norm[u,v] = tab, 232*int(h != 1), int(s not in P)
    B = [0]*464
    ranks = []
    bases = [list(F)] + [[x for x in F if x not in (0,h)] + [0,h]
                          for h in (1, nu, 2, 3, 4)]
    for p in bases:
        p = even(p)
        for i,j in T:
            row = rhs = 0
            for w,a in features(swap(p,i,j), norm):
                row ^= w
                rhs ^= a
            assert rhs == 0
            assert all((row & m).bit_count() % 2 == 0 for m in masks)
            add(B, row)
        ranks.append(sum(bool(x) for x in B))
        if ranks[-1] == 460:
            break

    fs = list(features(swap(bytearray(F), 0, 1), norm))
    counts = Counter()
    for k in range(16):
        m = 0
        for i in range(4):
            if k >> i & 1:
                m ^= masks[i]
        counts[sum(a ^ ((w & m).bit_count() % 2) for w,a in fs)] += 1
    print("nu", nu, "ranks", ranks, "non-fourth-power counts",
          sorted(counts.items()), "excluded", ranks[-1] == 460 and 150 not in counts,
          flush=True)
```
