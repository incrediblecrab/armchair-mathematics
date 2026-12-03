```python
from functools import cache
from itertools import combinations_with_replacement
from math import comb
import numpy as np

def descriptions(n, k):
    # A corner (t,x) means at least t ones in the first t+x positions.
    yield ()
    for t in range(1, k + 1):
        for x in range(n - k):
            yield ((t, x),)
            for s in range(t + 1, k + 1):
                for y in range(x + 1, n - k):
                    yield ((t, x), (s, y))

def minimum(n, k, C, l, D):
    return max([0, k + l - n] +
               [min(u - x, t - v) for t, x in C for u, v in D])

@cache
def tail(d, e, h, j0):
    return sum(comb(d, j) * comb(e, h-j)
               for j in range(max(0, h-e, j0), min(h, d) + 1))

def weight(n, k, C):
    if not C:
        return comb(n, k)
    t, x = C[0]
    s, y = C[-1]
    a, b = t+x, s+y
    return sum(comb(a, i) * tail(b-a, n-b, k-i, s-i)
               for i in range(t, min(a, k) + 1))

for n in range(2, 9):
    layers = []
    observed = set()
    for k in range(n + 1):
        rank = [z for z in range(1 << n) if z.bit_count() == k]
        for C in descriptions(n, k):
            members = tuple(z for z in rank if all(
                (z & ((1 << (t+x))-1)).bit_count() >= t for t, x in C))
            assert members and members not in observed
            observed.add(members)
            assert len(members) == weight(n, k, C)
            layers.append((k, C, members))
    # Independently enumerate raw breakpoints, including redundant constraints.
    raw = set()
    for k in range(n + 1):
        rank = [z for z in range(1 << n) if z.bit_count() == k]
        for a in range(1, n):
            for b in range(a+1, n+1):
                for t in range(min(a,k)+1):
                    for s in range(min(b,k)+1):
                        raw.add(tuple(z for z in rank
                                      if (z & ((1<<a)-1)).bit_count() >= t
                                      and (z & ((1<<b)-1)).bit_count() >= s))
    assert raw == observed
    for (k,C,A), (l,D,B) in combinations_with_replacement(layers, 2):
        i = minimum(n,k,C,l,D)
        assert i == min((f & g).bit_count() for f in A for g in B)
        assert n-k-l+i == min(n-(f | g).bit_count() for f in A for g in B)
    print("small n, distinct layers, checked pairs:", n, len(layers),
          len(layers)*(len(layers)+1)//2)

n = 30
def H(d):
    return sum(comb(d,j) for j in range(d//2+1, d+1))
products = [(H(a)*H(b)*(1 << (n-a-b)), a,b)
            for a in range(2,n,2) for b in range(2,n-a+1,2)]
M = max(z[0] for z in products)
print("product maximum and maximizing splits:", M,
      [(a,b) for w,a,b in products if w == M])

K = list(range(2,29))
L = {}
for k in K:
    rows = []
    for C in descriptions(n,k):
        if minimum(n,k,C,k,C) >= max(2,2*k-28):
            (t,x),(s,y) = C[0],C[-1]
            rows.append((weight(n,k,C), t,x,s,y))
    L[k] = np.array(sorted(rows, reverse=True), dtype=np.int64).reshape(-1,5)

print("distinct nonempty layers, all ranks:",
      sum(1 for k in range(n+1) for _ in descriptions(n,k)))
print("self-compatible layers by rank 2..28:", [len(L[k]) for k in K])

def support_table(A):
    # T[u,v+1]: largest surviving weight with some corner (s,y)
    # satisfying s>=u and y<=v. Column zero handles v<0.
    T = np.zeros((32,32),dtype=np.int64)
    for i,j in ((1,2),(3,4)):
        np.maximum.at(T, (A[:,i], A[:,j]+1), A[:,0])
    T = np.maximum.accumulate(T[::-1],axis=0)[::-1]
    return np.maximum.accumulate(T,axis=1)

def bound_for(k,A,tables):
    bound = A[:,0].copy()
    for l,T in tables.items():
        if l == k:
            continue
        d = max(2,k+l-28)
        a = T[np.minimum(31,A[:,2]+d), np.maximum(0,A[:,1]-d+1)]
        b = T[np.minimum(31,A[:,4]+d), np.maximum(0,A[:,3]-d+1)]
        bound += np.maximum(a,b)
    return bound

print("initial sum of independent rank maxima:",sum(int(L[k][0,0]) for k in K))
for it in range(100):
    tables = {k:support_table(L[k]) for k in K}
    bounds = {k:bound_for(k,L[k],tables) for k in K}
    kept = {k:L[k][bounds[k] > M] for k in K}
    old, new = sum(map(len,L.values())), sum(map(len,kept.values()))
    print("pass, before, after, largest conditioned bound:", it+1, old, new,
          max((int(v.max()) for v in bounds.values() if len(v)),default=0))
    L = kept
    if old == new or new == 0:
        break
print("surviving candidates by rank:",[len(L[k]) for k in K])
print("surviving rank maxima:",[int(L[k][0,0]) if len(L[k]) else 0 for k in K])
```
