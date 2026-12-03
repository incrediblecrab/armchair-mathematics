```python
from collections import defaultdict
from itertools import product
from math import comb
from sympy import primerange

# The six-seed restriction used all four windows. Check whether the two
# even rows alone reach the same frontier, without that restriction.
n = 8199
cuts = sorted(n-int(p) for p in primerange(n-52, n+1))
assert cuts == [8, 20, 28, 32, 38, 52]
W = [(-1)**k * comb(n, k) for k in range(53)]
V = [w * (n-2*k)**2 for k, w in enumerate(W)]

def normalized(d):
    return next((v for v in d if v), 0) >= 0

def parts(a, b, p):
    entries = [(0, 0, ())]
    for k in range(a, b):
        w, v = W[k] % p, V[k] % p
        entries = [((x+t*w) % p, (y+t*v) % p, d+(t,))
                   for x, y, d in entries for t in (-1, 0, 1)]
    return entries

front = [()]
for r in cuts:
    p = n-r
    a = len(front[0])
    g = r+1-a
    h = min(range(min(g, 9)+1), key=lambda h: 3**h + len(front)*3**(g-h))
    mid = r+1-h
    table = defaultdict(list)
    for x, y, d in parts(mid, r+1, p):
        table[x,y].append(d)
    left = parts(a, mid, p)
    nxt = []
    for d in front:
        u = sum(t*w for t,w in zip(d,W)) % p
        v = sum(t*w for t,w in zip(d,V)) % p
        for x,y,l in left:
            for s in table.get(((-u-x) % p, (-v-y) % p), ()):
                e = d+l+s
                if normalized(e):
                    nxt.append(e)
    front = nxt
    assert len(front) == len(set(front))
    print("even rows only, cut", r, "normalized prefixes", len(front),
          "distinct nine-trit seeds", len({d[:9] for d in front}))
print("unrestricted even-only frontier at 52 equals the verified sieve input:",
      set(front) == {(0,)*53, (1,)*53})
if len(front) <= 30:
    for d in front:
        print("initial value", d[0], "changes",
              [(i,d[i]) for i in range(1,len(d)) if d[i]!=d[i-1]])
```
