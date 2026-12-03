```python
from itertools import product
from collections import Counter
from hashlib import sha256
import numpy as np

V = list(product(range(3), range(3), range(3), range(2)))
idx = {v: i for i, v in enumerate(V)}
n = len(V)
M = np.array([[idx[(a+x)%3, (b+y)%3, (c+z+a*y)%3, d^w]
               for x,y,z,w in V] for a,b,c,d in V], dtype=np.intp)
inv = np.argmax(M == 0, axis=1)
assert np.all(M[inv, np.arange(n)] == 0)
L = M[inv]  # L[r,x] = r^{-1}x, applied to every cop together
u = idx[1,0,0,0]
conj = M[M[u], inv[u]]
blocks, seen = [], {0}
for i in range(1,n):
    if i not in seen:
        b = {i, int(inv[i])}
        b |= {int(conj[j]) for j in b}
        b |= {int(conj[j]) for j in b}
        assert b.isdisjoint(seen) and {int(inv[j]) for j in b} == b
        blocks.append(sorted(b))
        seen |= b
assert [min(b) for b in blocks] == [1,2,3,6,7,18,19,20,21,22,23,24,25,30,31]

reps = [(5456,3,18),(5458,3,20),(10572,3,24),(10928,3,24),(11592,1,24),
        (13648,3,24),(20496,1,18),(20498,1,20),(20528,3,20),(20530,3,22),
        (20656,3,22),(20658,3,24),(20820,3,24),(21168,1,24),(21840,1,24)]

def game(S, k):
    # W[x1,...,xk]: robber at identity, cops to move, capture within t cop moves.
    shape = (n,)*k
    captured = np.zeros(shape, dtype=bool)
    for axis in range(k):
        captured[(slice(None),)*axis + (0,)] = True
    W = captured.copy()
    replies = [np.ix_(*([L[r]]*k)) for r in S]
    starts = [np.ix_(p[:1], *([p]*(k-1))) for p in L]
    t = 0
    while True:
        t += 1
        # After the cops move: capture now, or win against every robber reply.
        T = W.copy()  # robber passes
        for ix in replies:
            T &= W[ix]
        T |= captured
        # Existential simultaneous cop move, one coordinate at a time.
        for axis in range(k):
            Y = T.copy()  # this cop passes
            for s in S:
                Y |= np.take(T, M[:,s], axis=axis)
            T = Y
        assert np.all(T | ~W)
        if t == 1:
            closed = [0] + S
            immediate = np.zeros(shape, dtype=bool)
            for axis in range(k):
                immediate[(slice(None),)*axis + (closed,)] = True
            assert np.array_equal(immediate, T)

        # First cop at identity; quantify over ALL robber starts.
        good = np.ones((1,) + (n,)*(k-1), dtype=bool)
        for ix in starts:
            good &= T[ix]
        if good.any():
            placement = tuple(map(int, np.argwhere(good)[0]))
            assert all(T[tuple(L[r,x] for x in placement)] for r in range(n))
            return ("win", t, placement)
        if np.array_equal(T, W):
            # Complement is closed for evasion, and good is empty for every placement.
            safe = ~W
            digest = sha256(np.packbits(safe.ravel(), bitorder="little").tobytes()).hexdigest()
            return ("evade", t-1, int(safe.sum()), digest[:16])
        W = T

hist = Counter()
for mask, mult, degree in reps:
    S = sorted(s for i,b in enumerate(blocks) if mask >> i & 1 for s in b)
    assert len(S) == degree
    results = [game(S,k) for k in (1,2,3)]
    cn = next((k for k,res in enumerate(results,1) if res[0] == "win"), ">3")
    hist[cn] += mult
    print("mask",mask,"weight",mult,"c",cn,"games",results,flush=True)
print("exact cop numbers among the 35 undominated P6-free masks:", dict(hist))
```
