```python
from itertools import product
from functools import lru_cache
from collections import Counter
import numpy as np

def orbit(x, y):
    x, y = sorted((x, y))
    if y < 6:
        return min(y-x, 6-y+x)
    if x < 6:
        return 7 if y == 9 else 4 + (y-6-x) % 3
    if y < 9:
        return 8 + int(x != y)
    return 11 if x == 9 else 10

control = 0x412

def canonical(p):
    d = {}
    return tuple(d.setdefault(v, len(d)) for v in p)

@lru_cache(None)
def layout(n, q):
    parts = [()]
    for _ in range(q+1):
        parts = [p+(f,) for p in parts
                 for f in range(min(n, max(p, default=-1)+2))]
    index = {p:j for j,p in enumerate(parts)}
    # Cross-frame destinations, up to permutations fixing the current labels.
    dest = []
    for i in range(q+1):
        by_source = []
        for p in parts:
            by_source.append(sorted({
                index[canonical(p[:i]+(f,)+p[i+1:])]
                for f in range(min(n,max(p)+2)) if f != p[i]
            }))
        dest.append(by_source)
    shape = (len(parts),)+(10,)*(q+1)
    types = np.ogrid[(slice(10),)*(q+1)]
    terminal = np.zeros(shape, dtype=bool)
    for h,p in enumerate(parts):
        for i in range(q):
            if p[i] == p[-1]:
                terminal[h] |= types[i] == types[-1]
    groups = {}
    for h,p in enumerate(parts):
        groups.setdefault(p[:-1], []).append(h)
    return dest, terminal, groups

def move_rows(mask, allow_pass):
    return [tuple(y for y in range(10)
                  if mask & (1 << orbit(x,y)) or (allow_pass and x == y))
            for x in range(10)]

@lru_cache(None)
def game(n, mask, q):
    dest, terminal, groups = layout(n,q)
    internal = move_rows(control, True)
    cross = move_rows(mask, False)

    def exists(W, i):
        # Pull back by one player's move. In each target partition the
        # coordinates retain their player identities; only frames are renamed.
        X = np.moveaxis(W, i+1, 0)
        same = np.empty_like(X)
        other = np.zeros_like(X)
        for t in range(10):
            np.copyto(same[t], X[internal[t][0]])
            for y in internal[t][1:]:
                same[t] |= X[y]
            for y in cross[t]:
                other[t] |= X[y]
        result = np.moveaxis(same, 0, i+1)
        other = np.moveaxis(other, 0, i+1)
        for h,ds in enumerate(dest[i]):
            for d in ds:
                result[h] |= other[d]
        return result

    W = terminal.copy()
    rounds = 0
    while True:
        for p,idx in groups.items():
            good = W[idx].all(axis=-1).all(axis=0)
            if good.any():
                ts = tuple(map(int,np.argwhere(good)[0]))
                return rounds, tuple(zip(p,ts))
        # Capture immediately after the cops move, or win on every robber reply.
        V = terminal | ~exists(~W,q)
        for i in reversed(range(q)):
            V = exists(V,i)
        assert not np.any(W & ~V)
        if np.array_equal(V,W):
            return -1, None
        W = V
        rounds += 1

assert game(1,control,2) == (-1,None)
assert game(1,control,3)[0] == 1
for n in (2,3,4,5):
    print("control", n, "two cops / three cops",
          game(n,control,2), game(n,control,3), flush=True)

hard = {
    2: "212 213 214 216 21c 412 413 414 416 41c c12 c14 c16",
    3: "412 413 416 c12 c16",
    4: "212 213 216 312 313 316 370 375 376 377 37a 37b 37e 37f 412 413 416 88a 88b 88f c12 c16"
}
for n in range(2,7):
    masks = [int(s,16) for s in hard[min(n,4)].split()]
    # Four current tokens plus one new frame suffice for every submove.
    answers = {m:game(min(n,5),m,3) for m in masks}
    print("width", n, "previously unresolved", len(masks),
          "optimal capture rounds histogram", sorted(Counter(v[0] for v in answers.values()).items()),
          "three-cop losses", [hex(m) for m,v in answers.items() if v[0]<0],
          flush=True)
```
