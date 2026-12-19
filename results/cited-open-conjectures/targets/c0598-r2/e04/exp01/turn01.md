```python
from pathlib import Path
from tempfile import mkdtemp
from itertools import combinations
from collections import Counter
import shutil

work = Path(mkdtemp(prefix="sivaraman22-", dir=".")).resolve()
source = r'''
from itertools import combinations
from functools import lru_cache
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(H, A):
    n = len(H)
    return tuple(s | (((A >> i) & 1) << n) for i,s in enumerate(H)) + (A,)

def paths(H, k):
    full = (1 << len(H))-1
    def grow(p, available):
        if len(p) == k:
            yield tuple(p)
            return
        i = p[-1]
        for j in bits(H[i] & available):
            yield from grow(p+[j], available & ~H[i] & ~(1 << j))
    for i in range(len(H)):
        yield from grow([i], full ^ (1 << i))

@lru_cache(None)
def truth(n):
    size = 1 << n
    all_masks = (1 << size)-1
    yes = tuple(all_masks // ((1 << (1 << i))+1) << (1 << i) for i in range(n))
    return all_masks, yes

def extensions(H, leaf=False):
    # Patterns on the five old vertices of a new induced P6:
    # P5, P4 + P1, or P3 + P2. Each component attaches at one endpoint.
    n = len(H)
    full, yes = truth(n)
    allowed = full
    def forbid(sub, pos):
        nonlocal allowed
        bad = full
        for v in bits(pos):
            bad &= yes[v]
        for v in bits(sub ^ pos):
            bad &= ~yes[v]
        allowed &= ~bad
    for p in paths(H,5):
        S = sum(1 << v for v in p)
        forbid(S,1 << p[0])
    for p in paths(H,4):
        S = sum(1 << v for v in p)
        if leaf:
            # New entrance x with private neighbor g: g-x-a-b-c-d.
            forbid(S,1 << p[0])
        outside = ((1 << n)-1) & ~S
        for v in p:
            outside &= ~H[v]
        for w in bits(outside):
            forbid(S | (1 << w), (1 << p[0]) | (1 << w))
    for p in paths(H,3):
        S = sum(1 << v for v in p)
        outside = ((1 << n)-1) & ~S
        for v in p:
            outside &= ~H[v]
        for u in bits(outside):
            for v in bits(H[u] & outside):
                forbid(S | (1 << u) | (1 << v), (1 << p[0]) | (1 << u))
    return allowed

def game(H, nr, cops, full_fixed_point=False):
    # Robber confined to vertices 0,...,nr-1. Return earliest winning
    # opening and number of cop turns, or fixed-point evasion statistics.
    n = len(H)
    U = (1 << nr)-1
    N = [s | (1 << i) for i,s in enumerate(H)]
    dest = [list(bits(m)) for m in N]
    single = np.array([U & ~s for s in N],dtype=np.uint32)
    shape = (n,)*cops
    safe = np.full(shape,U,dtype=np.uint32)
    for j in range(cops):
        safe &= single.reshape((1,)*j+(n,)+(1,)*(cops-1-j))
    expand = np.zeros(1 << nr,dtype=np.uint32)
    for i in range(nr):
        expand[1<<i:2<<i] = expand[:1<<i] | (N[i] & U)
    E = safe.copy()
    turns = 1
    while True:
        opening = np.argwhere(E == 0)
        if len(opening) and not full_fixed_point:
            return ("win", turns,tuple(map(int,opening[0])))
        F = expand[E]
        for j in range(cops):
            T = np.moveaxis(F,j,0)
            F = np.moveaxis(np.stack([np.bitwise_and.reduce(T[d],axis=0) for d in dest]),0,j)
        F &= safe
        if np.array_equal(F,E):
            return ("fixed", turns, len(opening),int(np.min(E.astype(int))) if E.size else 0,
                    sum(int(m).bit_count() for m in E.flat))
        E = F
        turns += 1

def petersen():
    pairs = list(combinations(range(5),2))
    return tuple(sum(1 << j for j,b in enumerate(pairs) if set(a).isdisjoint(b)) for a in pairs)
'''
with (work/"search.py").open("x") as f:
    f.write(source)
exec(source)
P = petersen()
print("Work:", work)
print("Local enumeration tools:", {s:shutil.which(s) for s in ("geng","nauty-geng","g++","clang++")})
print("Petersen core, induced P6 count:", sum(1 for _ in paths(P,6)))
print("Unrestricted two- and three-cop games:", game(P,10,2),game(P,10,3))
ordinary = set(bits(extensions(P)))
leaf = set(bits(extensions(P,leaf=True)))
brute = {a for a in range(1024) if next(paths(add(P,a),6),None) is None}
assert ordinary == brute
assert leaf == {a for a in ordinary if next(paths(add(add(P,a),1<<10),6),None) is None}
print("Single-vertex types on the core, by size:", sorted(Counter(a.bit_count() for a in ordinary).items()))
print("Types with private guard, by size:", sorted(Counter(a.bit_count() for a in leaf).items()))
for delta in (7,8):
    counts = Counter()
    for a in sorted(leaf):
        if not 0 < a.bit_count() < delta:
            continue
        outcome = game(add(P,a),10,2)
        counts[outcome[:2]] += 1
    print("Nonempty entrance types, two mobile cops restricted only on robber side, delta",delta,dict(counts))
```

