```python
from pathlib import Path
from tempfile import mkdtemp
import sys

work = Path(mkdtemp(prefix="cap11_"))
print("workspace:", work, flush=True)
src = r'''
import itertools as it
import math
from collections import Counter
from functools import lru_cache
import numpy as np

@lru_cache(None)
def geom(d):
    n = 3**d
    v = np.arange(n, dtype=np.int16)
    powers = 3**np.arange(d)
    digits = v[:,None] // powers % 3
    # Build by coordinates to avoid an n by n by d temporary.
    plus = np.zeros((n,n), dtype=np.int16)
    for i, t in enumerate(powers):
        col = digits[:,i]
        plus += ((col[:,None]+col)%3*t).astype(np.int16)
    neg = ((-digits%3) @ powers).astype(np.int16)
    return plus, neg, digits

@lru_cache(None)
def weights(p):
    return np.array(list(it.permutations(3**np.arange(p))), dtype=np.int32).T

# A marked affine basis is unordered. The other p columns are unordered
# too. Encode their barycentric coefficients as a sorted list of row words.
def key(E):
    if not E.shape[1]:
        return (0,)*len(E)
    a = np.sort(E @ weights(E.shape[1]), axis=0)
    if a.shape[1] == 1:
        return tuple(map(int,a[:,0]))
    k = np.lexsort(a[::-1])[0]
    return tuple(map(int,a[:,k]))

def decode(K,p):
    return np.array(K)[:,None] // (3**np.arange(p)) % 3

def unpack(K,p):
    d = len(K)-1
    E = decode(K,p)
    return (0,*(3**i for i in range(d)),
            *map(int, (3**np.arange(d)) @ E[1:]))

def orbit(K,p):
    seen = {K}
    stack = [K]
    while stack:
        E = decode(stack.pop(),p)
        for i,j in zip(*E.nonzero()):
            x = E[:,j].copy()
            F = E.copy()
            F[:,j] = 0
            F[i,j] = 1
            r = (x[i]*F[i])%3  # inverse of 1 or 2 in F_3 is itself
            F -= x[:,None]*r
            F[i] = r
            z = key(F%3)
            if z not in seen:
                seen.add(z)
                stack.append(z)
    return seen

def getcores(d):
    s = d+1
    add,neg,digs = geom(d)
    bary = np.column_stack(((1-digs.sum(axis=1))%3,digs))
    reps = [(0,)*s]
    for p in range(1,10-s):
        marked_seen = set()
        nxt = []
        for K in reps:
            E = decode(K,p-1)
            U = unpack(K,p-1)
            counts = Counter(U)
            pts = sorted(counts)
            # At most one repeated pair value, occurring in exactly two pairs;
            # otherwise the core already has two disjoint zero triples.
            forbidden = {int(neg[add[a,b]]) for a,b in it.combinations(pts,2)}
            if len(pts) < len(U):
                forbidden.update(pts)
            for x,col in enumerate(bary):
                if x in forbidden:
                    continue
                if any(K[i]==K[i+1] and col[i]>col[i+1] for i in range(s-1)):
                    continue
                z = key(np.column_stack((E,col)))
                if z not in marked_seen:
                    orb = orbit(z,p)
                    marked_seen.update(orb)
                    nxt.append(min(orb))
        reps = sorted(nxt)
    return [unpack(K,9-s) for K in reps]

def layers(seq,d,limit=18):
    add,neg,_ = geom(d)
    dp = np.zeros((limit+1,len(neg)),dtype=np.int64)
    dp[0,0] = 1
    for i,x in enumerate(seq):
        top = min(i+1,limit)
        dp[1:top+1] += dp[:top,add[neg[x]]]
    return dp

def prune_core(U,d):
    seq = U+U
    add,neg,_ = geom(d)
    R = layers(seq,d,15)
    if R[15,0]:
        return "core 15"
    mult = Counter(seq)
    for c,m in mult.items():
        if m < 3:
            continue
        rem = tuple(x for x in seq if x!=c)
        A = layers(rem,d,6)
        if A[3,0] or A[6,0]:
            return "disjoint 3+3 or 3+6"
        for t in range(max(1,6-m),m+2):
            target = (0,c,neg[c])[t%3]
            if A[t,target]:
                return "transfer to six copies"
    return "open"

def indexed(U,W,d):
    add,neg,_ = geom(d)
    R = layers(U+U,d,15)
    vals = np.zeros(1,dtype=np.int16)
    sizes = np.zeros(1,dtype=np.int8)
    for x in W:
        vals = np.concatenate((vals,add[x,vals]))
        sizes = np.concatenate((sizes,sizes+1))
    bysize = [int(R[15-j,neg[vals[sizes==j]]].sum()) for j in range(len(W)+1)]
    return bysize

def cap(pts,d):
    add,neg,_ = geom(d)
    pts = set(pts)
    return all(int(neg[add[a,b]]) not in pts for a,b in it.combinations(pts,2))
'''
(work/"core.py").write_text(src)
sys.path.insert(0,str(work))
from core import *
import pickle, time

# Positive control at the exact requested parity and length.
U = (0,)*7+(1,3)
W = (0,)+tuple(x for i in range(2,7) for x in (3**i,3**i+1))
assert len(U+U+W)==29 and sum(v%2 for v in Counter(U+U+W).values())==11
assert cap(U+W,7)
by = indexed(U,W,7)
assert sum(by)==layers(U+U+W,7,15)[15,0]==1
print("control N15 by singleton size:", by, flush=True)

# Affine dimension at least 3: a core not already pruned needs >=8
# distinct points, while a cap in the affine plane has at most 4.
for d in (7,6,5,4,3):
    start = time.monotonic()
    cores = getcores(d)
    groups = {}
    for u in cores:
        groups.setdefault(prune_core(u,d),[]).append(u)
    (work/f"d{d}.pkl").write_bytes(pickle.dumps(groups))
    print("dimension",d,"raw orbits",len(cores),
          {k:len(v) for k,v in groups.items()},
          "seconds",round(time.monotonic()-start,2),flush=True)
```
