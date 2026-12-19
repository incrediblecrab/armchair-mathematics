```python
from itertools import combinations
from functools import lru_cache
from random import Random
from time import monotonic
import numpy as np

def masks(n, k):
    return [sum(1 << i for i in t) for t in combinations(range(n), k)]

def marks(A, s):
    return (sum(t) for t in combinations([1 << i for i in range(A.bit_length()) if A >> i & 1], s))

def near(u, v):
    A, X = u
    B, Y = v
    I = A & B
    return A == B or not I or (I.bit_count() == 1 and bool(X & Y & I))

# One Gray-code path at minimal n, simultaneously for EVERY mark count.
# First make an unmarked path of r-sets on 2r+1 labels. Odd vertices
# encode binary words. The support between two successive words omits
# the switching pair and takes the opposite choice in every other pair.
def gray_path(d, s):
    r = d - 1
    m = r - 1
    a, b, c = [1 << i for i in range(2*m, 2*m+3)]
    p, old = [], None
    for i in range(1 << m):
        w = i ^ (i >> 1)
        T = sum(1 << (2*j + ((w >> j) & 1)) for j in range(m))
        if old is not None:
            p.append(b | c | (((1 << (2*m))-1) ^ (T | old)))
        p.append(a | T)
        old = T
    x, y = 1 << (2*r+1), 1 << (2*r+2)
    if not s:
        return [(A | (x if i % 2 else y), 0) for i, A in enumerate(p)]
    return [(A | x, next(marks(A, s-1)) | x) for A in p]

for d in range(3, 10):
    for s in range(d+1):
        p = gray_path(d,s)
        assert len(set(p)) == len(p) == (1 << (d-1))-1
        assert all(A.bit_count()==d and X.bit_count()==s and X & A == X and
                   A.bit_length() <= 2*d+1 for A,X in p)
        assert all(near(p[i],p[j]) == (j == i+1) for i,j in combinations(range(len(p)),2))
print("Common Gray paths for all marks verified: orders 3,7,15,31,63,127,255 for d=3..9",flush=True)

# d=6: exact domination after quotienting both placements and robber
# types by cyclic permutation of [13]. Labels outside [13] never meet
# a cop, so their identities are irrelevant.
n, d = 13, 6
U = (1 << n)-1
def rot(x):
    return ((x << 1) & U) | (x >> (n-1))
def orbit(v):
    A, X = v
    for _ in range(n):
        yield (A,X)
        A, X = rot(A), rot(X)
def reps(xs):
    seen, ans = set(), []
    for v in xs:
        if v not in seen:
            ans.append(v)
            seen.update(orbit(v))
    return ans
def pack(z):
    return int.from_bytes(np.packbits(z,bitorder="little").tobytes(),"little")
def indices(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

for s in range(7):
    rng = Random(6060+s)
    V = [(A,X) for A in masks(n,d) for X in marks(A,s)]
    C = reps(V)
    R = reps((B,Y) for q in range(d+1) for B in masks(n,q)
             for j in range(max(0,s-d+q), min(s,q)+1) for Y in marks(B,j))
    B,Y = np.asarray(R,dtype=np.int32).T
    covers = []
    for v in C:
        hit = np.zeros(len(R), dtype=bool)
        for A,X in orbit(v):
            I = B & A
            hit |= (B==A) | (I==0) | (((I & (I-1))==0) & ((Y & X)!=0))
        covers.append(pack(hit))
    full = (1<<len(R))-1
    best = None
    for it in range(64):
        todo, picked = full, []
        while todo and (best is None or len(picked)<len(best)):
            gains = [(z & todo).bit_count() for z in covers]
            hi = max(gains)
            i = rng.choice([i for i,g in enumerate(gains) if g==hi])
            picked.append(i)
            todo &= ~covers[i]
        if not todo and (best is None or len(picked)<len(best)):
            best = picked
    todo = full
    for i in best:
        todo &= ~covers[i]
    assert not todo
    cap = n*len(best)
    print("d=6 s",s,"robber orbits",len(R),"cops",cap,"cop orbit seeds",[C[i] for i in best],flush=True)

    # Exact neighborhood bitsets, computed lazily. A randomized search
    # supplies a positive certificate only; failure is not path-freeness.
    B,Y = np.asarray(V,dtype=np.int32).T
    @lru_cache(maxsize=6000)
    def closed(i):
        A,X = V[i]
        I = A & B
        return pack((A==B) | (I==0) | (((I & (I-1))==0) & ((X & Y)!=0)))
    allv = (1<<len(V))-1
    target = cap+2
    longest = []
    deadline = monotonic()+22
    # Retain promising prefixes between attempts.
    while monotonic()<deadline and len(longest)<target:
        if len(longest)>8 and rng.randrange(8):
            p = longest[:rng.randint(2,len(longest)-3)]
        else:
            p = [0]
        free = allv ^ (1<<p[0])
        for u in p[:-1]:
            free &= ~closed(u)
        while len(p)<target:
            u = p[-1]
            cand = (free & closed(u)) & ~(1<<u)
            if not cand:
                break
            free &= ~closed(u)
            opts = list(indices(cand))
            if len(opts)>10:
                opts = rng.sample(opts,10)
            gains = [(closed(v) & free).bit_count() for v in opts]
            viable = [v for v,g in zip(opts,gains) if g]
            p.append(rng.choice(viable or opts))
        if len(p)>len(longest):
            longest=p
    P=[V[i] for i in longest]
    assert len(set(P))==len(P)
    assert all(near(P[i],P[j])==(j==i+1) for i,j in combinations(range(len(P)),2))
    print("s",s,"path order",len(P),"all k excluded",len(P)>=target,"path indices",longest,flush=True)
    closed.cache_clear()
```
