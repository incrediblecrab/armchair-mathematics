```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from random import Random
import numpy as np

# Natural D4 module over F8 = F2[x]/(x^3+x+1), basis e1,...,e4,f1,...,f4.
def mul(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        b >>= 1
        a <<= 1
        if a & 8:
            a ^= 11
    return c

M = [[mul(a, b) for b in range(8)] for a in range(8)]
inv = [0] + [M[a].index(1) for a in range(1, 8)]
roots = {}
for i, j in combinations(range(4), 2):
    for sign in (-1, 1):
        v = [0]*4
        v[i], v[j] = 1, sign
        a = v[0]
        b = a + v[1]
        k = (a, b, (b+v[2]-v[3])//2, (b+v[2]+v[3])//2)
        roots[k] = (i, j, j+4, i+4) if sign == -1 else (i, j+4, j, i+4)

def trial(k):
    return (k[3], k[1], k[0], k[2])

def orbit(k):
    return tuple(dict.fromkeys((k, trial(k), trial(trial(k)))))

def rootword(k, t, negative=False):
    w = []
    for r in orbit(k):
        a,b,c,d = roots[r]
        if negative:
            a,b,c,d = b,a,d,c
        w.append((a,b,c,d,t))
        t = M[t][t]
    return tuple(w)

outer, central = (1,0,0,0), (0,1,0,0)
ambient = [rootword(k,t,neg) for k in (outer,central)
           for t in ((1,2,4) if k == outer else (1,))
           for neg in (False,True)]
positive = [rootword(k,t) for k in roots if k == min(orbit(k))
            for t in ((1,) if len(orbit(k)) == 1 else (1,2,4))]

def weyl(t):
    return rootword(outer,t) + rootword(outer,inv[t],True) + rootword(outer,t)

def pivot(v):
    return next(i for i, x in enumerate(v) if x)

def unit(v):
    return tuple(M[inv[v[pivot(v)]]][x] for x in v)

def addmul(a, t, b):
    return tuple(x ^ M[t][y] for x,y in zip(a,b))

def act(space, w):
    rows = []
    for v in space:
        v = list(v)
        for a,b,c,d,t in w:
            v[a] ^= M[t][v[b]]
            v[c] ^= M[t][v[d]]
        rows.append(v)
    if len(rows) == 1:
        return (unit(rows[0]),)
    a,b = rows
    if pivot(b) < pivot(a):
        a,b = b,a
    a = unit(a)
    b = unit(addmul(b,b[pivot(a)],a))
    return (addmul(a,a[pivot(b)],b), b)

def model(dim, n):
    start = tuple(tuple(int(i == j) for j in range(8)) for i in range(dim))
    vertices, index = [start], {start:0}
    for v in vertices:
        for w in ambient:
            u = act(v,w)
            if u not in index:
                assert len(vertices) < n
                index[u] = len(vertices)
                vertices.append(u)
    assert len(vertices) == n
    # Positive root groups, negative Levi root groups, and the split torus.
    levi = outer if dim == 2 else central
    hwords = positive + [rootword(levi,t,True)
                         for t in ((1,2,4) if levi == outer else (1,))]
    if levi == central:
        hwords.append(weyl(2) + weyl(1))
    gens = [[index[act(v,w)] for v in vertices] for w in hwords]
    assert all(p[0] == 0 and len(set(p)) == n for p in gens)
    return gens

def stabilizer_table(gens, n, N):
    # Enumerate H by images of a tuple; reaching |G|/n certifies a base.
    rng = Random(n)
    base = ()
    while True:
        base += tuple(rng.sample(range(1,n),5))
        states, ids = [base], {base:0}
        R = np.empty((N,len(gens)), dtype=np.int32)
        parent = np.zeros(N,dtype=np.int32)
        edge = np.zeros(N,dtype=np.int16)
        levels = []
        lo, hi = 0, 1
        maps = [p.__getitem__ for p in gens]
        while lo < hi:
            for i in range(lo,hi):
                b = states[i]
                for j, f in enumerate(maps):
                    c = tuple(map(f,b))
                    h = ids.get(c)
                    if h is None:
                        h = len(states)
                        assert h < N
                        ids[c] = h
                        states.append(c)
                        parent[h], edge[h] = i,j
                    R[i,j] = h
            lo,hi = hi,len(states)
            if lo < hi:
                levels.append((lo,hi))
        if hi == N:
            return R,parent,edge,levels
        assert len(base) < 30, ("stabilizer order not reached",hi,N)

def run(dim,n):
    order = 211341312
    N = order//n
    gens = model(dim,n)
    R,parent,edge,levels = stabilizer_table(gens,n,N)
    # R[h,j]=h*s_j. Left multiplication commutes with every right edge.
    conj = np.empty_like(R)
    left = np.empty(N,dtype=np.int32)
    for j in range(len(gens)):
        left[0] = R[0,j]
        for lo,hi in levels:
            left[lo:hi] = R[left[parent[lo:hi]],edge[lo:hi]]
        conj[left,j] = R[:,j]  # s_j*h maps to h*s_j under conjugation
    del R
    points = np.arange(n)
    perms = np.asarray(gens)
    seen = bytearray(N)
    cert = Counter()
    for rep in range(N):
        if seen[rep]:
            continue
        seen[rep] = 1
        stack, size = [rep], 0
        while stack:
            i = stack.pop()
            size += 1
            for z in conj[i]:
                if not seen[z]:
                    seen[z] = 1
                    stack.append(z)
        word = []
        i = rep
        while i:
            word.append(edge[i])
            i = parent[i]
        p = points
        for j in reversed(word):
            p = perms[j,p]
        F = int(np.count_nonzero(p == points))
        assert F > 0
        cert[size,F] += 1
    assert sum(m*s for (s,f),m in cert.items()) == N
    assert sum(m*s*f for (s,f),m in cert.items()) == 4*N  # rank of each action
    delta = 1 - sum(Fraction(m*s,N*f) for (s,f),m in cert.items())
    print("degree, |H|, #H-classes:", n,N,sum(cert.values()))
    print("(class size, fixed points, multiplicity):",
          sorted((s,f,m) for (s,f),m in cert.items()))
    print("derangements, delta, delta-3/13, delta-89/325:",
          order*delta, delta, delta-Fraction(3,13), delta-Fraction(89,325),
          flush=True)

run(2,819)
run(1,2457)
```
