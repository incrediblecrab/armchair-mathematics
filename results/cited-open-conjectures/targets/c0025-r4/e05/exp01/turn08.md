```python
from collections import Counter
from fractions import Fraction
from math import gcd
import numpy as np

# Reconstruct the cyclic columns and all eight ATLAS maximal rows of Sp6(2).
# Coordinates are (u0,v0,u1,v1,u2,v2); the form is u.v' + v.u'.
N = 1451520
V = range(64)
E = [1 << i for i in range(6)]
def swap(x):
    return ((x & 21) << 1) | ((x & 42) >> 1)

pair = np.array([[(swap(x) & y).bit_count() % 2 for y in V] for x in V],
                dtype=np.uint8)
A = np.empty((1, 0), dtype=np.uint8)
for i, e in enumerate(E):
    target = pair[E[:i], e]
    blocks = []
    for x in range(1, 64):
        old = A[np.all(pair[A, x] == target, axis=1)]
        if len(old):
            blocks.append(np.column_stack((old, np.full(len(old), x, dtype=np.uint8))))
    A = np.concatenate(blocks)
assert len(A) == N
del blocks, old

def linear_table(a):
    t = np.zeros((len(a), 64), dtype=np.uint8)
    for i in range(6):
        k = 1 << i
        t[:, k:2*k] = t[:, :k] ^ a[:, i, None]
    return t

P = np.empty((N, 64), dtype=np.uint8)
invbase = np.empty_like(A)
for b in range(0, N, 8192):
    t = linear_table(A[b:b+8192])
    P[b:b+len(t)] = t
    it = np.empty_like(t)
    it[np.arange(len(t))[:, None], t] = np.arange(64, dtype=np.uint8)
    invbase[b:b+len(t)] = it[:, E]

f = 64**np.arange(6, dtype=np.int64)
keys = A @ f
sort = np.argsort(keys)
sk = keys[sort]
assert np.all(sk[1:] > sk[:-1])
def lookup(k):
    j = np.searchsorted(sk, k)
    assert np.array_equal(sk[j], k)
    return sort[j]

def conjugacy_orbit(g):
    out = np.empty(N, dtype=np.int64)
    for b in range(0, N, 32768):
        t = P[b:b+32768]
        out[b:b+len(t)] = t[np.arange(len(t))[:, None], g[invbase[b:b+len(t)]]] @ f
    return lookup(np.unique(out))

labels = np.full(N, -1, dtype=np.int16)
identity = np.arange(64, dtype=np.uint8)
cols = []
while np.any(labels < 0):
    a = int(np.flatnonzero(labels < 0)[0])
    g = P[a].copy()
    powers = [identity]
    z = g
    while not np.array_equal(z, identity):
        powers.append(z)
        z = g[z]
    d = len(powers)
    generators = lookup(np.stack([v for k,v in enumerate(powers) if gcd(k,d) == 1])[:, E] @ f)
    c = len(cols)
    orbit = conjugacy_orbit(g)
    same = np.count_nonzero(np.isin(generators, orbit))
    assert N % len(orbit) == 0
    normal = (N // len(orbit)) * int(same)
    assert normal % d == 0 and N % normal == 0 and np.all(labels[orbit] == -1)
    diag = normal // d
    w, r = divmod(N * len(generators), d * diag)
    assert r == 0
    labels[orbit] = c
    for b in generators:
        if labels[b] != c:
            orbit = conjugacy_orbit(P[b])
            assert np.all(labels[orbit] == -1)
            labels[orbit] = c
    assert np.count_nonzero(labels == c) == w
    cols.append((g, d, diag, w))
assert sum(w for _,_,_,w in cols) == N
print("Sp6(2): cyclic classes", len(cols), "unrestricted mass", sum(t[3] for t in cols),
      flush=True)
del P, A, invbase, labels, sort, sk, keys

def space(*xs):
    s = {0}
    for x in xs:
        s |= {x ^ y for y in s}
    return tuple(sorted(s - {0}))

pts = {(x,) for x in range(1,64)}
iso2 = {space(x,y) for x in range(1,64) for y in range(x+1,64) if not pair[x,y]}
nd2 = {space(x,y) for x in range(1,64) for y in range(x+1,64) if pair[x,y]}
lag = {space(L[0], L[1], z) for L in iso2 for z in range(1,64)
       if z not in L and not pair[L[0],z] and not pair[L[1],z]}
quad = {tuple(x for x in range(1,64)
              if ((x & (x >> 1) & 21).bit_count() + int(pair[x,t])) % 2 == 0)
        for t in V}
plus = {Q for Q in quad if len(Q) == 35}
minus = {Q for Q in quad if len(Q) == 27}
assert list(map(len,(pts,iso2,nd2,lag,plus,minus))) == [63,315,336,135,36,28]

# The nonzero singular trace-zero split octonions have unique lifts
# (a,u;v,a) from V, with a=u.v. Vanishing product defines hexagon lines.
def dot(u,v):
    return (u & v).bit_count() % 2

def cross(u,v):
    return sum(((((u >> ((i+1)%3)) & (v >> ((i+2)%3))) ^
                  ((u >> ((i+2)%3)) & (v >> ((i+1)%3)))) & 1) << i for i in range(3))

def split(x):
    return tuple(sum(((x >> (2*i+j)) & 1) << i for i in range(3)) for j in (0,1))

def zero_product(x,y):
    u,v = split(x)
    w,z = split(y)
    a,b = dot(u,v),dot(w,z)
    return (a*b == dot(u,z) == dot(v,w) and
            (a*w ^ b*u ^ cross(v,z)) == 0 and
            (b*v ^ a*z ^ cross(u,w)) == 0)

hexagon = {L for L in iso2 if zero_product(L[0], L[1])}
assert len(hexagon) == 63

# A field-reduction spread of nine Lagrangians in F8^2. The trace
# pairing identifies the second F8 coordinate with the dual of the first.
def times(a,b):
    v = 0
    while b:
        if b & 1:
            v ^= a
        a = (a << 1) ^ (11 if a & 4 else 0)
        b >>= 1
    return v

def trace(a):
    b = times(a,a)
    r = a ^ b ^ times(b,b)
    assert r in (0,1)
    return r

def enc(a,b):
    return sum(((a >> i) & 1) << (2*i) | trace(times(1 << i,b)) << (2*i+1)
               for i in range(3))

spread = {tuple(sorted(enc(a,times(m,a)) for a in range(1,8))) for m in range(8)}
spread.add(tuple(sorted(enc(0,b) for b in range(1,8))))
assert len(spread) == 9 and spread <= lag

# All symplectic transvections generate Sp6(2).
T = [identity ^ (pair[:,v] * v) for v in range(1,64)]
def point_action(objects, p):
    loc = {s:i for i,s in enumerate(objects)}
    return [loc[tuple(sorted(int(p[x]) for x in s))] for s in objects]

def orbit(seed, maps, expected):
    seen = {seed}
    queue = [seed]
    for s in queue:
        for f in maps:
            u = tuple(sorted(f[i] for i in s))
            if u not in seen:
                seen.add(u)
                queue.append(u)
                assert len(seen) <= expected
    assert len(seen) == expected
    return queue

def direct(name, objects):
    objs = sorted(objects)
    orbit(objs[0], T, len(objs))
    marks = [sum(i == a for i,a in enumerate(point_action(objs,g))) for g,_,_,_ in cols]
    return name,len(objs),marks

def structure(name, domain, seed, expected):
    objs = sorted(domain)
    pos = {s:i for i,s in enumerate(objs)}
    seed = tuple(sorted(pos[s] for s in seed))
    arr = np.array(orbit(seed, [point_action(objs,t) for t in T], expected))
    marks = []
    for g,_,_,_ in cols:
        p = np.array(point_action(objs,g))
        marks.append(int(np.count_nonzero(np.all(np.sort(p[arr],axis=1) == arr, axis=1))))
    return name,expected,marks

rows = [direct(H,X) for H,X in [("O6-(2)",minus),("O6+(2)",plus),
            ("isotropic point",pts),("isotropic 2-space",iso2),("Lagrangian",lag),
            ("Sp2(2) x Sp4(2)",nd2)]]
rows += [structure("G2(2), split hexagon",iso2,hexagon,120),
         structure("PSL2(8):3, field spread",lag,spread,960)]
res = []
for H,k,m in rows:
    assert sum(v*t[3] for v,t in zip(m,cols)) == N
    assert next(v for v,t in zip(m,cols) if t[1]==1) == k
    omitted = [(c,d,diag,w) for c,((_,d,diag,w),v) in enumerate(zip(cols,m)) if not v]
    D = sum(t[-1] for t in omitted)
    res.append((Fraction(D,N), k, H, D, omitted))
for delta,k,H,D,omitted in sorted(res):
    print(H, "degree",k,"D",D,"delta",delta,"signed margin",325*D-89*N)
    if delta == min(r[0] for r in res) or 325*D <= 89*N:
        print("  omitted (column, order, diagonal mark, mass):", omitted)
print("minimum gap", min(r[0] for r in res)-Fraction(89,325))
```
