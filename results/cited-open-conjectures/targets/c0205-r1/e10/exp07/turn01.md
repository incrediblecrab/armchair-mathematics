```python
import itertools as it
import random
from collections import Counter
import numpy as np
from scipy.optimize import linear_sum_assignment

rng = random.Random(261014979)
cache = {}

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x -= b

def transpose(B):
    C = [0] * len(B)
    for i, row in enumerate(B):
        for j in bits(row):
            C[j] |= 1 << i
    return C

def unions(rows):
    a = np.zeros(1 << len(rows), dtype=np.int32)
    for i, r in enumerate(rows):
        m = 1 << i
        np.bitwise_or(a[:m], r, out=a[m:2*m])
    return a

def expansion(B):
    n = len(B)
    if n not in cache:
        pc = np.fromiter((i.bit_count() for i in range(1 << n)), np.int8)
        valid = (pc >= 1) & (pc <= n-3)
        cache[n] = pc, valid, valid & (pc > 1) & (pc < n-3)
    pc, valid, middle = cache[n]
    m = n // 2
    N = (unions(B[m:])[:, None] | unions(B[:m])[None, :]).ravel()
    slack = pc[N] - pc
    if np.any((slack < 3) & valid):
        return None
    C = transpose(B)
    lowR = sum(1 << j for j, c in enumerate(C) if c.bit_count() == 4)
    # F consists of edges not yet marked. Singleton tight sets mark low
    # rows; complements of three other predecessors mark low columns.
    F = [0 if r.bit_count() == 4 else r & ~lowR for r in B]
    for u0 in np.flatnonzero(middle & (slack == 3)):
        u = int(u0)
        for i in bits(u):
            for j in bits(F[i]):
                if (C[j] & u) == 1 << i:
                    F[i] ^= 1 << j
    return F

def edges(B):
    return [(i, j) for i, row in enumerate(B) for j in bits(row)]

def assignment(B, F, squares=(), minimal_first=False):
    n = len(B)
    C = transpose(B)
    bad = [sum(1 << j for j in bits(row)
               if row.bit_count() == C[j].bit_count() == 4)
           for row in B]
    w = np.full((n, n), 10000, dtype=int)
    nf = sum(r.bit_count() for r in F)
    for i, j in edges(B):
        b, f = (bad[i] >> j) & 1, (F[i] >> j) & 1
        w[i, j] = b - (n+1)*f if minimal_first else (n+1)*b - f
    cases = it.product(*squares) if squares else [()]
    best = None
    for fixed in cases:
        v = w.copy()
        if squares:
            v[:8, :8] = 10000
            v[8:, 8:] = 10000
        for i, j in fixed:
            v[i, :] = 10000
            v[:, j] = 10000
            v[i, j] = w[i, j]
        I, J = linear_sum_assignment(v)
        if max(v[I, J]) == 10000:
            continue
        M = tuple(map(int, J))
        nb = sum((bad[i] >> j) & 1 for i, j in enumerate(M))
        miss = nf - sum((F[i] >> j) & 1 for i, j in enumerate(M))
        key = (miss, nb) if minimal_first else (nb, miss)
        if best is None or key < best[0]:
            best = key, M
    return best

def verify(B, M):
    n = len(B)
    inv = {j:i for i,j in enumerate(M)}
    A = [sum(1 << inv[j] for j in bits(r) if j != M[i]) for i,r in enumerate(B)]
    full = (1 << n)-1
    deletions = [sum(1 << i for i in q)
                 for d in range(3) for q in it.combinations(range(n), d)]
    def reaches(T, alive):
        seen = front = alive & -alive
        while front:
            nxt = 0
            for i in bits(front):
                nxt |= T[i]
            front = nxt & alive & ~seen
            seen |= front
        return seen == alive
    def passes(T):
        R = transpose(T)
        return sum(reaches(T, full ^ s) and reaches(R, full ^ s) for s in deletions)
    base = passes(A)
    assert base == len(deletions)
    removable = []
    for i,j in edges(A):
        A[i] ^= 1 << j
        if passes(A) == base:
            removable.append((i,j))
        A[i] ^= 1 << j
    R = transpose(A)
    joint = [i for i in range(n) if A[i].bit_count() == R[i].bit_count() == 3]
    print("verified: SCC deletion sets", base, "joint", joint, "removable", removable)
    if not joint and not removable:
        F = expansion(B)
        print("COUNTEREXAMPLE digraph rows", A)
        for i,j in edges(A):
            target = M[j]
            reduced = list(B)
            reduced[i] ^= 1 << target
            for u in range(1,1 << n):
                if not (u >> i & 1) or u.bit_count() > n-3:
                    continue
                nbr = 0
                for a in bits(u):
                    nbr |= reduced[a]
                s = sum(1 << inv[b] for b in bits(nbr)) & ~u
                if s.bit_count() == 2 and not ((u|s) >> j & 1):
                    print("witness tail,head,U,S", i,j,u,s)
                    break
            else:
                raise AssertionError("missing separator")
    return len(joint), len(removable)

L = [range(6), range(6,11), range(11,16)]
R = [range(5), range(5,11), range(11,16)]
ports = [(L[t][a],R[(t+1)%3][a]) for t,p in enumerate((4,3,3)) for a in range(p)]
internal = [(i,j) for l,r in zip(L,R) for i in l for j in r]
def make(n, E):
    B = [0]*n
    for i,j in E:
        B[i] |= 1 << j
    return B

# Fixed port endpoints lose no generality under independent cell-shore relabelings.
fullB = make(16, ports + internal)
hist1 = Counter()
best1 = None
for trial in range(140):
    B = fullB.copy()
    w = np.full((16,16), 1e5)
    for i,j in edges(B):
        w[i,j] = rng.random()
    I,J = linear_sum_assignment(w)
    M0 = tuple(map(int,J))
    assert max(w[I,J]) < 1e5
    while True:
        F = expansion(B)
        assert F is not None
        cand = [(i,j) for i,j in edges(F) if j != M0[i] and (i,j) not in ports]
        if not cand:
            break
        C = transpose(B)
        inv0 = {j:i for i,j in enumerate(M0)}
        def penalty(e):
            i,j = e
            return (int(B[i].bit_count()==5 and C[M0[i]].bit_count()==4)
                    + int(C[j].bit_count()==5 and B[inv0[j]].bit_count()==4))
        if trial % 4:
            p = min(map(penalty,cand))
            cand = [e for e in cand if penalty(e)==p]
        i,j = rng.choice(cand)
        B[i] ^= 1 << j
    # Reoptimize over all matchings, not just the one used for thinning.
    (miss, nb), M = assignment(B,F,minimal_first=True)
    (b2,m2), _ = assignment(B,F)
    hist1[(miss,nb,b2,m2)] += 1
    if best1 is None or (miss+nb,miss,nb) < best1[0]:
        best1 = (miss+nb,miss,nb),B.copy(),M
    if not miss and not nb:
        break
print("cell trials; histogram (miss,min joint | min joint,miss)", sum(hist1.values()), sorted(hist1.items()))
_, B, M = best1
print("cell best B,M", B,M)
verify(B,M)

# High labels are 8..17 on both shores. In each five-by-five component,
# square rows/columns 0,1; paths L0-R2-L2-R3 and R0-L3-R4-L4.
hh = []
sq = []
for off in (8,13):
    square = [(off+i,off+j) for i in (0,1) for j in (0,1)]
    sq.append(square)
    hh += square + [(off+i,off+j) for i,j in
                    ((0,2),(2,2),(2,3),(3,0),(3,4),(4,4))]
base = make(18,[(0,0),(1,1)]+hh)
def margin_fill(d,e):
    # Bipartite Havel-Hakimi with independent random degree-preserving switches.
    E = set()
    order = list(range(len(d)))
    rng.shuffle(order)
    for i in sorted(order,key=lambda i:-d[i]):
        js = list(range(len(e)))
        rng.shuffle(js)
        js.sort(key=lambda j:-e[j])
        for j in js[:d[i]]:
            assert e[j]>0
            E.add((i,j))
            e[j] -= 1
    assert not any(e)
    a = sorted(E)
    for _ in range(130):
        x,y = rng.sample(range(len(a)),2)
        i,j = a[x]; p,q = a[y]
        if (i,q) not in E and (p,j) not in E:
            E.remove(a[x]); E.remove(a[y])
            a[x],a[y] = (i,q),(p,j)
            E.add(a[x]); E.add(a[y])
    return a

def sample18():
    C = transpose(base)
    target = [4]*8+[5]*10
    d = [target[i]-r.bit_count() for i,r in enumerate(base)]
    e = [target[i]-r.bit_count() for i,r in enumerate(C)]
    add = [(i,j+8) for i,j in margin_fill(d[:8],e[8:])]
    add += [(i+8,j) for i,j in margin_fill(d[8:],e[:8])]
    B = make(18,edges(base)+add)
    assert list(map(int.bit_count,B)) == list(map(int.bit_count,transpose(B))) == target
    return B

hist2 = Counter()
best2 = None
for trial in range(1300):
    B = sample18()
    F = expansion(B)
    if F is None:
        hist2["no expansion"] += 1
        continue
    ans = assignment(B,F,sq)
    if ans is None:
        hist2["no allowed matching"] += 1
        continue
    (nb,miss),M = ans
    assert nb==0
    hist2[miss] += 1
    if best2 is None or miss < best2[0]:
        best2 = miss,B.copy(),M
    if miss==0:
        break
print("square trials; histogram by missed edges",sum(hist2.values()),dict(hist2))
if best2 is not None:
    miss,B,M = best2
    print("square best B,M",B,M)
    assert verify(B,M) == (0,miss)
```
