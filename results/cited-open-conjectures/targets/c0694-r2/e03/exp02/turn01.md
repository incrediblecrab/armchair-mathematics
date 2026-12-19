```python
from itertools import permutations, product, combinations
from collections import defaultdict, Counter
from math import prod
import numpy as np

# Aggregate the proposed B-columns without assuming that a projected solution lifts.
# On each ordered half of eight labels retain an affine 3-space structure.
# K=AGL(3,2) x AGL(3,2) contains the specified B on the seven nonzero
# labels of the first half. All of K, B and H are even.
def tab(p):
    return bytes(p) + bytes(256-len(p))

def inv(p):
    q = bytearray(len(p))
    for i, j in enumerate(p):
        q[j] = i
    return bytes(q)

def affine(d):
    n = 1 << d
    def extend(v):
        if len(v) == n:
            for a in range(n):
                yield bytes(x ^ a for x in v)
        else:
            for a in range(1, n):
                if a not in v:
                    yield from extend(v + [x ^ a for x in v])
    yield from extend([0])

def parity(p):
    return sum(a > b for a,b in combinations(p, 2)) % 2

F = list(affine(3))
ft = [tab(p) for p in F]
reps, geom = [], {}
for p in permutations(range(8)):
    p = bytes(p)
    if p not in geom:
        i = len(reps)
        reps.append(p)
        tp = tab(p)
        for f in F:
            geom[f.translate(tp)] = i
assert len(F) == 1344 and len(reps) == 30 and len(geom) == 40320
action = {}
def act(p):
    if p not in action:
        t = tab(p)
        action[p] = [geom[r.translate(t)] for r in reps]
    return action[p]

H = list(affine(4))
assert len(H) == 322560
Ht = [tab(h) for h in H]
U = bytes(range(16))
local = {}
packets, data = [], []
for s0 in combinations(U, 8):
    s = bytes(s0)
    if s in local:
        continue
    c = bytes(x for x in U if x not in s)
    lab = bytearray(16)
    for i in range(8):
        lab[s[i]] = lab[c[i]] = i
    base = len(data)
    aa, bb = [], []
    for h,t in zip(H,Ht):
        a = s.translate(t)
        v = bytes(sorted(a))
        if v not in local:
            local[v] = (base, tab(inv(h).translate(tab(lab))))
        if v == s:
            aa.append(act(a.translate(tab(lab))))
            bb.append(act(c.translate(t).translate(tab(lab))))
    A, D = np.array(aa, dtype=np.int16), np.array(bb, dtype=np.int16)
    idx = np.full((30,30), -1, dtype=int)
    for i,j in product(range(30),repeat=2):
        if idx[i,j] >= 0:
            continue
        orbit = np.unique(30*A[:,i] + D[:,j])
        stabilizer, rem = divmod(len(A), len(orbit))
        assert not rem
        count, rem = divmod(1344**2, 21*stabilizer)
        assert not rem
        a = reps[i].translate(tab(s))
        b = reps[j].translate(tab(c))
        g = a+b
        # Coarser packet: forget the first affine structure, retain parity.
        # Its left stabilizer at fixed parity contains the paper's J=A7.
        coarse = (base, int(D[:,j].min()), parity(g))
        idx.flat[orbit] = len(packets)
        packets.append((g, parity(g), count, coarse))
    data.append(idx)
assert len(local) == 12870
del Ht, H

def lookup(g):
    k,t = local[bytes(sorted(g[:8]))]
    return data[k][geom[g[:8].translate(t)], geom[g[8:].translate(t)]]

even = [i for i,p in enumerate(packets) if p[1] == 0]
odd = [i for i,p in enumerate(packets) if p[1] == 1]
N = [p[2] for p in packets]
assert sum(N[i] for i in even) == sum(N[i] for i in odd) == 1544400

def adjacency(cols, rows):
    where = {k:i for i,k in enumerate(rows)}
    M = np.zeros((len(rows), len(cols)),dtype=np.int64)
    for j,k in enumerate(cols):
        g = bytearray(packets[k][0])
        assert lookup(bytes(g)) == k
        for a,b in combinations(range(16),2):
            g[a],g[b] = g[b],g[a]
            M[where[lookup(bytes(g))], j] += 1
            g[a],g[b] = g[b],g[a]
    return M

M = adjacency(even,odd)
R = adjacency(odd,even)
ne, no = np.array([N[i] for i in even]), np.array([N[i] for i in odd])
assert np.array_equal(M*ne, (R*no).T)
assert np.all(M.sum(axis=0)==120) and np.array_equal(M@ne,120*no)
print("8-set H-orbits, K-packets even/odd:",len(data),len(even),len(odd))
print("Unrestricted projected system Mx=no; x counts selected B-columns in K-packets.")
coarse = defaultdict(list)
for j,k in enumerate(even):
    coarse[packets[k][3]].append(j)
C = np.zeros((len(coarse),len(even)),dtype=np.int64)
for r,js in enumerate(coarse.values()):
    C[r,js] = 1
assert np.all((C@ne)%120 == 0)
print("Extra one-phase-per-J-packet aggregate equations:",len(C),flush=True)

# Exact modular elimination, including nonunit pivots. On inconsistency
# independently check the dual certificate against the original matrix.
def obstruction(M,b,p,depth):
    q0 = q = p**depth
    A = np.column_stack((M,b)) % q
    m,n = M.shape
    W = np.eye(m,dtype=np.int64)
    r = level = 0
    while r < m and q > 1:
        ij = np.argwhere(A[r:,r:n] % p)
        if not len(ij):
            fail = np.flatnonzero(A[r:,n]%p)
            if len(fail):
                d = p**(level+1)
                w = W[r+fail[0]] % d
                assert not np.any((w@M)%d) and int(w@b)%d
                return d, int(w@b)%d, [(i,int(v)) for i,v in enumerate(w) if v]
            A[r:,r:] //= p
            q //= p
            level += 1
            continue
        i,j = ij[0] + r
        A[[i,r]] = A[[r,i]]
        W[[i,r]] = W[[r,i]]
        A[:,[j,r]] = A[:,[r,j]]
        v = (A[r+1:,r] * pow(int(A[r,r]),-1,q) % q)[:,None]
        A[r+1:,r:] = (A[r+1:,r:] - v*A[r,r:]) % q
        W[r+1:] = (W[r+1:] - v*W[r]) % q0
        r += 1
    return None

for name,L,y in [
    ("one-phase",np.vstack((M,C)),np.r_[no,C@ne//120]),
    ("arbitrary B-columns",M,no)
]:
    for p,d in [(2,15),(3,9),(5,7)]:
        cert = obstruction(L,y,p,d)
        if cert:
            mod,res,w = cert
            print(name,"IMPOSSIBLE modulus",mod,"residue",res,"w (zero-based)",w,flush=True)
            break
    else:
        print(name,"no obstruction at the three tested prime powers; not a lift",flush=True)
```
