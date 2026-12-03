```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
import numpy as np

masks = [148,680,25,802,37,133,788,97,210,330]
E = [(u,v) for u,m in enumerate(masks) for v in range(10) if m >> v & 1]
tail, head = np.array(E, dtype=int).T
indeg = np.bincount(head, minlength=10)
H = [j for j,(u,v) in enumerate(E) if masks[u].bit_count() > 3 and indeg[v] > 3]
assert len(E) == 35 and len(H) == 7
assert all((m.bit_count(), indeg[u]) != (3,3) for u,m in enumerate(masks))

# Lexicographic spanning tree. g[j] is the normalized 26-bit sign vector
# obtained by switching a signing in which only arc j has sign one.
parent = list(range(10))
def root(u):
    while u != parent[u]:
        u = parent[u]
    return u

tree = []
adj = [[] for _ in masks]
for j,(u,v) in enumerate(E):
    a,b = root(u),root(v)
    if a != b:
        parent[a] = b
        tree.append(j)
        adj[u].append((v,j))
        adj[v].append((u,j))
chords = [j for j in range(len(E)) if j not in tree]
assert len(tree) == 9 and len(chords) == 26
path = {0:0}
stack = [0]
while stack:
    u = stack.pop()
    for v,j in adj[u]:
        if v not in path:
            path[v] = path[u] ^ (1 << j)
            stack.append(v)
g = [0]*35
for i,j in enumerate(chords):
    u,v = E[j]
    g[j] = 1 << i
    for t in tree:
        if (path[u] ^ path[v]) >> t & 1:
            g[t] |= 1 << i

# Enumerate projected partitions (L,S,R) with exactly two deleted
# vertices. Smaller separators can be extended to two while retaining
# one vertex on each shore (the endpoints in a sole-crossing cut).
families = {j:{} for j in [-1]+H}  # -1 means no crossing in the original lift
def add(j, offset, constrained):
    families[j].setdefault(offset,set()).add(constrained)

powers = np.array([1 << j for j in range(35)], dtype=np.int64)
profiles = 0
for a,b in combinations_with_replacement(range(10),2):
    cap = np.full(10,2,dtype=np.int8)
    cap[a] -= 1
    cap[b] -= 1
    n = int(np.prod(cap.astype(int)+1))
    digits = np.arange(n)
    L = np.empty((n,10),dtype=np.int8)
    for v,c in enumerate(cap):
        digits, L[:,v] = np.divmod(digits,int(c)+1)
    profiles += n
    R = cap-L
    l,r = L[:,tail],R[:,head]
    required = np.maximum(l+r-2,0)
    ok = (required.sum(axis=1)<=1) & L.any(axis=1) & R.any(axis=1)
    # By switching within fibers, any singleton L can be placed on
    # sheet 0 and any singleton R on sheet 1, simultaneously.
    # A (1,1) arc then crosses once iff its sign is one. All other
    # arc types have a sign-independent number of crossings.
    C = ((l[ok]==1) & (r[ok]==1)) @ powers
    F = (required[ok]>0) @ powers
    for c,f in np.unique(np.column_stack((C,F)),axis=0).tolist():
        if f == 0:
            add(-1,0,c)
            for j in H:
                if c >> j & 1:
                    add(j,g[j],c)
        else:
            j = f.bit_length()-1
            if j in H:
                add(j,0,c)

print("tree:",[E[j] for j in tree], "heavy:",[E[j] for j in H])
print("projected two-deletion profiles:",profiles,flush=True)

@lru_cache(None)
def free_basis(c):
    B = [0]*26
    for j,x in enumerate(g):
        if c >> j & 1:
            continue
        while x:
            p = x.bit_length()-1
            if not B[p]:
                B[p] = x
                break
            x ^= B[p]
    for p,x in enumerate(B):
        if x:
            for q in range(p+1,26):
                if B[q] >> p & 1:
                    B[q] ^= x
    return tuple(x for x in B if x)

def bitmap(j):
    spaces = set()
    for offset, constraints in families[j].items():
        kept = []
        for c in sorted(constraints,key=int.bit_count):
            if any((k & c)==k for k in kept):
                continue
            kept.append(c)
            B = free_basis(c)
            t = offset
            for x in reversed(B):
                if t & (1 << (x.bit_length()-1)):
                    t ^= x
            spaces.add((B,t))
    # Each affine space consists of the normalized signs for one cut
    # profile. Pack six low sign bits into each uint64 bitmap word.
    out = np.zeros(1<<20,dtype=np.uint64)
    for B,t in spaces:
        low = [0]
        high = []
        for x in B:
            if x < 64:
                low += [a^x for a in low]
            else:
                high.append(x)
        lut = np.array([sum(1 << (a^s) for a in low) for s in range(64)],
                       dtype=np.uint64)
        y = np.empty(1<<len(high),dtype=np.uint32)
        y[0] = t
        n = 1
        for x in high:
            y[n:2*n] = y[:n] ^ x
            n *= 2
        # The high parts are distinct by the echelon pivots.
        out[y>>6] |= lut[y&63]
    return out

pc = np.array([x.bit_count() for x in range(256)],dtype=np.uint8)
def count(bits):
    return int(pc[bits.view(np.uint8)].sum(dtype=np.uint64))

good = ~bitmap(-1)
hist = [good.copy()]
print("strongly 3-connected:",count(good),"of",1<<26,flush=True)
for j in H:
    w = bitmap(j)
    print("strong with critical representative",E[j],":",count(w & good),flush=True)
    nw = ~w
    hist.append(np.zeros_like(good))
    for h in range(len(hist)-1,0,-1):
        hist[h] = (hist[h] & nw) | (hist[h-1] & w)
    hist[0] &= nw
counts = [count(x) for x in hist]
assert sum(counts) == count(good)
print("strong signings by number of critical heavy pairs, 0..7:",counts,flush=True)

# Independently verify a maximizer directly on the 20-vertex graph.
if any(counts):
    best = max(i for i,c in enumerate(counts) if c)
    index = int(np.flatnonzero(hist[best])[0])
    word = int(hist[best][index])
    sign = 64*index + (word & -word).bit_length()-1
    D = [0]*20
    reps = []
    for j,(u,v) in enumerate(E):
        b = (sign >> chords.index(j) & 1) if j in chords else 0
        reps.append((2*u,2*v+b))
        for i in range(2):
            D[2*u+i] |= 1 << (2*v+(i^b))
    V = (1<<20)-1
    sels = [sum(1<<v for v in s) for n in range(3)
            for s in combinations(range(20),n)]
    def reach(A,u,S):
        seen = todo = 1<<u
        while todo:
            bit = todo & -todo
            todo ^= bit
            new = A[bit.bit_length()-1] & ~(S|seen)
            seen |= new
            todo |= new
        return seen
    T = [sum(1<<u for u in range(20) if D[u]>>v&1) for v in range(20)]
    for S in sels:
        allowed = V^S
        u = (allowed & -allowed).bit_length()-1
        assert reach(D,u,S) == reach(T,u,S) == allowed
    cert = {}
    for u,m in enumerate(D):
        for v in range(20):
            if not (m>>v&1):
                continue
            A = D.copy()
            A[u] ^= 1<<v
            for S in sels:
                if S & ((1<<u)|(1<<v)):
                    continue
                L = reach(A,u,S)
                if not (L>>v&1):
                    cert[u,v] = (L,S,V^(L|S))
                    break
    critical = [E[j] for j in H if reps[j] in cert]
    assert len(critical)==best and len(cert)==56+2*best
    print("maximizer sign (bit i = ith lexicographic non-tree arc):",sign)
    print("out-neighborhood masks in vertex order 2*u+i:",D)
    print("deletion checks passed:",len(sels),"critical arcs:",len(cert),"/ 70")
    print("critical heavy quotient arcs:",critical)
    if best == 7:
        print("degree pairs (in,out):",[(t.bit_count(),d.bit_count()) for t,d in zip(T,D)])
        print("sole-crossing certificates (u,v): (L,S,R) bitmasks:",cert)
```
