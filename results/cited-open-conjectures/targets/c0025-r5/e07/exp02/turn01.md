```python
from collections import Counter, deque
from fractions import Fraction
from random import Random
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components

# F4 = F2[w]/(w^2+w+1), with w encoded as 2. Matrices are six packed columns.
M = [[0,0,0,0], [0,1,2,3], [0,2,3,1], [0,3,1,2]]
P = (3,4,5,0,1,2)
E = tuple(1 << (2*i) for i in range(6))
V = range(4096)
def coord(v,i): return (v >> (2*i)) & 3
def pack(xs): return sum(int(x) << (2*i) for i,x in enumerate(xs))
S = [[pack(M[t][coord(v,i)] for i in range(6)) for v in V] for t in range(4)]
def act(g,v):
    return (S[v&3][g[0]] ^ S[(v>>2)&3][g[1]] ^ S[(v>>4)&3][g[2]]
            ^ S[(v>>6)&3][g[3]] ^ S[(v>>8)&3][g[4]] ^ S[v>>10][g[5]])
def mul(g,h): return tuple(act(g,c) for c in h)
def inv(g):
    return tuple(pack(coord(g[P[i]],P[j]) for i in range(6)) for j in range(6))
def q(v):
    return (M[coord(v,0)][coord(v,3)] ^ M[coord(v,1)][coord(v,4)]
            ^ M[coord(v,2)][coord(v,5)])
def shift(g):
    h = inv(g)
    return pack(M[q(h[j])][q(h[j])] for j in P)

# Long-root SL3(4), interchange of the two triples, and a short-root element.
# The latter sends x1 -> x1+y1, y2 -> y2+x3, y3 -> y3+x2 in output coordinates.
long = list(E)
long[1] ^= E[0]
long[3] ^= E[4]
short = list(E)
short[1] ^= E[5]
short[2] ^= E[4]
short[3] ^= E[0]
gens = [tuple(E[j] for j in (1,2,0,4,5,3)), tuple(long),
        tuple(S[t][c] for t,c in zip((2,3,1,3,2,1),E)),
        tuple(E[j] for j in P), tuple(short)]
assert all(mul(inv(g),g) == E for g in gens)
lin = [[act(g,v) for v in V] for g in gens]
aff = [[u ^ shift_g for u in L] for L,shift_g in zip(lin,map(shift,gens))]
typ = [int(q(v) >= 2) for v in V]
roots = [typ.index(k) for k in (0,1)]
T = {}
orbits = []
for k,r in enumerate(roots):
    T[r] = E
    orb = [r]
    for v in orb:
        for L,A in zip(lin,aff):
            u = A[v]
            assert typ[u] == k
            if u not in T:
                T[u] = tuple(L[c] for c in T[v])
                orb.append(u)
    orbits.append(orb)
deg = [len(o) for o in orbits]
print("generator orbit sizes:", deg, flush=True)
assert deg == [2080,2016]
N = 4**6 * (4**6-1) * (4**2-1)

# Enumerate each point stabilizer by Schreier generators. Then find its
# conjugacy classes as connected components under generator conjugations.
rng = Random(224)
def closure(tables):
    a = [E]
    idx = {E:0}
    for h in a:
        for L in tables:
            u = tuple(L[c] for c in h)
            if u not in idx:
                idx[u] = len(a)
                a.append(u)
    return idx

def stabilizer(k):
    orb = orbits[k]
    target = N // len(orb)
    edges = [(v,j) for v in orb for j in range(len(gens))]
    rng.shuffle(edges)
    idx, tables = {E:0}, []
    for v,j in edges:
        u = aff[j][v]
        h = mul(inv(T[u]),tuple(lin[j][c] for c in T[v]))
        if h in idx:
            continue
        tables.append([act(h,w) for w in V])
        idx = closure(tables)
        assert target % len(idx) == 0
        if len(idx) == target:
            break
    assert len(idx) == target
    ii = np.fromiter((idx[inv(h)] for h in idx),np.int32,count=target)
    cols = []
    for L in tables:
        left = np.fromiter((idx[tuple(L[c] for c in h)] for h in idx),
                           np.int32,count=target)
        cols.append(ii[left[ii[left]]])  # h -> s h s^{-1}
    rows = np.tile(np.arange(target,dtype=np.int32),len(cols))
    graph = coo_matrix((np.ones(len(rows),dtype=np.int8),(rows,np.concatenate(cols))),
                       shape=(target,target)).tocsr()
    nc,lab = connected_components(graph,directed=False)
    sizes = list(map(int,np.bincount(lab)))
    reps = [None]*nc
    for h,i in idx.items():
        if reps[lab[i]] is None:
            reps[lab[i]] = h
    print("stabilizer", k, "order",target,"classes",nc,flush=True)
    return idx,lab,sizes,reps

H = [stabilizer(k) for k in (0,1)]
coords = np.array([[coord(v,i) for i in range(6)] for v in V],dtype=np.uint8)
FM = np.array(M,dtype=np.uint8)
dual = coords[:,P]
basis_values = FM[dual,dual]
def fixed(h):
    ok = np.ones(4096,dtype=bool)
    for j,c in enumerate(h):
        b = np.bitwise_xor.reduce(FM[dual,coords[c]],axis=1)
        ok &= (q(c) ^ FM[b,b]) == basis_values[:,j]
    return np.flatnonzero(ok).tolist()

# Fuse stabilizer classes without a character table. For each fixed label a,
# T[a]^{-1} h T[a] is in its base stabilizer; this finds precisely all the
# stabilizer classes in h^G. Double-count (element, fixed point) for the size.
covered = set()
classes = []
for k in (0,1):
    for j,h in enumerate(H[k][3]):
        if (k,j) in covered:
            continue
        pts = fixed(h)
        f = [0,0]
        fusion = set()
        for a in pts:
            s = typ[a]
            f[s] += 1
            u = mul(inv(T[a]),mul(h,T[a]))
            idx,lab,_,_ = H[s]
            fusion.add((s,int(lab[idx[u]])))
        assert (k,j) in fusion and not (fusion & covered)
        covered.update(fusion)
        lengths = set()
        for s in (0,1):
            intersection = sum(H[s][2][i] for t,i in fusion if t == s)
            if f[s]:
                length,rem = divmod(deg[s]*intersection,f[s])
                assert rem == 0
                lengths.add(length)
            else:
                assert intersection == 0
        assert len(lengths) == 1
        length = lengths.pop()
        assert N % length == 0
        power,order = h,1
        while power != E:
            power = mul(power,h)
            order += 1
            assert order <= 100
        classes.append((order,N//length,f[0],f[1],length,h))

assert len(covered) == sum(len(d[3]) for d in H)
assert sum(c[4] for c in classes) == N
assert all(sum(c[2+s]*c[4] for c in classes) == N for s in (0,1))
print("group order",N,"classes",len(classes))
for s in (0,1):
    zero = sorted(c for c in classes if c[2+s] == 0)
    D = sum(c[4] for c in zero)
    print("degree",deg[s],"D",D,"delta",Fraction(D,N),
          "325D-89|G|",325*D-89*N)
    print("zero classes (order, centralizer, fixed on opposite type): multiplicity")
    print(sorted(Counter((c[0],c[1],c[3-s]) for c in zero).items()))
    print("zero-class representatives (order, six packed hex columns)")
    for c in zero:
        print(c[0], " ".join(f"{v:03x}" for v in c[5]))
```
