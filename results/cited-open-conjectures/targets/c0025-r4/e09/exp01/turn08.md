```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import prod, lcm
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

# Construct the Higman-Sims graph from the shortened Golay octads.
def cycles(*cc):
    p = np.arange(24, dtype=np.uint8)
    for c in cc:
        for i,j in zip(c,c[1:]+c[:1]):
            p[i-1] = j-1
    return p

a = cycles(tuple(range(1,24)))
b = cycles((3,17,10,7,9),(4,13,14,19,5),(8,18,11,12,23),(15,20,22,21,16))
c = cycles((1,24),(2,23),(3,12),(4,16),(5,18),(6,10),
           (7,20),(8,14),(9,21),(11,17),(13,22),(15,19))
def move(g,s):
    return sum(1<<int(g[i]) for i in range(len(g)) if s>>i&1)
for exps in [(0,1,5,6,7,9,11),(0,2,4,5,6,10,11)]:
    poly = sum(1<<i for i in exps)
    code = [0]
    for i in range(12):
        code += [w^(poly<<i) for w in code]
    octads = {w|((w.bit_count()%2)<<23) for w in code
              if w.bit_count()+(w.bit_count()%2)==8}
    if len(octads)==759 and all(move(g,w) in octads for g in (a,b,c) for w in octads):
        break
else:
    raise ArithmeticError("Golay coordinate labelling mismatch")

low = (1<<22)-1
blocks = sorted(w&low for w in octads if w>>22==3)
heptads = sorted(w&low for w in octads if w>>22 in (1,2))
assert len(blocks)==77 and len(set(heptads))==352
ix = {w:i+23 for i,w in enumerate(blocks)}
adj = np.zeros((100,100),dtype=np.uint8)
adj[0,1:23] = 1
for w,i in ix.items():
    for j in range(22):
        adj[1+j,i] = (w>>j)&1
    for v,j in ix.items():
        if j>i and not (v&w):
            adj[i,j] = 1
adj |= adj.T.copy()
assert np.all(adj.sum(axis=1)==22)
near = np.nonzero(adj)[1].reshape(100,22)

# Find an automorphism carrying vertex 0 to vertex 1 by simultaneous
# equitable refinement. Verify the resulting permutation on all edges.
def extend(u,v):
    while True:
        au = np.column_stack((u,np.sort(u[near],axis=1)))
        av = np.column_stack((v,np.sort(v[near],axis=1)))
        _,both = np.unique(np.vstack((au,av)),axis=0,return_inverse=True)
        nu,nv = both[:100],both[100:]
        cu,cv = np.bincount(nu,minlength=200),np.bincount(nv,minlength=200)
        if not np.array_equal(cu,cv):
            return None
        stable = len(np.unique(u))==np.count_nonzero(cu)
        u,v = nu,nv
        if stable:
            break
    if np.max(cu)==1:
        g = np.argsort(v)[u].astype(np.uint8)
        assert np.array_equal(adj,adj[np.ix_(g,g)])
        return g
    col = min((int(cu[i]),i) for i in np.flatnonzero(cu>1))[1]
    x = int(np.flatnonzero(u==col)[0])
    new = int(max(u))+1
    uu = u.copy()
    uu[x] = new
    for y in np.flatnonzero(v==col):
        vv = v.copy()
        vv[y] = new
        g = extend(uu,vv)
        if g is not None:
            return g
    return None

u,v = np.zeros(100,dtype=int),np.zeros(100,dtype=int)
u[0],v[1] = 1,1
switch = extend(u,v)
assert switch is not None and switch[0]==1
M24 = PermutationGroup([Permutation(g.tolist()) for g in (a,b,c)])
_,sgs = M24.schreier_sims_incremental(base=[23,22])
m = [np.array(g.array_form,dtype=np.uint8) for g in sgs if g(23)==23 and g(22)==22]
assert PermutationGroup([Permutation(g.tolist()) for g in m]).order()==443520
def induced(g):
    return np.array([0]+[1+int(j) for j in g[:22]]+[ix[move(g,w)] for w in blocks],dtype=np.uint8)
m = [induced(g) for g in m]
sw_inv = np.argsort(switch)
gens = m+[switch[g[sw_inv]] for g in m]
assert all(np.array_equal(adj,adj[np.ix_(g,g)]) for g in gens)
G = PermutationGroup([Permutation(g.tolist()) for g in gens])
N = int(G.order())
assert N==44352000 and G.is_transitive()
# Both M22 copies lie in the derived group of Aut(graph), namely HS.
print("HS graph group order:",N,"degree:",G.degree,flush=True)

# The 352 complementary partitions into two Hoffman-Singleton graphs:
# take the side containing infinity. A heptad gives the seven neighbors
# on that side; a block belongs there iff it meets the heptad in one.
parts = []
for h in heptads:
    inter = [(h&w).bit_count() for w in blocks]
    assert set(inter)=={1,3}
    row = [True]+[bool(h>>i&1) for i in range(22)]+[k==1 for k in inter]
    parts.append(row)
parts = np.array(parts,dtype=bool)
assert np.all(parts.sum(axis=1)==50)
neighbor_counts = parts.astype(np.uint8)@adj
assert np.all(neighbor_counts==np.where(parts,7,15))
pidx = {p.tobytes():i for i,p in enumerate(parts)}
def partperm(g):
    x = parts[:,np.argsort(g)]
    x = x ^ (~x[:,0,None])
    return np.array([pidx[r.tobytes()] for r in x],dtype=np.int32)
def orbits(ps):
    left = set(range(len(ps[0])))
    result = []
    while left:
        orb = [left.pop()]
        for x in orb:
            for g in ps:
                y = int(g[x])
                if y in left:
                    left.remove(y)
                    orb.append(y)
        result.append(np.array(orb))
    return result
po = orbits([partperm(g) for g in gens])
print("HS orbits on Hoffman-Singleton partitions:",list(map(len,po)),flush=True)

# Enumerate conjugacy classes using a point-stabilizer chain G = TH.
trans = G.basic_transversals
k = min(range(len(trans)+1),
        key=lambda j:max(prod(map(len,trans[:j])),prod(map(len,trans[j:]))))
ident = np.arange(100,dtype=np.uint8)
def expand(factors):
    cur = ident[None,:]
    for s in factors:
        reps = np.array([p.array_form for p in s.values()],dtype=np.uint8)
        cur = cur[:,reps].reshape(-1,100)
    return cur
T,H = expand(trans[:k]),expand(trans[k:])
assert len(T)*len(H)==N
TI,HI = (np.argsort(x,axis=1).astype(np.uint8) for x in (T,H))
B = np.asarray(G.base)
ih,it = np.arange(len(H))[:,None],np.arange(len(T))[:,None]
def pack(y):
    return np.ascontiguousarray(y).view(np.dtype("V"+str(len(B)))).ravel()
def matches(s,x):
    j = np.minimum(np.searchsorted(s,x),len(s)-1)
    return int(np.count_nonzero(s[j]==x))
def signature(g):
    used = bytearray(100)
    cc = Counter()
    for i in range(100):
        j,k = i,0
        while not used[j]:
            used[j]=1
            j=int(g[j])
            k+=1
        if k:
            cc[k]+=1
    return tuple(sorted(cc.items()))
by_sig,rows = {},[]
covered = 0
def add(g):
    global covered
    st = signature(g)
    ts = pack(TI[it,g[T[:,B]]])
    if any(matches(orb,ts) for orb in by_sig.get(st,())):
        return False
    orb = np.unique(pack(H[ih,g[HI[:,B]]]))
    assert len(H)%len(orb)==0
    cen = (len(H)//len(orb))*matches(orb,ts)
    assert cen and N%cen==0
    size = N//cen
    by_sig.setdefault(st,[]).append(orb)
    rows.append((g.copy(),lcm(*(k for k,m in st)),size))
    covered += size
    assert covered<=N
    return True
rng = np.random.default_rng(20261208)
add(ident)
for i in range(6000):
    if covered==N:
        break
    g = gens[i] if i<len(gens) else T[rng.integers(len(T)),H[rng.integers(len(H))]]
    if add(g):
        p = g.copy()
        for j in range(2,lcm(*(k for k,m in signature(g)))):
            p = g[p]
            add(p)
assert covered==N
print("HS class count, class sum:",len(rows),covered,flush=True)

pairs = np.array(list(combinations(range(100),2)),dtype=np.uint8)
def pairperm(g):
    x = np.sort(g[pairs],axis=1)
    i,j = x.astype(np.int32).T
    return i*(199-i)//2+j-i-1
eo = orbits([pairperm(g) for g in gens])
actions = [("vertices",100,[int(np.count_nonzero(g==ident)) for g,o,s in rows])]
for O in sorted(eo,key=len):
    i,j = pairs[O[0]]
    actions.append(("edges" if adj[i,j] else "nonedges",len(O),
                    [int(np.count_nonzero(pairperm(g)[O]==O)) for g,o,s in rows]))
for i,O in enumerate(po):
    actions.append(("Hoffman-Singleton partitions "+str(i+1),len(O),
                    [int(np.count_nonzero(partperm(g)[O]==O)) for g,o,s in rows]))
for label,n,fix in actions:
    assert sum(f*s for f,(_,_,s) in zip(fix,rows))==N
    miss = [(o,s) for f,(_,o,s) in zip(fix,rows) if not f]
    D = sum(s for _,s in miss)
    print("HS",label,"degree",n,"D",D,"delta",Fraction(D,N),
          "margin",325*D-89*N,"missed",sorted(Counter(miss).items()),flush=True)
```
