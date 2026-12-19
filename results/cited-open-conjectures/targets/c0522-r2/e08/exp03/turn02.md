```python
from itertools import combinations, permutations, product
from math import comb
import numpy as np

E = list(combinations(range(6), 2))
idx = {e:i for i,e in enumerate(E)}
def image(e,p):
    return idx[tuple(sorted(p[v] for v in e))]
p = (0,2,1,3,5,4)
orb = sorted({tuple(sorted({i,image(e,p)})) for i,e in enumerate(E)})
dis = np.array([[set(e).isdisjoint(f) for f in E] for e in E], dtype=int)
triples = [set(t) for t in combinations(range(15),3)
           if len({v for i in t for v in E[i]}) == 6]
todo = set()
for flags in product(range(2),repeat=len(orb)):
    O = [o for o,b in zip(orb,flags) if b]
    I = sorted(i for o in O for i in o)
    if not 4 <= len(I) <= 9 or not any(t.issubset(I) for t in triples):
        continue
    seen = {I[0]}
    while True:
        more = seen | {j for j in I if any(not dis[i,j] for i in seen)}
        if more == seen: break
        seen = more
    if len(seen) != len(I): continue
    A = np.array(list(product(range(1,6),repeat=len(O))), dtype=int)
    A = A[A @ np.array(list(map(len,O))) == 18]
    M = np.zeros((len(A),15),dtype=int)
    for col,o in enumerate(O):
        for i in o: M[:,i] = 2*A[:,col]
    todo.update(map(tuple,M[(M @ dis[:,I]).max(axis=1)<=15].tolist()))
maps = np.array([[image(e,q) for e in E] for q in permutations(range(6))])
classes = {}
while todo:
    m = min(todo)
    relatives = set(map(tuple,np.array(m)[maps].tolist())) & todo
    classes[m] = len(relatives)
    todo -= relatives
assert len(classes)==9 and sum(classes.values())==64

def capacity(m,terms):
    free = sorted(set(range(6))-set(terms))
    best = 0
    for extra in product(range(len(terms)),repeat=len(free)):
        b = dict(zip(terms,range(len(terms))))
        b.update(zip(free,extra))
        best = max(best,sum(x for x,(u,v) in zip(m,E) if b[u]==b[v]))
    return best

for m,n in classes.items():
    I = [i for i,x in enumerate(m) if x]
    edges = [E[i] for i in I]
    names = [f"{u}{v}" for u,v in edges]
    w = np.array([m[i] for i in I],dtype=np.int16)
    t = len(I)
    B = 1 << np.arange(t,dtype=np.int16)
    masks = np.arange(1<<t,dtype=np.int16)
    even = np.array([int(x).bit_count()%2==0 for x in masks])

    # lookup[s,o]: every component of support s contains evenly many odd types of o.
    lookup = np.ones((1<<t,1<<t),dtype=bool)
    for s in range(1<<t):
        group = list(range(6))
        for i,(u,v) in enumerate(edges):
            if s & (1<<i):
                a,b = group[u],group[v]
                group = [a if c==b else c for c in group]
        cm = {}
        for i,(u,v) in enumerate(edges):
            if s & (1<<i):
                cm[group[u]] = cm.get(group[u],0) | (1<<i)
        for mask in cm.values():
            lookup[s] &= even[masks & mask]

    # All multiplicity profiles of 18 selected copies, without enumerating labeled sets.
    def grid(weights):
        return np.array(list(product(*(range(int(x)+1) for x in weights))),dtype=np.int16)
    L,R = grid(w[:t//2]),grid(w[t//2:])
    ls,rs = L.sum(axis=1),R.sum(axis=1)
    blocks = []
    for z in range(19):
        l,r = L[ls==z],R[rs==18-z]
        if len(l) and len(r):
            blocks.append(np.hstack((np.repeat(l,len(r),axis=0),np.tile(r,(len(l),1)))))
    H = np.vstack(blocks)
    s,o = (H>0) @ B,(H&1) @ B
    g = lookup[s,o]
    h = lookup[(H<w) @ B,o]  # even total multiplicity at each type
    mult = np.ones(len(H),dtype=np.int64)
    for i,x in enumerate(w):
        mult *= np.array([comb(int(x),j) for j in range(int(x)+1)])[H[:,i]]
    table = [int(mult[z].sum()) for z in (g&h,g&~h,~g&h,~g&~h)]
    assert sum(table)==comb(36,18) and table[1]==table[2]
    bad = np.flatnonzero(~g & h)
    example = H[bad[0]].tolist() if len(bad) else None

    # For every good/good profile count possible partners of a fixed copy a.
    # A specific line edge ab is forced iff a has exactly one possible partner.
    keep = g & h
    H,s,o = H[keep],s[keep],o[keep]
    partners = np.zeros_like(H)
    feasible = {}
    for i in range(t):
        for j in range(i,t):
            if dis[I[i],I[j]]: continue
            if i==j:
                avail = H[:,i]>=2
                rem = s ^ ((H[:,i]==2)*B[i])
            else:
                avail = (H[:,i]>0) & (H[:,j]>0)
                rem = s ^ ((H[:,i]==1)*B[i]) ^ ((H[:,j]==1)*B[j])
            ok = avail & lookup[rem,o ^ B[i] ^ B[j]]
            feasible[i,j] = ok
            partners[:,i] += np.where(ok,H[:,j]-int(i==j),0)
            if i!=j:
                partners[:,j] += np.where(ok,H[:,i],0)
    assert np.all((partners>0)==(H>0))
    parallel,nonparallel,capacity_bounds = [],[],[]
    for (i,j),ok in feasible.items():
        forced = ok & (partners[:,i]==1)
        if i!=j:
            assert np.array_equal(forced,ok & (partners[:,j]==1))
            bound = capacity(m,sorted(set(edges[i])|set(edges[j])))
            capacity_bounds.append((bound,names[i],names[j]))
            if forced.any():
                assert bound>=16
                nonparallel.append(names[i]+"/"+names[j])
        elif forced.any():
            parallel.append(names[i])
    print("root",''.join(str(x//2) for x in m),"labeled",n,"active",','.join(names))
    print("  labeled half table [GG,GB,BG,BB]",table,"bad half opposite good",example)
    print("  parallel witnessed",len(parallel),"/",t,parallel)
    print("  nonparallel witnessed",len(nonparallel),"/",len(capacity_bounds),nonparallel)
    print("  minimum nonparallel capacity (bound,type,type)",min(capacity_bounds))
```
